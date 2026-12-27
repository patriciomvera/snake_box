import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s41897 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3227941) (lf 82466727706644) (lf 2113542)) (node (lf 1319069) (lf 837769597188259894) (lf 1319069) (lf 1319069)) (node (lf 918844288368394372) (lf 9297942726354516951070) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6376087639) (lf 909815645750247450) (lf 6376087639) (lf 6376087639))) (node (node (lf 86321394720907) (lf 3473751) (lf 7453223278585886048278) (lf 86321394720907)) (node (lf 130303739076749) (lf 6198790635077291409424) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 9371783754641110941742) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1098993765584617505) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 918823943845543952) (lf 1108019659087446042) (lf 14161207443)) (node (lf 3691405335) (lf 6198808653873847435288) (lf 3691405335) (lf 3691405335)) (node (lf 133604958691475) (lf 9372026973210245202010) (lf 133604958691475) (lf 133604958691475)) (node (lf 1117027414004367540) (lf 7453367386077380771848) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 120409073885339) (lf 918823944785068062) (lf 1098989373041311818) (lf 120409073885339)) (node (lf 16980091053) (lf 8043492070646436053020) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 108861180878862) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 135253218918412) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13221798021) (lf 3162419) (lf 135250265194516) (lf 13221798021)) (node (lf 774711505958748292) (lf 963872585778118714) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13490512069) (lf 8855274911780210950174) (lf 13490512069) (lf 13490512069)) (node (lf 14967038111) (lf 1062939679260966945) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046286980976582794) (lf 3408241) (lf 1107993270539550742) (lf 7527046286980976582794)) (node (lf 3288719405) (lf 8043483056850111528976) (lf 3288719405) (lf 3288719405)) (node (lf 12322848423588720623630) (lf 9297996782744185028662) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1080994218401956012) (lf 6051171642093026263048) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10256632915856673923078) (lf 810737553325326360) (lf 135253219115044) (lf 10256632915856673923078)) (node (lf 8120639541) (lf 7822131139562495524888) (lf 8120639541) (lf 8120639541)) (node (lf 64327135043605) (lf 725164211529007112) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050111280234678) (lf 7453124193896525578252) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 33537051025421) (lf 900812295390167080) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 9371756723147742019612) (lf 17114325179) (lf 17114325179)) (node (lf 6241869907) (lf 107762944606228) (lf 6241869907) (lf 6241869907)) (node (lf 3547567) (lf 1098956382188765198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083120300038) (lf 3178821) (lf 108864805044244) (lf 9740205152083120300038)) (node (lf 3825541157) (lf 1080976071694614604) (lf 3825541157) (lf 3825541157)) (node (lf 1486237360290627659) (lf 9372026940224896368670) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1826977) (lf 108864805044257) (lf 1826977) (lf 1826977))) (node (node (lf 113810124972175) (lf 3539321) (lf 7453223280784909303834) (lf 113810124972175)) (node (lf 16174686381) (lf 6420241635954756255760) (lf 16174686381) (lf 16174686381)) (node (lf 14966972559) (lf 9371864826031473524794) (lf 14966972559) (lf 14966972559)) (node (lf 139653681889454) (lf 1098953083653881864) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 963870386419859607) (lf 1135014318682636312) (lf 135253084110898) (lf 963870386419859607)) (node (lf 4228341811) (lf 9297933715856727310360) (lf 4228341811) (lf 4228341811)) (node (lf 1098999269854716100) (lf 675616912134291468) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 8523849787) (lf 7748308127873434304524) (lf 8523849787) (lf 8523849787))) (node (node (lf 17044242358287) (lf 954857689941966892) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 9298077833243826683932) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 738672804677034006) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490065) (lf 1107970180258152462) (lf 3490065) (lf 3490065)))) (node (node (node (lf 900812294652559497) (lf 3391821) (lf 1098993765584617492) (lf 900812294652559497)) (node (lf 1417261) (lf 1117010366271782998) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150503889449974857772) (lf 1679437) (lf 1679437)) (node (lf 133056612024482) (lf 115462009790546) (lf 133056612024482) (lf 133056612024482))) (node (node (lf 44533509398537) (lf 3441023) (lf 9002893898167406329882) (lf 44533509398537)) (node (lf 64324987412501) (lf 8043618164838932889616) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 9298239989218691383372) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 7748326140072920563720) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673631771) (lf 1080953531236483100) (lf 909835989533933636) (lf 32437673631771)) (node (lf 4094124061) (lf 9371783742546483036184) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164759) (lf 1157536164304470028) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153060609204125884) (lf 8707601870102859120652) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 122606218076303) (lf 1080959579020197934) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 6420241643651337650206) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 1157554856673509398) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 8707745986390446866446) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 945838390622994452) (lf 1597573)) (node (lf 1351717) (lf 954863187500105782) (lf 1351717) (lf 1351717)) (node (lf 963883583378350274) (lf 7896017198347805163550) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376054863) (lf 1062938033081122842) (lf 6376054863) (lf 6376054863))) (node (node (lf 112710479093899) (lf 3408225) (lf 1107975678353244182) (lf 112710479093899)) (node (lf 1062946280693858444) (lf 6862873421732043227152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323589) (lf 7896026217641687826484) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639371844329504812) (lf 1157559260491448428) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46731190542357) (lf 981874338628845584) (lf 945846087204618276) (lf 46731190542357)) (node (lf 135252682408119) (lf 7526974227183351070744) (lf 135252682408119) (lf 135252682408119)) (node (lf 8929206034056162730178) (lf 9372081028500401651824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775538391) (lf 1062958372838277128) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120407194820747) (lf 954870333990141982) (lf 135254024699986) (lf 120407194820747)) (node (lf 4228341807) (lf 9371657643955939688476) (lf 4228341807) (lf 4228341807)) (node (lf 14564384981) (lf 945844441963970574) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 1107996568403394572) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3309875) (lf 909817289648668692) (lf 1543626759)) (node (lf 3154452487) (lf 1116994973108994106) (lf 3154452487) (lf 3154452487)) (node (lf 119310502125705) (lf 7600977379558972555294) (lf 119310502125705) (lf 119310502125705)) (node (lf 778333) (lf 1098968477689872420) (lf 778333) (lf 778333))) (node (node (lf 17043571204103) (lf 3506545) (lf 7748542320551616135190) (lf 17043571204103)) (node (lf 3288703017) (lf 6420178585559972954128) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 9298077847537477845046) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161551) (lf 7453124191697502322696) (lf 16175161551) (lf 16175161551))) (node (node (lf 87421443301523) (lf 900809545872900120) (lf 1107996570014007332) (lf 87421443301523)) (node (lf 12416639157) (lf 9297870665461944008728) (lf 12416639157) (lf 12416639157)) (node (lf 119311307530437) (lf 1157532865501102088) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693423836756377656) (lf 738667307118788620) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85837127663781805736280084) (lf 963862690173468712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 7379535384781250838556) (lf 12819226783) (lf 12819226783)) (node (lf 52232909905995) (lf 115454224113684) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178765) (lf 7231799294908138962958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110510650499205) (lf 3293509) (lf 1098986069003108372) (lf 110510650499205)) (node (lf 101716168319113) (lf 1144026468625399884) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410416455883) (lf 8043618178033072422952) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810593) (lf 945863679390810145) (lf 1810593) (lf 1810593))) (node (node (lf 113811198697611) (lf 3277179) (lf 1107975678621679642) (lf 113811198697611)) (node (lf 32439284441139) (lf 8043555114444149587984) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 8043744288718243676218) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161132188794928) (lf 675614714251886600) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 84626873552489231146975240) (lf 756694358065217564) (lf 134153707094066) (lf 84626873552489231146975240)) (node (lf 483379) (lf 7527055291976643887128) (lf 483379) (lf 483379)) (node (lf 1540282755513507862) (lf 725164211797442572) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 207816019886138) (lf 6051225687487578062860) (lf 207816019886138) (lf 207816019886138))) (node (node (lf 52228882915343) (lf 1116987276527599660) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 8043744272225569259548) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 882787994900373526) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293461) (lf 7748371179367729233934) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403045515) (lf 3359055) (lf 135256305729556) (lf 10403045515)) (node (lf 4094009381) (lf 1117012565295038554) (lf 4094009381) (lf 4094009381)) (node (lf 51132458688525) (lf 9371909854331165917228) (lf 51132458688525) (lf 51132458688525)) (node (lf 16711753897) (lf 141303620354164) (lf 16711753897) (lf 16711753897))) (node (node (lf 82209907429036952849072136) (lf 734170311808974864) (lf 1062958374046236698) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 7600977371862391160848) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 9372081008709192351820) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 738665109035188232) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1270046982769180699) (lf 756694358199435294) (lf 135253219377220) (lf 1270046982769180699)) (node (lf 8389107765) (lf 9371909843336049639448) (lf 8389107765) (lf 8389107765)) (node (lf 8191327264458147414166) (lf 1157554856002420748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720445434923302974) (lf 909804095509250060) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 122608365592727) (lf 819754099167117364) (lf 122608365592727) (lf 122608365592727)) (node (lf 46734412161093) (lf 7600833264370896437278) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 141303754178582) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 1098987170259959822) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 738675003700232212) (lf 1335443)) (node (lf 160532187643941) (lf 1116992774085738550) (lf 160532187643941) (lf 160532187643941)) (node (lf 1646665) (lf 9297978755151535980574) (lf 1646665) (lf 1646665)) (node (lf 6375989279) (lf 90163309215777) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552868493) (lf 3514795) (lf 945838390623223830) (lf 112711552868493)) (node (lf 1433647) (lf 9297843639466133225488) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 8043618184630142189620) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 5682227753418909384712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1243039680132481045) (lf 878287699444989976) (lf 7453367401470543560740) (lf 1243039680132481045)) (node (lf 135252682399894) (lf 6198817661073102192664) (lf 135252682399894) (lf 135252682399894)) (node (lf 8929206034056095482002) (lf 88521021857818) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204310421719) (lf 9002920909869565952008) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8043492070650799079562) (lf 1080953531370700830) (lf 8707809069770579001418) (lf 8043492070650799079562)) (node (lf 4228309023) (lf 9297933718055750565916) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 141297310679060) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 9003074034455920082956) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 135250936365076) (lf 13745036271623)) (node (lf 335879) (lf 963880282359513160) (lf 335879) (lf 335879)) (node (lf 119310502109321) (lf 9298086841542593069086) (lf 119310502109321) (lf 119310502109321)) (node (lf 729169) (lf 111055640870945) (lf 729169) (lf 729169))) (node (node (lf 43432789794823) (lf 3309941) (lf 8707809041183276679190) (lf 43432789794823)) (node (lf 7583703081) (lf 7526983229984559317008) (lf 7583703081) (lf 7583703081)) (node (lf 13893198023) (lf 9298140897932261146678) (lf 13893198023) (lf 13893198023)) (node (lf 17114685647) (lf 1107963582785634312) (lf 17114685647) (lf 17114685647))) (node (node (lf 118208171548823) (lf 927848735823216664) (lf 9003074047650059616292) (lf 118208171548823)) (node (lf 12416622761) (lf 6641602569237720039448) (lf 12416622761) (lf 12416622761)) (node (lf 134704470319301) (lf 945844441561317384) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130777) (lf 909804095509004300) (lf 16712130777) (lf 16712130777))) (node (node (lf 121506572230797) (lf 1144006675268616232) (lf 121506572230797) (lf 121506572230797)) (node (lf 516145) (lf 7896044218846057807900) (lf 516145) (lf 516145)) (node (lf 6107586635) (lf 134148203487252) (lf 6107586635) (lf 6107586635)) (node (lf 3293453) (lf 1107967981234864142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3457353) (lf 129755660517396) (lf 92919001391241)) (node (lf 12416524425) (lf 1144027565989544014) (lf 12416524425) (lf 12416524425)) (node (lf 120410282221707) (lf 6862999537914772619308) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105553) (lf 1098986069003108385) (lf 2105553) (lf 2105553))) (node (node (lf 927837190414786698) (lf 3391869) (lf 945840589646479386) (lf 927837190414786698)) (node (lf 1482805) (lf 6862999522521609830416) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 9298140900131284402234) (lf 7583965261) (lf 7583965261)) (node (lf 1974481) (lf 7748308125674411048968) (lf 1974481) (lf 1974481))) (node (node (lf 119307280507017) (lf 819744752848519196) (lf 1098989367538040882) (lf 119307280507017)) (node (lf 12752224443) (lf 7822230218754297856024) (lf 12752224443) (lf 12752224443)) (node (lf 135804250415303) (lf 1157515273583230988) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566525) (lf 7748326142271943819276) (lf 8389566525) (lf 8389566525))) (node (node (lf 86441664234464075638292494) (lf 819750800632234030) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515697) (lf 9298140883638609985564) (lf 1515697) (lf 1515697)) (node (lf 999919527894007962) (lf 108862456905750) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375385) (lf 882783596854001678) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1155085) (lf 3227987) (lf 891797398681239574) (lf 1155085)) (node (lf 7315234829) (lf 1135039058432458864) (lf 7315234829) (lf 7315234829)) (node (lf 100344237589254090412032012) (lf 9372062976718496792620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16644636840) (lf 1062960569982205985) (lf 16644636840) (lf 16644636840))) (node (node (lf 114908697059465) (lf 878288798419763216) (lf 8707773014585280905242) (lf 114908697059465)) (node (lf 1098981675520925860) (lf 9298086833846011674640) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 9371927890719907987540) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 882780298319118344) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87421711769747) (lf 783715955963707422) (lf 1107996572161491012) (lf 87421711769747)) (node (lf 12685107381) (lf 6198817663272125448220) (lf 12685107381) (lf 12685107381)) (node (lf 9076798001593970114710) (lf 1157507577135939598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153061708849987774) (lf 7453367388276404027404) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8191210140627843104910) (lf 927840490224205876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 8855211861385427648542) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832804045) (lf 84671052791834) (lf 14832804045) (lf 14832804045)) (node (lf 3359007) (lf 1107996568537612302) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 11074084997) (lf 3375405) (lf 909811792090447892) (lf 11074084997)) (node (lf 99517145063557) (lf 900822190994817082) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477229061658451976) (lf 7600896314765679738910) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 17114587355) (lf 108862658322468) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552966797) (lf 3309933) (lf 7453367393773962166294) (lf 112711552966797)) (node (lf 11879702671) (lf 6641530507245635469328) (lf 11879702671) (lf 11879702671)) (node (lf 8117504253868195217548) (lf 9298140896832749518900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 7748263089678137262088) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47830836387863) (lf 774708756306296856) (lf 1107993271479074852) (lf 47830836387863)) (node (lf 3825655833) (lf 6862900447727854010392) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045651) (lf 1157502079175065608) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144050661371822294) (lf 1108019657879486472) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 8043618172539877081226) (lf 783718705078321192) (lf 1108015264262094922) (lf 8043618172539877081226)) (node (lf 8523341855) (lf 7600842270470639566876) (lf 8523341855) (lf 8523341855)) (node (lf 14564270233) (lf 90170758299668) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 738668406630416398) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 3473729) (lf 115454224252948) (lf 40134926016521)) (node (lf 450567) (lf 1135017068199903304) (lf 450567) (lf 450567)) (node (lf 7969930299079227113608) (lf 9150566932148176764958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1827037) (lf 141303082745906) (lf 1827037) (lf 1827037))) (node (node (lf 87420906365067) (lf 3424633) (lf 1108019658819010582) (lf 87420906365067)) (node (lf 11879702673) (lf 8043492064049366286352) (lf 11879702673) (lf 11879702673)) (node (lf 13893197967) (lf 8043681238323460374586) (lf 13893197967) (lf 13893197967)) (node (lf 139654084772046) (lf 74770146295816) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 118209782210711) (lf 981891931351760920) (lf 909834881834975282) (lf 118209782210711)) (node (lf 16711622825) (lf 7822194189957278826520) (lf 16711622825) (lf 16711622825)) (node (lf 990910679573217476) (lf 1157559253780561928) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641107641) (lf 6051207673089068548108) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 990895282853224602) (lf 837764099630121004) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1056825) (lf 9297996768450533867548) (lf 1056825) (lf 1056825)) (node (lf 121510733439179) (lf 16510099476) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375377) (lf 7453178238191565750286) (lf 3375377) (lf 3375377)))) (node (node (node (lf 756688309946753156) (lf 3244363) (lf 1062960569982205972) (lf 756688309946753156)) (node (lf 163831125229612) (lf 1117009266760155220) (lf 163831125229612) (lf 163831125229612)) (node (lf 8043708269824413548682) (lf 8043618180232095678508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925315) (lf 141303754555460) (lf 1925315) (lf 1925315))) (node (node (lf 9346855575561) (lf 3506557) (lf 891820488694202394) (lf 9346855575561)) (node (lf 33538661834773) (lf 9371765723749927010320) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965201) (lf 9372026963314640552008) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 693629112761401352) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878685320454294) (lf 918823944650850332) (lf 135254023749682) (lf 972878685320454294)) (node (lf 12752216218) (lf 7379535382582227583000) (lf 12752216218) (lf 12752216218)) (node (lf 135804653068499) (lf 1157532865769537548) (lf 135804653068499) (lf 135804653068499)) (node (lf 139104664395965) (lf 7231862344203410636812) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87421577519247) (lf 927837191689322542) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105521) (lf 6420223629252828135454) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 1157536164975558678) (lf 8389369947) (lf 8389369947)) (node (lf 3490073) (lf 1062927584633176078) (lf 3490073) (lf 3490073)))) (node (node (node (lf 42334217805837) (lf 3391829) (lf 9002704744784033169430) (lf 42334217805837)) (node (lf 130304007577765) (lf 1144052854756982908) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 8043618181331607306286) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925323) (lf 141303754604618) (lf 1925323) (lf 1925323))) (node (node (lf 7674638256168252850316) (lf 810737552788455440) (lf 9002956948562189631514) (lf 7674638256168252850316)) (node (lf 1098981675520925860) (lf 9372026932528314974224) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505596499) (lf 9372026971011221946454) (lf 185823505596499) (lf 185823505596499)) (node (lf 136905641074869) (lf 1062924286098292744) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558611) (lf 837759151492251678) (lf 1108015263859441732) (lf 102814874558611)) (node (lf 12685058221) (lf 7379409283991684235292) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 738678859104550926) (lf 8120901719) (lf 8120901719)) (node (lf 1056889) (lf 909835985775837196) (lf 1056889) (lf 1056889))) (node (node (lf 270365) (lf 1080962877555081268) (lf 270365) (lf 270365)) (node (lf 117111478853765) (lf 7379481342685233922078) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832738461) (lf 108861986185242) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 1108015260235563022) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1138821) (lf 3260709) (lf 882787994900283412) (lf 1138821)) (node (lf 1319065) (lf 900819991971561526) (lf 1319065) (lf 1319065)) (node (lf 954873085387358340) (lf 6715425577628246376478) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6376087631) (lf 1157536165243994138) (lf 6376087631) (lf 6376087631))) (node (node (lf 95117487743115) (lf 3539287) (lf 7748371183765775745046) (lf 95117487743115)) (node (lf 130304812884109) (lf 6346364587667236257808) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629963) (lf 9371927869829187059758) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 1098993768604794962) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161240211) (lf 927831143100301328) (lf 882795691481907236) (lf 14161240211)) (node (lf 135802102669463) (lf 6346382606463792283672) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410953375891) (lf 9298276025712291807322) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513849524) (lf 7748515291257270468616) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 102815008776339) (lf 918841536971112478) (lf 135253487829066) (lf 102815008776339)) (node (lf 16980091037) (lf 8855148809891132719132) (lf 16980091037) (lf 16980091037)) (node (lf 8120901705) (lf 108862456840206) (lf 8120901705) (lf 8120901705)) (node (lf 2105585) (lf 7748542315054057996300) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1006706695) (lf 3195187) (lf 90163309215764) (lf 1006706695)) (node (lf 810740302977712260) (lf 981886984287633466) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 110514274869385) (lf 9150422816960100646942) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114587343) (lf 1157554857613033508) (lf 17114587343) (lf 17114587343))) (node (node (lf 7527046286980775231620) (lf 3441009) (lf 909835986446925846) (lf 7527046286980775231620)) (node (lf 3288719401) (lf 9371648630159615164432) (lf 3288719401) (lf 3288719401)) (node (lf 1504253957957607438) (lf 9371783759039157452854) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1135037413930401964) (lf 639585917232857096) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10256777044239291973655) (lf 819744752580083736) (lf 7748542328248197529636) (lf 10256777044239291973655)) (node (lf 3825541145) (lf 8043492068447412797464) (lf 3825541145) (lf 3825541145)) (node (lf 102762089264516544363790356) (lf 88519813251080) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 8707502790911056789516) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069837) (lf 918826693899681832) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819292335) (lf 6863008536317934354460) (lf 12819292335) (lf 12819292335)) (node (lf 6241869899) (lf 13288874004) (lf 6241869899) (lf 6241869899)) (node (lf 3383707) (lf 135249459838990) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152083657170950) (lf 3195205) (lf 909834881834975252) (lf 9740205152083657170950)) (node (lf 2751766537) (lf 1117004868713644108) (lf 2751766537) (lf 2751766537)) (node (lf 181424653697099) (lf 9298275992726942973982) (lf 181424653697099) (lf 181424653697099)) (node (lf 1810649) (lf 108864805806148) (lf 1810649) (lf 1810649))) (node (node (lf 113811198713999) (lf 3187075) (lf 7748371185964799000602) (lf 113811198713999)) (node (lf 11879653521) (lf 6862963493724590800912) (lf 11879653521) (lf 11879653521)) (node (lf 8191291231262545068174) (lf 8043708259921224646714) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 135249057185800) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 1144003925751349272) (lf 111063962566706) (lf 963870386419851410)) (node (lf 4228341787) (lf 9371720692151699734552) (lf 4228341787) (lf 4228341787)) (node (lf 1761367) (lf 725162012774154252) (lf 1761367) (lf 1761367)) (node (lf 8389353531) (lf 8707538819708075819020) (lf 8389353531) (lf 8389353531))) (node (node (lf 34636696870935) (lf 963864889196724268) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 9371864809538799108124) (lf 1564849) (lf 1564849)) (node (lf 122610245001371) (lf 738678859641421846) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522833) (lf 7231862345302922264590) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3440973) (lf 135254023749652) (lf 9597722763)) (node (lf 3288703013) (lf 1135024764781297750) (lf 3288703013) (lf 3288703013)) (node (lf 44535388921925) (lf 9298077842039919706156) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081609) (lf 129755660517409) (lf 16712081609) (lf 16712081609))) (node (node (lf 82208726765350394861289480) (lf 3473791) (lf 1107993270807986202) (lf 82208726765350394861289480)) (node (lf 33538661720085) (lf 9297996761853464100880) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432137) (lf 9372026965513663807564) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 8707556831907562078216) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859676187) (lf 1116982328255512604) (lf 945864786552963140) (lf 50029859676187)) (node (lf 8389107771) (lf 7822338305145354944536) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068487) (lf 945844441829752844) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060608667254972) (lf 9002749775282748817420) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 122608365592731) (lf 1116988376039227438) (lf 122608365592731) (lf 122608365592731)) (node (lf 1663171) (lf 6862963501421172195358) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 1098966829831716886) (lf 8389369933) (lf 8389369933)) (node (lf 3293467) (lf 1107993270002679822) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 1062931982679457812) (lf 1204363)) (node (lf 29140078370853) (lf 963870386754863158) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263121064130) (lf 8043591150937750011934) (lf 113263121064130) (lf 113263121064130)) (node (lf 8523604055) (lf 1098966830100152346) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552835723) (lf 3440993) (lf 882787994900512790) (lf 112711552835723)) (node (lf 1062952877965025420) (lf 7822104113566684741648) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 114912724033677) (lf 9371765743541136310324) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639378441399271468) (lf 135255769227372) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 46732801155093) (lf 1080953530431176720) (lf 1062939679261081636) (lf 46732801155093)) (node (lf 1107989974287310998) (lf 7600761203478323494936) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8043744303020015894674) (lf 9372081032898448162936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204444672215) (lf 1098987169857306632) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120409073901723) (lf 963859941058854942) (lf 1099008064738984044) (lf 120409073901723)) (node (lf 4228341791) (lf 6862945485923151052828) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 1062927584633036814) (lf 14564384969) (lf 14564384969)) (node (lf 3227907) (lf 8707809035685718540300) (lf 3227907) (lf 3227907)))) (node (node (node (lf 122887) (lf 3326259) (lf 945846087204503572) (lf 122887)) (node (lf 385065) (lf 1135009371618508858) (lf 385065) (lf 385065)) (node (lf 13490512009) (lf 8043699237328807100446) (lf 13490512009) (lf 13490512009)) (node (lf 778329) (lf 107762944606258) (lf 778329) (lf 778329))) (node (node (lf 25840603766799) (lf 3539313) (lf 8707773012386257649686) (lf 25840603766799)) (node (lf 3288702993) (lf 6641539514444890226704) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 9371864823832450269238) (lf 14027448519) (lf 14027448519)) (node (lf 17114734799) (lf 7748272096877392019464) (lf 17114734799) (lf 17114734799))) (node (node (lf 100615582834835) (lf 918823944382414872) (lf 8707809048879858073636) (lf 100615582834835)) (node (lf 12416639145) (lf 9371657641756916432920) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771155) (lf 108862456791048) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710125068344) (lf 76969169551372) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85837127663781805736280076) (lf 981877088682983464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 7527109337371195686940) (lf 17114325167) (lf 17114325167)) (node (lf 6376087635) (lf 115459526115348) (lf 6376087635) (lf 6376087635)) (node (lf 3195149) (lf 891795199121080334) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92919001325701) (lf 3342661) (lf 135253084110868) (lf 92919001325701)) (node (lf 12416524453) (lf 1080977171206242382) (lf 12416524453) (lf 12416524453)) (node (lf 129206509478091) (lf 9372026945722454507560) (lf 129206509478091) (lf 129206509478091)) (node (lf 1777873) (lf 945863684692525124) (lf 1777873) (lf 1777873))) (node (node (lf 113811198828687) (lf 3309947) (lf 882790193923768346) (lf 113811198828687)) (node (lf 168228903354419) (lf 9297933711458680799248) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 9371909862027747311674) (lf 7583965263) (lf 7583965263)) (node (lf 1657395039200477232) (lf 7231799291609604079624) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 84628054252200188107210772) (lf 774708756574732316) (lf 16510402610) (lf 84628054252200188107210772)) (node (lf 3959840795) (lf 7822203197156533583896) (lf 3959840795) (lf 3959840795)) (node (lf 119311441748167) (lf 1157509776025010188) (lf 119311441748167) (lf 119311441748167)) (node (lf 207816154103866) (lf 693631311784656908) (lf 207816154103866) (lf 207816154103866))) (node (node (lf 52231030431771) (lf 1135001675037114412) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 9371909845535072895004) (lf 1548465) (lf 1548465)) (node (lf 999920078253867162) (lf 882794047717539862) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326229) (lf 8707601871202370748430) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13624270987) (lf 3457359) (lf 6051225692985136201750) (lf 13624270987)) (node (lf 3020201997) (lf 1135026963804553306) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710733) (lf 9298140892434703007788) (lf 59928551710733) (lf 59928551710733)) (node (lf 16644964552) (lf 16510402721) (lf 16644964552) (lf 16644964552))) (node (node (lf 82209907429036952849055752) (lf 878285499884830736) (lf 1098987171065266202) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 8043699229632225706000) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 9372026966613175435342) (lf 14027399313) (lf 14027399313)) (node (lf 1675405039931916340) (lf 7748371176069194350600) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270064574955225115) (lf 878294296917508126) (lf 7748542345840383574084) (lf 1270064574955225115)) (node (lf 4094009373) (lf 9372026936926361485336) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571222) (lf 1098966829160628236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783967) (lf 945832893065084940) (lf 17114783967) (lf 17114783967))) (node (node (lf 7010483411371519295630) (lf 837768497676632116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463857270853) (lf 7822194193255813709854) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 738675003700289562) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 135253218934798) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 84665750994964) (lf 1597587)) (node (lf 160532187676709) (lf 1135007172595253302) (lf 160532187676709) (lf 160532187676709)) (node (lf 44535120437257) (lf 9371765731446508404766) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523603999) (lf 882795691481792545) (lf 8523603999) (lf 8523603999))) (node (node (lf 95118293049477) (lf 3539297) (lf 1062931982679687190) (lf 95118293049477)) (node (lf 401455) (lf 9371630615761105649680) (lf 401455) (lf 401455)) (node (lf 130305886822541) (lf 7822338320538517733428) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 630578717978099720) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1243039680132513813) (lf 734173610880778264) (lf 7748515306650433257508) (lf 1243039680132513813)) (node (lf 1515577) (lf 6346391613663047041048) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 141303082745889) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 1107996568134959112) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8043618172539944263826) (lf 1116982328389730334) (lf 9002956974950468698186) (lf 8043618172539944263826)) (node (lf 8523341879) (lf 9371720694350722990108) (lf 8523341879) (lf 8523341879)) (node (lf 16711885013) (lf 88521021014036) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 1108019658147921932) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209159) (lf 3375425) (lf 107756703334420) (lf 40133852209159)) (node (lf 3691372551) (lf 981894680869027912) (lf 3691372551) (lf 3691372551)) (node (lf 13490495625) (lf 8043735266125826129950) (lf 13490495625) (lf 13490495625)) (node (lf 729121) (lf 111061479538738) (lf 729121) (lf 729121))) (node (node (lf 43433863667727) (lf 3252619) (lf 9002956946363166375958) (lf 43433863667727)) (node (lf 7583703057) (lf 7600770206279531741200) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 9372026953419035902006) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114685615) (lf 675614712372822024) (lf 17114685615) (lf 17114685615))) (node (node (lf 118209782161559) (lf 954852741401444376) (lf 1108015261711958052) (lf 118209782161559)) (node (lf 12416622745) (lf 7379472332187444281368) (lf 12416622745) (lf 12416622745)) (node (lf 134704738771141) (lf 1157540562082611208) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130745) (lf 1062926485121302540) (lf 16712130745) (lf 16712130745))) (node (node (lf 121508719730843) (lf 783720904101576748) (lf 121508719730843) (lf 121508719730843)) (node (lf 499761) (lf 8043618171436002656284) (lf 499761) (lf 499761)) (node (lf 50033349713947) (lf 134151224066068) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 6051225688587089690638) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187435657) (lf 3490121) (lf 134153707094036) (lf 110511187435657)) (node (lf 828759099802157192) (lf 963886879429279828) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 129206375243915) (lf 7527091331768779194412) (lf 129206375243915) (lf 129206375243915)) (node (lf 1712289) (lf 1098986072023400516) (lf 1712289) (lf 1712289))) (node (node (lf 927837191354318991) (lf 3416479) (lf 1062934181702942746) (lf 927837191354318991)) (node (lf 31339638579221) (lf 7822230214356251344912) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448785) (lf 9371927876426256826426) (lf 5436448785) (lf 5436448785)) (node (lf 1974449) (lf 8707538817509052563464) (lf 1974449) (lf 1974449))) (node (node (lf 119309428007063) (lf 837759151358033948) (lf 135253486813234) (lf 119309428007063)) (node (lf 104466222637210) (lf 7896017195049270280216) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441649815) (lf 88520081686540) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389500989) (lf 8707556834106585333772) (lf 8389500989) (lf 8389500989))) (node (node (lf 86441664369572614550798358) (lf 837765199141748782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 9371927859933582409756) (lf 1515681) (lf 1515681)) (node (lf 1810525) (lf 141300532953110) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 108861181018126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 24740957921293) (lf 3277139) (lf 7453178242589612261398) (lf 24740957921293)) (node (lf 59926403915789) (lf 1144046257687216240) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 9372080991117006307372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136355549610152) (lf 1157554860163170378) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 114910844559503) (lf 756694357259911184) (lf 9002920919765170602010) (lf 114910844559503)) (node (lf 134153036562613) (lf 8043735258429244735504) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033618231379) (lf 9372026969911710318676) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706483601589) (lf 108860778364936) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 87421711769739) (lf 878297595452440606) (lf 8707809066472044118084) (lf 87421711769739)) (node (lf 12685107373) (lf 6346391615862070296604) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 725164211931660302) (lf 1777753) (lf 1777753)) (node (lf 2105473) (lf 7748515293456293724172) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843072142) (lf 954862087988478004) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 178126521466949) (lf 9297933719155262193694) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353237) (lf 141297579343898) (lf 16980353237) (lf 16980353237)) (node (lf 3408159) (lf 8707809036785230168078) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 13221568645) (lf 3391789) (lf 945840589646282772) (lf 13221568645)) (node (lf 99517413499013) (lf 918836589504331834) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039078920) (lf 7822257243650597011486) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14967070879) (lf 141300533067812) (lf 14967070879) (lf 14967070879))) (node (node (lf 6346382602072256233604) (lf 3342701) (lf 7748515298953851863062) (lf 6346382602072256233604)) (node (lf 12819226767) (lf 6862891436130552741904) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132620) (lf 9372026952319524274228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127393965) (lf 8707493781512778776584) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447000599) (lf 878296495538143256) (lf 945864784405479460) (lf 47832447000599)) (node (lf 8120639543) (lf 7379409281792660979736) (lf 8120639543) (lf 8120639543)) (node (lf 64327135158341) (lf 725157614459142152) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822262) (lf 6051171644292049518604) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1286173) (lf 810740302842593320) (lf 9003074072938827055186) (lf 1286173)) (node (lf 12819325111) (lf 7822203199355556839452) (lf 12819325111) (lf 12819325111)) (node (lf 16711884953) (lf 10804936724) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 78068681179150) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 129749620244500) (lf 40134926082057)) (node (lf 1324087980348211206) (lf 1144024267454660680) (lf 1324087980348211206) (lf 1324087980348211206)) (node (lf 1663051) (lf 9298140884738121613342) (lf 1663051) (lf 1663051)) (node (lf 1827033) (lf 134151224066098) (lf 1827033) (lf 1827033))) (node (node (lf 96216999387275) (lf 3449251) (lf 738675004639838234) (lf 96216999387275)) (node (lf 16174686383) (lf 8855148803294062952464) (lf 16174686383) (lf 16174686383)) (node (lf 14966972615) (lf 7822338323837052616762) (lf 14966972615) (lf 14966972615)) (node (lf 139654084772014) (lf 108860778119176) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 819742003801809042) (lf 1080953530968047640) (lf 945863679390810162) (lf 819742003801809042)) (node (lf 16711622809) (lf 8043555118842196099096) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269854716114) (lf 141303754063880) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16711884985) (lf 675616913275142156) (lf 16711884985) (lf 16711884985))) (node (node (lf 8117414157133615939724) (lf 900814494413422636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401441) (lf 9371783744745506291740) (lf 401441) (lf 401441)) (node (lf 121510733439131) (lf 17248993300) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408145) (lf 7748326143371455447054) (lf 3408145) (lf 3408145)))) (node (node (node (lf 900803498022609028) (lf 3260747) (lf 1098989367538040852) (lf 900803498022609028)) (node (lf 19998818348) (lf 1135023665269669972) (lf 19998818348) (lf 19998818348)) (node (lf 8634004080183119200394) (lf 9371783753541599313964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925283) (lf 111063962566689) (lf 1925283) (lf 1925283))) (node (node (lf 26939175854093) (lf 3539325) (lf 7453367395972985421850) (lf 26939175854093)) (node (lf 64325524299827) (lf 7527109330774125920272) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 9372081006510169096264) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 7231817306008113594376) (lf 16577880275) (lf 16577880275))) (node (node (lf 7969822190145161576584) (lf 954852741669879836) (lf 1099008059235991602) (lf 7969822190145161576584)) (node (lf 1548349) (lf 7527109335172172431384) (lf 1548349) (lf 1548349)) (node (lf 122609976631447) (lf 108861046661132) (lf 122609976631447) (lf 122609976631447)) (node (lf 139104127525053) (lf 891802895568371724) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 105014032031895) (lf 954858789453594670) (lf 105014032031895) (lf 105014032031895)) (node (lf 2105505) (lf 6862945487022662680606) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 945844442500841494) (lf 6241869853) (lf 6241869853)) (node (lf 3522841) (lf 1098956382189010958) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1206988891270283277) (lf 3539285) (lf 1107970180795023382) (lf 1206988891270283277)) (node (lf 130304007577741) (lf 1144052856904466556) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 8855274920576303972398) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1062964968028782625) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850312) (lf 819744752043212816) (lf 1108000967389495322) (lf 7674638256168252850312)) (node (lf 1499191) (lf 9372062961325334003728) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 9372062999808240975958) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664330421) (lf 1098953083654127624) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120407060603027) (lf 878304192522305566) (lf 1108019661906018372) (lf 120407060603027)) (node (lf 12685058205) (lf 7600770212876601507868) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 88520215904270) (lf 5973401625) (lf 5973401625)) (node (lf 1056881) (lf 945864782794866700) (lf 1056881) (lf 1056881))) (node (node (lf 270361) (lf 1116991674574110772) (lf 270361) (lf 270361)) (node (lf 117111747289221) (lf 7527055295275178770462) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353181) (lf 108862456938522) (lf 16980353181) (lf 16980353181)) (node (lf 3522847) (lf 1108019658282139662) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1204357) (lf 3309861) (lf 108861717659668) (lf 1204357)) (node (lf 1319057) (lf 918834390481076278) (lf 1319057) (lf 1319057)) (node (lf 954875284410613892) (lf 6862999530218191224862) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8523604059) (lf 945844442769276954) (lf 8523604059) (lf 8523604059))) (node (node (lf 112709673787531) (lf 3318163) (lf 8707601875600417259542) (lf 112709673787531)) (node (lf 846773498580074636) (lf 6420151563962208682000) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 9372026949020989390894) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441600868428) (lf 135254024396882) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 115459056910483) (lf 954852740864573456) (lf 108862657413156) (lf 115459056910483)) (node (lf 135802505322647) (lf 6420169582758764707864) (lf 135802505322647) (lf 135802505322647)) (node (lf 133605092909203) (lf 9372081016405773746266) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982617780) (lf 909835985507401736) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407194820755) (lf 927831144039825438) (lf 1062964974068793426) (lf 120407194820755)) (node (lf 1564735) (lf 9150296715071022415900) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 909805195020738574) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 8707773006888699510796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3227955) (lf 882795691481792532) (lf 1543577607)) (node (lf 810742502000967812) (lf 981891933633462330) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399367) (lf 9297996769550045495326) (lf 14027399367) (lf 14027399367)) (node (lf 14966972575) (lf 1098968476816801825) (lf 14966972575) (lf 14966972575))) (node (node (lf 7527046286980976582788) (lf 3457393) (lf 1062958373777801238) (lf 7527046286980976582788)) (node (lf 3288719377) (lf 6198817656675055681552) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 9371846809433940754486) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135039063399170220) (lf 7231763262812585050120) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10256777044238889312262) (lf 837759151089598488) (lf 8707773020082839044132) (lf 10256777044238889312262)) (node (lf 8120639529) (lf 8855148807692109463576) (lf 8120639529) (lf 8120639529)) (node (lf 102762974726248130400632852) (lf 141296371384328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693423836756607064) (lf 675616911396077580) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 85835946946058649289785356) (lf 927833893154439208) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819292319) (lf 8043600157037493141532) (lf 12819292319) (lf 12819292319)) (node (lf 51133398212635) (lf 17248600084) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 5682272792713718054926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432581) (lf 3227973) (lf 945863679390810132) (lf 84122371432581)) (node (lf 10920724719606218129416) (lf 1135019267223158860) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 181425459003467) (lf 9372080983420424912926) (lf 181425459003467) (lf 181425459003467)) (node (lf 1810641) (lf 141300533329988) (lf 1810641) (lf 1810641))) (node (node (lf 96217938911371) (lf 3219847) (lf 8707601877799440515098) (lf 96217938911371)) (node (lf 16174686377) (lf 7527046280379342618640) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 9298086856935755857978) (lf 1712209) (lf 1712209)) (node (lf 1657395039200706640) (lf 5682272789415183171592) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 1253401) (lf 734173611149213724) (lf 115462009143346) (lf 1253401)) (node (lf 516155) (lf 6862972505321892069400) (lf 516155) (lf 516155)) (node (lf 1540282755513507922) (lf 1157507577001721868) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 8523571259) (lf 9002686724887965515788) (lf 8523571259) (lf 8523571259))) (node (node (lf 52228882915351) (lf 981879287706239020) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 9298113862040845713436) (lf 1564833) (lf 1564833)) (node (lf 120410684874907) (lf 88520752775190) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 891802895702589454) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10403029131) (lf 3457357) (lf 1099008059235991572) (lf 10403029131)) (node (lf 3288702989) (lf 1144031964036055126) (lf 3288702989) (lf 3288702989)) (node (lf 59928551710789) (lf 9371864818334892130348) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712081577) (lf 141303083483244) (lf 16712081577) (lf 16712081577))) (node (node (lf 82209907356971112272592904) (lf 3506559) (lf 909835986715361306) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 9371783738148436525072) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 9298276018015710412876) (lf 16174948557) (lf 16174948557)) (node (lf 66528305913909) (lf 9002704737087451774984) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738724379) (lf 1134996726765027356) (lf 1062958376864809028) (lf 50031738724379)) (node (lf 4094074925) (lf 9371864807339775852568) (lf 4094074925) (lf 4094074925)) (node (lf 122609976533143) (lf 1157540562351046668) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445872510601273245884) (lf 882782497342373900) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105014031999119) (lf 1135002774548742190) (lf 105014031999119) (lf 105014031999119)) (node (lf 1728707) (lf 7379472335485979164702) (lf 1728707) (lf 1728707)) (node (lf 6241755165) (lf 1157559254720086038) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 909835985910054926) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335435) (lf 3522857) (lf 1098960780235292692) (lf 1335435)) (node (lf 1315079681447624741) (lf 981884785264377910) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 117661167575234) (lf 6863008537417445982238) (lf 117661167575234) (lf 117661167575234)) (node (lf 6376054815) (lf 135250736005146) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293082253) (lf 3473761) (lf 108861717889046) (lf 95118293082253)) (node (lf 1062952877763625100) (lf 7895891089861657165840) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306155323533) (lf 7822257255745224917044) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 141303754883180) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801187861) (lf 1116982327450206224) (lf 1098968476816916516) (lf 46732801187861)) (node (lf 135252279746710) (lf 8043483061248158040088) (lf 135252279746710) (lf 135252279746710)) (node (lf 8929188018558074372242) (lf 88519813898248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672183) (lf 135253218885640) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 120409073868947) (lf 981874339568369694) (lf 135255769530476) (lf 120409073868947)) (node (lf 8523341883) (lf 6862963500321660567580) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 1157554856136638478) (lf 16711885015) (lf 16711885015)) (node (lf 3252619) (lf 9002956940865608237068) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 3391797) (lf 1062939679260966932) (lf 188423)) (node (lf 3691323399) (lf 1144016570873266234) (lf 3691323399) (lf 3691323399)) (node (lf 14027399365) (lf 9371864810638310735902) (lf 14027399365) (lf 14027399365)) (node (lf 761945) (lf 13287964705) (lf 761945) (lf 761945))) (node (node (lf 43432789811215) (lf 3178869) (lf 9002920917566147346454) (lf 43432789811215)) (node (lf 7583703085) (lf 6862900443329807499280) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 9371900852629469298742) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114734767) (lf 8707502788712033533960) (lf 17114734767) (lf 17114734767))) (node (node (lf 118207768879251) (lf 918841536568459288) (lf 9002956954059747770404) (lf 118207768879251)) (node (lf 12416639129) (lf 6862945483724127797272) (lf 12416639129) (lf 12416639129)) (node (lf 121510330785989) (lf 141300532838408) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130805) (lf 882782497342128140) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663781805736230924) (lf 1080956280485314600) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 7600896313666168111132) (lf 17114325151) (lf 17114325151)) (node (lf 52232909840411) (lf 141301337702420) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7453160223793056235534) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187370117) (lf 3375433) (lf 111063962566676) (lf 110511187370117)) (node (lf 11342749833) (lf 1117005968225271886) (lf 11342749833) (lf 11342749833)) (node (lf 113813212455051) (lf 9372080988917983051816) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105561) (lf 1157540566109143108) (lf 2105561) (lf 2105561))) (node (node (lf 783713206245908618) (lf 3342715) (lf 108861986324506) (lf 783713206245908618)) (node (lf 168229171789875) (lf 9371720687753653223440) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 8855419042361449857082) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132188794928) (lf 891795198718427144) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 84628054252200188107210760) (lf 783715955829489692) (lf 945866977925742642) (lf 84628054252200188107210760)) (node (lf 483355) (lf 6715425574329711493144) (lf 483355) (lf 483355)) (node (lf 135804250415315) (lf 738667307118895116) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 7231817308207136849932) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 1144008874291871788) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548449) (lf 8855419025868775440412) (lf 1548449) (lf 1548449)) (node (lf 999920078253801626) (lf 1157532866440626198) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 9002749776382260445198) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13624369291) (lf 3539279) (lf 693636809342795798) (lf 13624369291)) (node (lf 7315234853) (lf 1144034163059310682) (lf 7315234853) (lf 7315234853)) (node (lf 59928551661581) (lf 9371927868729675431980) (lf 59928551661581) (lf 59928551661581)) (node (lf 16644964520) (lf 17248993478) (lf 16644964520) (lf 16644964520))) (node (node (lf 79724190736521) (lf 734172510832263184) (lf 135253219033114) (lf 79724190736521)) (node (lf 134702859460773) (lf 9298077826646756917264) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948497) (lf 9372081009808703979598) (lf 16174948497) (lf 16174948497)) (node (lf 1675407238955171892) (lf 8707601867903835865096) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064576834273307) (lf 774708756708950046) (lf 8707773037675025088580) (lf 1270064576834273307)) (node (lf 8389107757) (lf 9372062965723380514840) (lf 8389107757) (lf 8389107757)) (node (lf 9076770979996205891734) (lf 141296773791758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783935) (lf 1062926485121548300) (lf 17114783935) (lf 17114783935))) (node (node (lf 8191075032088930599054) (lf 900818892459933748) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459212463857270853) (lf 7895981169550786134046) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353243) (lf 738678859909857306) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 7748542316153569624078) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 873787397950750852) (lf 3309867) (lf 882790193923571732) (lf 873787397950750852)) (node (lf 99517413531813) (lf 1144014371850010678) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 7379535385880762466334) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967070935) (lf 882795697723179044) (lf 14967070935) (lf 14967070935))) (node (node (lf 112710479093893) (lf 3178861) (lf 1098960780235522070) (lf 112710479093893)) (node (lf 516143) (lf 5829873768000938803216) (lf 516143) (lf 516143)) (node (lf 130306960629901) (lf 9371864822732938641460) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 7231754255613330292744) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 878288798956634136) (lf 8707745998485074772004) (lf 1237015)) (node (lf 3825655861) (lf 6420178589958019465240) (lf 3825655861) (lf 3825655861)) (node (lf 64327403610195) (lf 134151224172660) (lf 64327403610195) (lf 64327403610195)) (node (lf 135805995245751) (lf 9002956938666584981512) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8043618172539944263818) (lf 1134996726899245086) (lf 1108000970610720842) (lf 8043618172539944263818)) (node (lf 4228243487) (lf 6862972507520915324956) (lf 4228243487) (lf 4228243487)) (node (lf 14564368537) (lf 141297579147284) (lf 14564368537) (lf 14564368537)) (node (lf 3326211) (lf 675618010907705358) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666230281) (lf 3408193) (lf 13287964692) (lf 22541666230281)) (node (lf 450607) (lf 1080973872671359048) (lf 450607) (lf 450607)) (node (lf 14027399305) (lf 8043744273325080887326) (lf 14027399305) (lf 14027399305)) (node (lf 663585) (lf 115459526115378) (lf 663585) (lf 663585))) (node (node (lf 9961448981879765196806) (lf 3375481) (lf 1108000967121059862) (lf 9961448981879765196806)) (node (lf 11879702701) (lf 7822131135164449013776) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 9372062982216054931510) (lf 14966972619) (lf 14966972619)) (node (lf 15772278959) (lf 693629111150739464) (lf 15772278959) (lf 15772278959))) (node (node (lf 100615985488019) (lf 963859940656201752) (lf 1108019659758534692) (lf 100615985488019)) (node (lf 16711622837) (lf 7527046284777389129752) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 1157554855733985288) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114393) (lf 1098955282677137420) (lf 16712114393) (lf 16712114393))) (node (node (lf 846764701413228684) (lf 810742501865848876) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 466993) (lf 8855274910680699322396) (lf 466993) (lf 466993)) (node (lf 6107586587) (lf 134149076582420) (lf 6107586587) (lf 6107586587)) (node (lf 3260687) (lf 7231817309306648477710) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110512261177481) (lf 3539273) (lf 16510402580) (lf 110512261177481)) (node (lf 3959808045) (lf 981901277938794580) (lf 3959808045) (lf 3959808045)) (node (lf 129207314800843) (lf 9371765739143089799212) (lf 129207314800843) (lf 129207314800843)) (node (lf 9445732885817342951584) (lf 1157559257807093828) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 927837191354310794) (lf 3441021) (lf 1098962979258777626) (lf 927837191354310794)) (node (lf 64325255864371) (lf 8043591143241168617488) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965257) (lf 9372026955618059157562) (lf 7583965257) (lf 7583965257)) (node (lf 16174948529) (lf 9002686722688942260232) (lf 16174948529) (lf 16174948529))) (node (node (lf 828750302635278472) (lf 878304192388087836) (lf 1062964968028782642) (lf 828750302635278472)) (node (lf 104466222637210) (lf 7896026202248525037592) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415255) (lf 882782497342234636) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792886373586534460) (lf 1107970180123934732) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614550798350) (lf 900815593925050414) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105529) (lf 9372026939125384740892) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 909809593067249686) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 909805195020877838) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42333143965709) (lf 3293523) (lf 7748326147769501958166) (lf 42333143965709)) (node (lf 90673421238059478307602444) (lf 1144046259834699888) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114897932) (lf 7600896323561772761134) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941739) (lf 1098989367538040865) (lf 1941739) (lf 1941739))) (node (node (lf 97316510998665) (lf 774708755769425936) (lf 1107996569342918682) (lf 97316510998665)) (node (lf 134152768102564) (lf 9298140877041540218896) (lf 134152768102564) (lf 134152768102564)) (node (lf 185823237144659) (lf 9372062998708729348180) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 909801896485994504) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008792731) (lf 810737553727979550) (lf 1108000970208067652) (lf 102815008792731)) (node (lf 12685107357) (lf 6420178592157042720796) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 1157509776159227918) (lf 5973401685) (lf 5973401685)) (node (lf 1056895) (lf 8707745985290935238668) (lf 1056895) (lf 1056895))) (node (node (lf 1318945) (lf 963869287243235380) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 6641611579735509680158) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 882790193923629082) (lf 14832803997) (lf 14832803997)) (node (lf 3440927) (lf 9002956941965119864846) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 11074117765) (lf 3457325) (lf 1062934181702746132) (lf 11074117765)) (node (lf 6641602578041397330052) (lf 927843788759089210) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455614661) (lf 7896044219945569435678) (lf 114912455614661) (lf 114912455614661)) (node (lf 14967038159) (lf 909817295487451172) (lf 14967038159) (lf 14967038159))) (node (node (lf 7526974222789667537028) (lf 3285391) (lf 8707745990788493377558) (lf 7526974222789667537028)) (node (lf 104465417232526) (lf 7600761199080276983824) (lf 104465417232526) (lf 104465417232526)) (node (lf 8707854109071898083468) (lf 9372080995515052818484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399416012) (lf 639585915219591176) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 30238650327047) (lf 783715955561054232) (lf 1062958374717325348) (lf 30238650327047)) (node (lf 3825639465) (lf 7526983234382605828120) (lf 3825639465) (lf 3825639465)) (node (lf 46734814781461) (lf 141296371138568) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117028513516011702) (lf 7231763265011608305676) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15944730714125) (lf 819747502097350696) (lf 1108015264798965842) (lf 15944730714125)) (node (lf 12819325103) (lf 6862999529118679597084) (lf 12819325103) (lf 12819325103)) (node (lf 9150562459341049888920) (lf 17247387668) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3482023) (lf 909805195020632078) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061028098951421958) (lf 3522881) (lf 134148203626516) (lf 9740061028098951421958)) (node (lf 1384489) (lf 954875282128011340) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 9371927861033094037534) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827025) (lf 141303619682354) (lf 1827025) (lf 1827025))) (node (node (lf 113809185431691) (lf 3473785) (lf 7231862351899992031258) (lf 113809185431691)) (node (lf 11879686313) (lf 9297870661063897497616) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 8043699252721969889338) (lf 122609439662223) (lf 122609439662223)) (node (lf 131957100495022) (lf 909801896485748744) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 963857191877664914) (lf 1116982327987077144) (lf 1062957271447273522) (lf 963857191877664914)) (node (lf 1531963) (lf 8855211858086892765208) (lf 1531963) (lf 1531963)) (node (lf 1098997070630109380) (lf 88520081440780) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9445854497302812229816) (lf 891795198986862604) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282853224588) (lf 918828892922937388) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 96718788214909369626001440) (lf 7822338307344378200092) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733373595) (lf 725164212468531222) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440913) (lf 8707556835206096961550) (lf 3440913) (lf 3440913)))) (node (node (node (lf 900812294115631236) (lf 3293515) (lf 135253486813204) (lf 900812294115631236)) (node (lf 19998916652) (lf 981902377450422358) (lf 19998916652) (lf 19998916652)) (node (lf 8634058123378647646346) (lf 8043699245025388494892) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990819) (lf 111063963279434) (lf 1990819) (lf 1990819))) (node (node (lf 26939175854089) (lf 3359103) (lf 7748515301152875118618) (lf 26939175854089)) (node (lf 29140480991253) (lf 7822257235954015617040) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 9298113888429124780108) (lf 14027448521) (lf 14027448521)) (node (lf 135256306770130) (lf 891797397741715464) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 972878685320454280) (lf 963859940924637212) (lf 135255768793138) (lf 972878685320454280)) (node (lf 4094124085) (lf 7822257240352062128152) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164807) (lf 108862456823820) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204256988) (lf 7453223273088327909388) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 122606218076311) (lf 963865988708352046) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445588753034933305504) (lf 8043537107742221467678) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 1157540563022135318) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 135249460084750) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1207006484530069517) (lf 3359063) (lf 738672805616582678) (lf 1207006484530069517)) (node (lf 103915460010125) (lf 5756068777307456864272) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 9150422825756193669166) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930637) (lf 1062964971585765458) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7674638256168252833928) (lf 837759150552727568) (lf 9003074042152501477402) (lf 7674638256168252833928)) (node (lf 3825655859) (lf 9372080975723843518480) (lf 3825655859) (lf 3825655859)) (node (lf 118211795902611) (lf 9372081014206750490710) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863572) (lf 135249057431560) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 102814874558603) (lf 900809546275553310) (lf 945866985710436426) (lf 102814874558603)) (node (lf 16980091061) (lf 7822131141761518780444) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 882783596853862414) (lf 5973385289) (lf 5973385289)) (node (lf 2105599) (lf 1062958373106712588) (lf 2105599) (lf 2105599))) (node (node (lf 270353) (lf 1135006073083625524) (lf 270353) (lf 270353)) (node (lf 954875284611965122) (lf 7822203200455068467230) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 9298154428528259072156) (lf 141300532985882) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3178789) (lf 693636807732150292) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1335429) (lf 3326245) (lf 909809593067159572) (lf 1335429)) (node (lf 1351843) (lf 927841589735833654) (lf 1351843) (lf 1351843)) (node (lf 118211393167559) (lf 7822230222052832739358) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087583) (lf 1157540563290570778) (lf 6376087583) (lf 6376087583))) (node (node (lf 95118293049483) (lf 3375457) (lf 9002749780780306956310) (lf 95118293049483)) (node (lf 1062952877965025444) (lf 6641512492847125954576) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130305886871693) (lf 9372080992216517935150) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441600868396) (lf 141303754670162) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 29139004497941) (lf 963859940119330832) (lf 909817289648783396) (lf 29139004497941)) (node (lf 104465954168982) (lf 6862891440528599253016) (lf 104465954168982) (lf 104465954168982)) (node (lf 133605361344659) (lf 9372063014101892137072) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204444672243) (lf 945864782526431240) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 102815008776331) (lf 954852741804097566) (lf 1098993771087822930) (lf 102815008776331)) (node (lf 4228341815) (lf 9297870667660967264284) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 909815644944941070) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 9002920912068589207564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 3277107) (lf 108862657298452) (lf 73735)) (node (lf 3691372585) (lf 1080966176089964602) (lf 3691372585) (lf 3691372585)) (node (lf 14564270279) (lf 9371783745845017919518) (lf 14564270279) (lf 14564270279)) (node (lf 17114587295) (lf 1098968479837356068) (lf 17114587295) (lf 17114587295))) (node (node (lf 1171471) (lf 3482023) (lf 135253219000342) (lf 1171471)) (node (lf 7583703087) (lf 6346391609265000529936) (lf 7583703087) (lf 7583703087)) (node (lf 14027448523) (lf 8855355989767643299894) (lf 14027448523) (lf 14027448523)) (node (lf 17114734827) (lf 891790800671850504) (lf 17114734827) (lf 17114734827))) (node (node (lf 10256777044239291965446) (lf 878304192119652376) (lf 9002920925262728740900) (lf 10256777044239291965446)) (node (lf 8120639513) (lf 9150296712871999160344) (lf 8120639513) (lf 8120639513)) (node (lf 102762974726248130400518164) (lf 882794046778015752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13872528070710125068344) (lf 693631310173995020) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85837127537679366701088780) (lf 954855490918711336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 9371765730346996776988) (lf 17114325175) (lf 17114325175)) (node (lf 6241869851) (lf 111061479538708) (lf 6241869851) (lf 6241869851)) (node (lf 3211529) (lf 675618012786769934) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454789) (lf 3260741) (lf 1062957271447273492) (lf 92918464454789)) (node (lf 11879653541) (lf 1144026466477916236) (lf 11879653541) (lf 11879653541)) (node (lf 181425459019851) (lf 9371765736944066543656) (lf 181425459019851) (lf 181425459019851)) (node (lf 2105565) (lf 909834887673495620) (lf 2105565) (lf 2105565))) (node (node (lf 113810124955787) (lf 3244411) (lf 9002749782979330211866) (lf 113810124955787)) (node (lf 16174686353) (lf 7600833256674315042832) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 8043735281518988918842) (lf 5436465229) (lf 5436465229)) (node (lf 1657395039200706608) (lf 6051207670890045292552) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 13745439023113) (lf 878288799225069596) (lf 129755660517426) (lf 13745439023113)) (node (lf 3959840795) (lf 7379481339386699038744) (lf 3959840795) (lf 3959840795)) (node (lf 12617996333166656897046) (lf 693631310643806220) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 207816154382394) (lf 1107967981100646412) (lf 207816154382394) (lf 207816154382394))) (node (node (lf 34636696870927) (lf 1080958479508570156) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 9371900838335818137628) (lf 2105535) (lf 2105535)) (node (lf 999920078253867210) (lf 141297310908438) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277077) (lf 7453223274187839537166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13624254603) (lf 3490125) (lf 135255768793108) (lf 13624254603)) (node (lf 7315267629) (lf 1080983768276009050) (lf 7315267629) (lf 7315267629)) (node (lf 42336231399437) (lf 9371900847131911159852) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174882985) (lf 134153707462772) (lf 16174882985) (lf 16174882985))) (node (node (lf 82209907429036952849072140) (lf 3539327) (lf 945864783734390810) (lf 82209907429036952849072140)) (node (lf 93091568025198314593337380) (lf 9371846788543219826704) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432081) (lf 9372062994310682837068) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 1107970179855499272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 1144003926019784732) (lf 1098987173883838532) (lf 50031738740763)) (node (lf 4094074909) (lf 8043735262827291246616) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 1062926485121409036) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 108861046800396) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 1144009973803499566) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 7527046288075924013086) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 135250735972374) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 1062958373240930318) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 135249996726292) (lf 1597579)) (node (lf 160531650773029) (lf 1080963977066709046) (lf 160531650773029) (lf 160531650773029)) (node (lf 117661570228418) (lf 8043600158137004769310) (lf 117661570228418) (lf 117661570228418)) (node (lf 8523604047) (lf 141303754211354) (lf 8523604047) (lf 8523604047))) (node (node (lf 112710479126669) (lf 3490145) (lf 909809593067388950) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 8043465042451602014224) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 7896044232040197341236) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 630578715964833800) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1243039678521868309) (lf 734172511369134104) (lf 135250936479780) (lf 1243039678521868309)) (node (lf 1107989974287310998) (lf 9371648634557661675544) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206032956583854226) (lf 88520082333708) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775308983) (lf 8707773004689676255240) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6862900449933387776138) (lf 981891931754414110) (lf 135256306401396) (lf 6862900449933387776138)) (node (lf 4228309039) (lf 8043555121041219354652) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 88520752545812) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 1108000966449971212) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122313) (lf 3424565) (lf 1098968476816801812) (lf 1122313)) (node (lf 450601) (lf 954873083104755784) (lf 450601) (lf 450601)) (node (lf 14564270277) (lf 8043708244528061857822) (lf 14564270277) (lf 14564270277)) (node (lf 761937) (lf 13288874034) (lf 761937) (lf 761937))) (node (node (lf 43433863553039) (lf 3277173) (lf 1107996569074483222) (lf 43433863553039)) (node (lf 3288670225) (lf 7379409277394614468624) (lf 3288670225) (lf 3288670225)) (node (lf 14027448463) (lf 9371909859828724056118) (lf 14027448463) (lf 14027448463)) (node (lf 16174932143) (lf 9002650693891923230728) (lf 16174932143) (lf 16174932143))) (node (node (lf 100615985504407) (lf 927831143637172248) (lf 1108000968060583972) (lf 100615985504407)) (node (lf 16711622839) (lf 6420241640352802766872) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206611) (lf 909815644542287880) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554777) (lf 108861046554636) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 103914386186381) (lf 1134999476013858856) (lf 103914386186381) (lf 103914386186381)) (node (lf 9371806279240076607646) (lf 7822257242551085383708) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6376087579) (lf 141303082745876) (lf 6376087579) (lf 6376087579)) (node (lf 3260685) (lf 7748308128972945932302) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110512261111941) (lf 3424585) (lf 115462009143316) (lf 110512261111941)) (node (lf 11879653513) (lf 1135020366734786638) (lf 11879653513) (lf 11879653513)) (node (lf 129207314784459) (lf 7527055302971760164908) (lf 129207314784459) (lf 129207314784459)) (node (lf 1777825) (lf 1157554859760517188) (lf 1777825) (lf 1777825))) (node (node (lf 927828394321764490) (lf 3375485) (lf 909811792090644506) (lf 927828394321764490)) (node (lf 168229171806259) (lf 7527055287578597376016) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 9150566947541339553850) (lf 5436448841) (lf 5436448841)) (node (lf 1974509) (lf 7453160220494521352200) (lf 1974509) (lf 1974509))) (node (node (lf 84628054252200188107194376) (lf 810737553593761820) (lf 1062960569982206002) (lf 84628054252200188107194376)) (node (lf 104466222637210) (lf 6862999526919656341528) (lf 104466222637210) (lf 104466222637210)) (node (lf 119311441748119) (lf 738678858970333196) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566573) (lf 7453178237092054122508) (lf 8389566573) (lf 8389566573))) (node (node (lf 86440483642843358226989070) (lf 810743601377476654) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 2105533) (lf 9150566931048665137180) (lf 2105533) (lf 2105533)) (node (lf 990912328639266970) (lf 108861717749782) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277079) (lf 1107975677816373262) (lf 3277079) (lf 3277079)))) (node (node (node (lf 909811796654784651) (lf 3162451) (lf 7231817313704694988822) (lf 909811796654784651)) (node (lf 4094009357) (lf 1117024659922944112) (lf 4094009357) (lf 4094009357)) (node (lf 100344827939109294114947140) (lf 9372026947921477763116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16107765928) (lf 945866977925742625) (lf 16107765928) (lf 16107765928))) (node (node (lf 97316511015049) (lf 734173610343907344) (lf 7748542322750639390746) (lf 97316511015049)) (node (lf 103366442524836) (lf 9371864802941729341456) (lf 103366442524836) (lf 103366442524836)) (node (lf 8855378520966094717072) (lf 9298140914424935563348) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664576213) (lf 9002749773083725561864) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1270064576834289691) (lf 878296495940796446) (lf 9002920942854914785348) (lf 1270064576834289691)) (node (lf 8389107741) (lf 9372080980121890029592) (lf 8389107741) (lf 8389107741)) (node (lf 9076798002144061472918) (lf 725162012908371982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114587327) (lf 1098955282677383180) (lf 17114587327) (lf 17114587327))) (node (node (lf 8191210140627843104918) (lf 918833290969448500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 178125984563269) (lf 8043555122140730982430) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832853149) (lf 88521021210650) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 8707773007988211138574) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 9463472261) (lf 3326251) (lf 108861986127892) (lf 9463472261)) (node (lf 95119098552453) (lf 1144021519950659638) (lf 95119098552453) (lf 95119098552453)) (node (lf 1477229061658452036) (lf 7527109338470707314718) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 14967070927) (lf 108862657298465) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552835717) (lf 3244397) (lf 135249996955670) (lf 112711552835717)) (node (lf 385039) (lf 6420169578360718196752) (lf 385039) (lf 385039)) (node (lf 8707854109071898132676) (lf 9150539922645040398388) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 7453115184498247565320) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650343447) (lf 756694357796782104) (lf 9002893903664964468772) (lf 30238650343447)) (node (lf 3825655849) (lf 6641539518842936737816) (lf 3825655849) (lf 3825655849)) (node (lf 51132995625029) (lf 725156514947497992) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310192311) (lf 1108000966181535752) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8043618171440365453450) (lf 774711505823563816) (lf 9003074068540780544074) (lf 8043618171440365453450)) (node (lf 8523341871) (lf 7527055294175667142684) (lf 8523341871) (lf 8523341871)) (node (lf 16711885001) (lf 90162369667092) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 693632409685622798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3440961) (lf 111055640870932) (lf 40133852274697)) (node (lf 385031) (lf 1117002669690388552) (lf 385031) (lf 385031)) (node (lf 14564270217) (lf 8855419026968287068190) (lf 14564270217) (lf 14564270217)) (node (lf 106390194915959185433296928) (lf 129753177489458) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9961593105864873598982) (lf 3408249) (lf 1108015260772433942) (lf 9961593105864873598982)) (node (lf 11879702697) (lf 7895918111459421437968) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 9372080996614564446262) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114456239) (lf 738665108095533064) (lf 17114456239) (lf 17114456239))) (node (node (lf 118208171532435) (lf 981874339165716504) (lf 108864805044274) (lf 118208171532435)) (node (lf 12416524441) (lf 7600833261072361553944) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 1098966828892192776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712114361) (lf 5682272791614206427148) (lf 16712114361) (lf 16712114361))) (node (node (lf 990879889489084556) (lf 819749701120606252) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 466977) (lf 9150422815860589019164) (lf 466977) (lf 466977)) (node (lf 6107521051) (lf 141303619682324) (lf 6107521051) (lf 6107521051)) (node (lf 3293455) (lf 891797398144368654) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 945866977925742612) (lf 110512261243017)) (node (lf 163831125229612) (lf 1080980469741125716) (lf 163831125229612) (lf 163831125229612)) (node (lf 8634058124478226456770) (lf 7527109346167288709164) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990891) (lf 135253084872772) (lf 1990891) (lf 1990891))) (node (node (lf 1187857) (lf 3473789) (lf 135250265391130) (lf 1187857)) (node (lf 33538661834789) (lf 6863008529720864587792) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436416017) (lf 9372080998813587701818) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 1107967980832210952) (lf 16577896691) (lf 16577896691))) (node (node (lf 972865490711134344) (lf 900809546141335580) (lf 1098993765584617522) (lf 972865490711134344)) (node (lf 12617998490) (lf 9371765728147973521432) (lf 12617998490) (lf 12617998490)) (node (lf 122609976631495) (lf 882794047046451212) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104664527069) (lf 738667308058443788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664369572614550765582) (lf 918829992434565166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1450145) (lf 9372080982320913285148) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 909815645481811990) (lf 6241869901) (lf 6241869901)) (node (lf 3473689) (lf 945833992576712718) (lf 3473689) (lf 3473689)))) (node (node (node (lf 42334217707533) (lf 3342675) (lf 8707556839604143472662) (lf 42334217707533)) (node (lf 97318390243469) (lf 1135043456478969976) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 7896044228741662457902) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 135253487525962) (lf 15906726091) (lf 15906726091))) (node (node (lf 7674566190327676371080) (lf 783715955024183312) (lf 8707809043382299934746) (lf 7674566190327676371080)) (node (lf 134153036538020) (lf 9371927853336512643088) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823505580115) (lf 9372081013107238862932) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 945830694041829384) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194837147) (lf 819744752982736926) (lf 9003074065242245660740) (lf 120407194837147)) (node (lf 16980091067) (lf 6862900449926877265948) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 738668406630522894) (lf 5973401673) (lf 5973401673)) (node (lf 1056893) (lf 9002893890470824935436) (lf 1056893) (lf 1056893))) (node (node (lf 270367) (lf 981883685752750132) (lf 270367) (lf 270367)) (node (lf 112713432342661) (lf 6862972508620426952734) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353229) (lf 882794047985975322) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 1108000966584188942) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 13221601413) (lf 3506477) (lf 1098962979258581012) (lf 13221601413)) (node (lf 810742502202319010) (lf 954865386523361338) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 119310502125765) (lf 8043618172535514284062) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587351) (lf 945846087204503585) (lf 17114587351) (lf 17114587351))) (node (node (lf 7527046280383705464964) (lf 3375473) (lf 9002893895968383074326) (lf 7527046280383705464964)) (node (lf 1450033) (lf 7822122127965194256400) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 8043618185729653817398) (lf 1695823) (lf 1695823)) (node (lf 1135039063399415980) (lf 5534662808028219293704) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 47832447049751) (lf 878297595049787416) (lf 1098987171736354852) (lf 47832447049751)) (node (lf 3825639449) (lf 7600770210677578252312) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158293) (lf 725162012505718792) (lf 64327135158293) (lf 64327135158293)) (node (lf 1144050661371592886) (lf 891790800940285964) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 51129237069845) (lf 837761900606865448) (lf 1108019664590372972) (lf 51129237069845)) (node (lf 12819325087) (lf 7822230220953321111580) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 107756703195156) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 945833992576466958) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143287027277830) (lf 3547567) (lf 16509190164) (lf 9740205143287027277830)) (node (lf 3288670245) (lf 981896879892283468) (lf 3288670245) (lf 3288670245)) (node (lf 1486237360290627659) (lf 9298239963929923944478) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105567) (lf 17248993330) (lf 2105567) (lf 2105567))) (node (node (lf 96217938927759) (lf 3506553) (lf 891802896507895834) (lf 96217938927759)) (node (lf 11879686289) (lf 6346436645261274316816) (lf 11879686289) (lf 11879686289)) (node (lf 13893165199) (lf 9298077849736501100602) (lf 13893165199) (lf 13893165199)) (node (lf 139654084542638) (lf 945830694041583624) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 963870386017198226) (lf 1134996726496591896) (lf 1098986069003108402) (lf 963870386017198226)) (node (lf 4228341811) (lf 9150359763266782461976) (lf 4228341811) (lf 4228341811)) (node (lf 1098999269653364932) (lf 141296639574028) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523849819) (lf 7453160222693544607756) (lf 8523849819) (lf 8523849819))) (node (node (lf 1302559) (lf 927836092177694764) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 8043699236229295472668) (lf 1564861) (lf 1564861)) (node (lf 122610245066955) (lf 1157509776696098838) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457297) (lf 9002704740385986658318) (lf 3457297) (lf 3457297)))) (node (node (node (lf 900812294652502148) (lf 3342667) (lf 1062964968028782612) (lf 900812294652502148)) (node (lf 19998916654) (lf 1080981569252753494) (lf 19998916654) (lf 19998916654)) (node (lf 8634058124478159274122) (lf 8855355984270085161004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1597603) (lf 141300801781834) (lf 1597603) (lf 1597603))) (node (node (lf 44531361882121) (lf 3383707) (lf 8707745992987516633114) (lf 44531361882121)) (node (lf 64324987412517) (lf 7896044212248988041232) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 9298140910026889052236) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 7453178234893030866952) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 981874339434151964) (lf 135256305729586) (lf 1269787)) (node (lf 4094124077) (lf 8043618169236979400728) (lf 4094124077) (lf 4094124077)) (node (lf 118211661586583) (lf 909815644810723340) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609204256956) (lf 7748371178268217606156) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 105014032031887) (lf 981880387217866798) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 9297915704756752678942) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 1062938032812687382) (lf 8389369941) (lf 8389369941)) (node (lf 3244315) (lf 7748515294555805351950) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1207006484530167821) (lf 3424599) (lf 891802896239460374) (lf 1207006484530167821)) (node (lf 130304812884133) (lf 5829855753602429288464) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 9297996778346138517550) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 1157554860700041298) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403111059) (lf 900809545336029200) (lf 1108015261040869402) (lf 10403111059)) (node (lf 4228309043) (lf 5829873772398985314328) (lf 4228309043) (lf 4228309043)) (node (lf 120410819158163) (lf 9298239996915272777818) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863540) (lf 891820487486242824) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 120407060603019) (lf 900827138461597726) (lf 1062960576022282314) (lf 120407060603019)) (node (lf 12684992669) (lf 7895918118056491204636) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 882794047180668942) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 1098987170125742092) (lf 2105597) (lf 2105597))) (node (node (lf 1319071) (lf 1144013272338382900) (lf 1319071) (lf 1319071)) (node (lf 7822338331541218279556) (lf 8043564129339985739806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 909811792090505242) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 738672804676943892) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p41897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc65b867d194635a403a9299174d32be0368014994b328c3be8781196a1e0c659877f196e285450b86510c9a191c965867f0cfa315465592c925864afc24b849d00ce01c4048809915b22e9c0fe82b30bce0dbc65287bb0f321f9c0d581ad257a14e42bc8587195e2d5c27e91f725814b263be8781196a19341ed83d5064e4b24966c15d16ad4b0e3be8781196a32b42bf877f196e1b843c18cb3259619f4655867f18aa328c3b983d9079e1cac45c879b0f7a4b0c9568d3915b20acc3828ca5051e085433652c38efa1e0465a8cad0afe1dfc65b86e10ee61cac45c879b0f7a1e0c65992cb0cfa32ac33f8c551946194432392c3194a10cc24e4ca580e2024456c81fd19494b2e6518d3508563992964c325064e311c02b8b56a58f1cac962c6df0a814b0e15882b3188e015456c52c18c9a0f6c1ea815ca57f328c3be878319661dfc65b83f5195619f42198d34a57b057c651877d0f0232d43c18cb30efe32dc3b986510c9a191c1ed83cf0a8206e436f8ba70e564acc0ce88b90cfe19f43cd8c5519561ef424e809115b24ad61598ca589b203aa651c6750efa1e0465a87830efe1934323869d19464ad42bf8583195a32941fa8538a5770acc26c86cca56f0da43aa52b599461e0c3bf86750d3a1a7c3be864707b60f3c95a92b725732e9c04c81bca56f19ec3be8781196a1e0c659877f196e1dcc32683db07aa179c1b78755256623441da8325064e1e646238b5711420574366805709aa329295ac77d0f0232d43bf8cb70c9a191c36f86e10a7632b2959c36f0bce4ac63958755116e4abe46988d0a55b19441ed83d9012203f2955c6e10afe177c3958525246a22da651cca3254d4aa695283f2a54f1e043c1866ca54b212c4038212a53f2014424c8851091328e3c1877f0cea1a7c3be8781196a32dc50a8a1707aa0f3c1e392a32446322c371929f19454a8e36c8660a5431e843ed4ca386a2328a94fc3491c794a7690388b6a53735a41358e22a533191c1ed83cf03794a5e1e783c706a54a561a491d6a52701a40cc52918f061dfc33a869ca51f0d440cc528d89f221ce0008873113a1e3a927c7830f021df492786b8a517097c8d28870a5130d2466347a591861e92943c55f10e94a16081806900294a0e1728212a50316c427b527f86920b3293ec77d0c4619520c3c39f030e07c293dc2bd042a094a5c8d27b06c60d7c5c8527b971a0db45dc52798ef215e43008636a4ef15e43bc831b071e49d61de8729247620da92dc4e324b549ce91c81aca48b18fc3be9244a4e30f1c31f81f082f305f40bc8014a4df019404f526d86f649ae10081b8a46f18dc91b8526a4d318dc90588dd110d499e1bd820102f606e2932c20106ea0e6c1ee526387460c1a930c3d124bf0f0414e525d856a0a2a92dc3f5087149660328014832b164429d4193832a002c0c9524787be137430b9255248e19542248591080935666ab8d5907b9495e1fa85f1093149562f485eb0809494e22484c2a4a320d41de524f8cae1c62923c4dd248e1952926c3df0805492e1038252a4931b5c38d5247883e130a922c4c30cf21aea921c065013549063ba877916d948fe1a482cea47b1e84449522d872648b291dc79b117148e631b87e711a622220d2d221034948de444923591a621e2447c79f111e18da919c36d245d48c631d84c2a45f178c341827508ea207c433c89110cd48b618a922b877a482c41988dd91be23723e6c8c50f991f7e45987de964f2ca43718b26a4530af41bc82151a9f35446a783dca44f0af41bc82150509489610192150c9a0f72417c1ad05d21fa445d882ea44708541bc82f082ab080c0aa41eb83fe07aa910c7ed077a487e3cf883aa43705bc90d825ca43b0e6c1a7521b8fc2486644e8812a42f110c8ddd1bb04b9056e101859902b54856101815aa42713dc222921190b221c2904c36f24111da63ba860b0ed110261f08408a41f1184222520d8eea183c3b4520b8eea1da2904c7770bce0ef40d68835240f234c3f352058ef61b2c901c3bd114a229c41c520190e2231e45988c6a3ff0f7c2108408881f003c207487d91be21f28fec89f10d3237c434487587c2103a3c9c4f710ea1bb43c988b08d0f1a1c8fdc80f112b230c44a47cf913a1f3a8fcc6470c7e0f6c1e381850b9604040f751f78ca2191c00a801b002e12728e8c6db23a147d68f9825ea3a70a5c12f481780c6474a3cbc797102d47ce40a879180021e4c3c851f1888e47be8dd825ea3db157c0a151eba382111a3c5c78b000147a600d801490b322cc42c48119082230c410478d9022083c3c68800900f1e5c40351e787c6007c2408404a3cb1ff440751e3a36a21ba8d5c0012356084a3eec19d02da044c3ee87c591861f128f0c19d02d9477e16691d509ed47764428874a3b7227443951d9884219aa8ebc4f9059e475643a88851051474e00f8014a3a31e043be83d5078e1c6438d8561060d473e0ce8112a39b0c046f451cb90421ff646187fca3930bbc37f51c785be0b323d4c8c30f51471644e8826a38711148e0c00110b246fe459878aa37b46dc1f751bb902a2176442885ca373119422251b790ae46d64618840a3671e043be855d0e3146c603180ed01a146be10891ad800246ae3fe88c30f0946a60ce807ea34f018c00a51a5916620428d1c55f0a21468626a82b10d95) (ReplayFast.packedGroup 6 0x1df43c0812925ba04b409580ff18822f5438f92e51c1d0ba696f92db022a01c43c1877d14e629d41ed83cf078e0054031806500ce0ba49388bd518824b9c225813319f21834971877f0efa1e0c684836f0bce07e41e783c703561f943d187f103a60e2c97052e78efe1df43c18d0906de179c0fc86470c7e0e4497381ab0fca1e8c3f881d30c0e4ba62e68d00a5cf1df43c192e5879e0f1c971c16125c30d3c66a52df8c9a0f6c1ea801702b94b7632383db079e4b6c07f81b885d3191c1ed83cf05d14b6e1ed83d50c9a056291cc1f902c6181c91c81aaa5b30c9c393814f25af22fc96ac8910fb14b4e33a869ea5a301ac00a52cf8cea1ae295bc36f035938f637192b6905b38f41ea83c71bca0c1c41652cda582221a965c6370f7f1f5445d888a8f3b1e743df52c9913e4b0646f87f0a57b062400a51d58cea1aea711c14f257e06b269ac7810efe1df436b87190e361bfc2a182fb05a2344e27a91d50595339e032927099c71e043be83d5078e0c1c18486d70ace1c62656c7810efe197437f4bc38f061dfc3be8bc3195a3422111c2070445330672c84651cf132b63408c7299571e0c3bf83d9079e0a143524bc38f061df45e14c95864e4aca632c7830f0219ca616d1cd1c7d2f0e33e868318dd07360e692910efa1e0c671877f19d22f0c33f8cad18c92f0e9488e39039a388c3be8bc3192a0b746d74bc387aa0f3c1774b6588661002524c3f3105f4a7c108482d8602112a40dc7a10f8520661ec81cd0efa4a443bf8ce90f06338c1e7828f18ca19fc94d41cda54e1e043c181cd0cd50b9e3c0877f0c9a191c37f87050db214e20e6ccab00e208243be877f19d21e0c67182e7005e015457781fd0566136407587bb0f32206c0e68c95042a319433f836d04e907363be82e700ae2d9402a8aef0f02339c3bf8ce90dc60732173c77d0f02339c3bf8ce907aa0f3c17386df0dc60bcc64a42e79956007403882090f021df4673877f19d2194432683db07b20f541738aef01f6018c40c8bc30146179c1b78215192a0c844168107257920b60fc882e903319441ec83db01f6029c655807104124a443be877f19d21e0c67187730c9a191c1ea83cf011a3194156867f06da344c69a8275103220743d1879d0fe2235c0ae8daf03721d545b2814702be18a46f081d103b230b2173ccab003a191c1ed83cf01ae0b9c10a80a5013e0ba603281b885cf1df432683db07aa325495e81cd8f021df467383210efe33a41b4878319c60acc0fe8cab003a08243b9864707b60f3c2c381cd020e2f0c0dc806505d21e6441682e714921e6e1de88370f3622e43934a498efa2924616817506823302524c77d1492291c1c592c085d31e043be8ce706421dfc67483690f06338c15981fd1492291c3b98835077a05e400a8cc102e20e2c61641cd8f021df4673858706421dfc67483690f06338c26c82b303fa32ac03882090ee618fc1ed83c705d220b43cc87bb0fa620d4073814b077a029c08a81cd03e630b2962c65107b60f6402a80fc99571df43c087830c8e0f6c1e781bd178632ac33652bd82ba2d92655c77d257a3254948877f19d21e0c671865107b60f6410a8219049a319407e8cab15dd4af694887810efa339c3bf8ce905a21b8c9628e89257a1bfa962c3cf25220f643be878319c61dfc674867f05163192961c3ef253e083a960c17919814afe3f388d30fa54ae63ce88a4a3ef020c00a4cb58b0e4aca659c3d9079e32cc10d8017051d32ce1ec83cf002a32b410a805d01060a2a656c3d9079e0a1a655c19b04c219fc03980a51ad1328e3c187810cda015c3354c8b8f021df438d4c5582060052428c8bd114e21425d0c10b02122e82623c01700292b6620d83e70a8120363d0880c8897112c50bc7830f0219aa225cca30efa1e0465a878319661dfc65b8a17089632ac33e8ad9195a1b847448b571c9e1bf436c8e7f0a3a36ba5abc7810efe0f541e78705080a00841774ad996ae0f9c3be87831966112c65584d10efe32dc33e85e30f0232d43b983d5079e2b64038847510c221943cc879d1142235c36683b3055a0ac43aa8c55188e1b7c3718c8b194b085417c4ad98efa112c6558ca5005e19441ed83d901fa47dc56c4b57994a00bc326865108721df43c18cb30efe32dc2258cab0cfa328c32383db07aa36bc0ae853916ae051c6f081010abe04fa5d3c0ff0029112e5d38ca325723a242258ca30f021dfc37e92bd8dae3a32225cca3174e4ae47448ca5005e1df450a8a170ca2193432383db07aa0fd492d84971b5e057429c8b570db2051c3308de108964a1a95cc77d0f0232d43bf8cb70c9a191c36f86e1195a4ab61fa85409827019c00a4ba7994a00bc651877d0f0632cc3bf8cb70ca21934323867f259231549568ad9257212740388099174e4af465692bf258a304a95fcca5005e1df43c08cb50c9a0f6c1ea85872599304e3bf877d196e0dbc2f387831966136415981fd0f0232d43b983db18254af63bf877d196e0dbc2f387831966136415981fd0f0232d43b983db0dc215fc609c72b116e22e43cc879b0fce1ef444581ab01ce18dc0af81c9014e49c460952b98efa1e0c659877f196e19fc62a92c9194a00bc3c08cb50ee6193432383db07aa0f3c1f383f5195a1b842bf85df0e5622dc3cc88790a4e05745ab8109257147de3be87831966)) (q (ReplayFast.packedGroup 6 0xdbc2f387811a0e1dcc1ea83cf01b61e6446880dd0a4e19ec71e875519361b7c17c452781ba0ba43c1877d07b20f541e783c7051e31bc293862b04da353a315c5270efa1e0c17483cf07b20374147827118dd149e3be878301ba036c3cc88d10efe34241b785e70f02341c3b98e3d0eaa326c36f8dd881bb037494887830efa1dfc68487811a0e0dbc06d879911a2179c3b980dd0cf61d543708cf30dbe18ac32686472559037631580dd0032036c3cc88790efe1df43c18d090bce0ba453987811a0e194432383d9079e351424e83e707ea33cc370857f0a4e04245b58057051608826a2c1cd24f2073417483d9079e35146b4527985d21e0c3be83d9079e01e41458c6ea45f1f643cf88bf0e5535161458bc2989719ec328864707b20f3c036828b09362f0c0e64ba780d22e9a315c0dd049a319206ec0db0f321f9c3bf877d0f0634242f381f905d21e04683865107b60f6407e8af91a8a1b7c3718c9b0c564adc0398c6f042a31943be878301b61e643d180dd19e518ae3c1877d0f4633cc32883d907b60ba407e8af910c21dfc68485e70c9a191c1ea862b02ba15045b583e707ea073403a84d3189611d26a2c7830efa036c3cc87a319e623443f3877f1a120dbc2f387730eaa19ec6a280dd0c55312e5e18d19042a00d4625462b8efa1e0c1ed83d50c9a05745b58107193619441ec82e901fa2be466c8c650c5608540398c6e9a8b1df43c1865107b20f6c17480fd15f21dfc68485e703f2191c95b8075103212741fa8cd9106b1df43c1865107b20f6c17480fd15f219341ea815d1a3a00dc5b547a38efa1e0c32883d907b60ba407e8af911a221e43f3877f1a120dbc2f381f90f02341c3b986470dc215fc3aa867b02524adc293807507ce127440c41298f061df432683db07aa0424094462b8efa1e0c32883d907b60ba407e8af90c9a0f5468c8037025305745b540dd8efa1e0c32883d907b60ba407e8af901b61e6443087e70efe34241b785e703f2191c31f80dd07ce0fd40e6807509a606ac238815f087617343d140dd8efa1e0c32883d907b60ba407e8af901b61e64468877f1a12179c3c08d070ee6193432384390cda0374039807518de206410a849d193619ec71e40dd8c9a191c1ed83d51a8a057429c85410202157c671813e81b71dfc3be87831a120dbc0fc82e90f02341c3b986510c9a191c1ed83d90fa622dc06d8c9b01ba2dac2c38327029a052c017810901fa33cc57c8035006e312c66c8129041208546378073258e0aac1f383f5039a134c91741298ee60f541e7883481bb19341ed83d502b20ba43be87810f0619441ed83d901ba2be407e805100a619ca06ec77d0f021e0c68380dd19f2036c64d862b24f20c940948c4aa4f31df43c180db1936037467c88b724f120d641a82f8a4f30f543be87810f06341c2bc8773079e0bcc41ac6df0e4d04a61ed83d50c9a0574017877d0f021e0c683857911121eec3bf8d090bce07e45398a750ee6015c0258cd909ae18dc93c80e90c1a34040538c4102524af493840dd8efa1e0c41a877f1a120dbc0fc87811a0e1dcc09881331882112c18d8391077a1df43c180db19361e0432683db07aa057406e862b15f20144339462b85d21e0c3be82af0556312c9138c6e81bb1e0c3be805300ae2be41578c4a81b720d43f987d30efe1df43c18d0906de07e417487811a0e1dcc32883db07b20c8471f8b6b25ba18ac2bc858319f2336496d8131026631042258391077a075c05380f915f203743c1877d0c9a0f541d882af01b6312c0eb8057188204c490a40dd8efa1e0c3c08d0725ba160c66c857919f218ac3e98e3f16d60c8441a87f30efe34241b781f905d21dcc6a28131026631042258391077a075c15780dd1896015c68c52dd8efa1e0c3c08d0706421dfc68486e3116e49263b9872a9c7f0c840fc8587020e052a711c1fb0bce041c95b4e0f83f6388a6e9c55d061537363c0877d2491339e3c0877f0a62322e36c86fc974303fc92c47d591761f5241bc837077920b61ed806319cd0c3e32383db079e05c40dc42e98f061df45398a750f02374c1878dcd002a03fc1748c41026a04dc38f8e0f1c7e4a5c1a58cd485d31df43c1830f1ba629d45398dcd002a0ba45b5882d0dbe1e0468383270b0e1dcc5d08c858f3222dc3954ba18efe1df43c18d09079e0c3c6e98a7514e6373400a80ff0c8e0f6c0dc8bd506de179c1748b6b020207ec038863f0fce06ac0b185cb1a0120b63bf877d0f0634243c08d070c9a191c1ed83d5079e040407f82f30a7606e464d8cf317421b8c6db430f9ba61df43c182e916d629cc53a83d5079e32146e68015105a0bcc3c187810efe1df4326863f07aa0f1c18783070dfa112c08d8cf909fa322c2b5482d8f061e043bf877d19364b743bf877d0f0634243c08d070dc620b296ec6ff061f1e0c3be864d0c7e0f541e386d70db20c3c2b592dc9bb30f541e782f89ba71e0c3c083d907aa007400b82530cd937363bf877d0f063424323863f079e0f1c032806706aa173466a87431a0132166428dd29ae31b7c1794c85990a35c43be878314ea12fc20586b90cea19e42108dd91bc219443238dcd092e11940e64c858f061df41ec83c7014e0a5c14e8c84a48b1e0c3be8651248a1afa96fc7d511761ef296eccf90236112a3d1c5b71a010ba696d82e90f06) (q (ReplayFast.packedGroup 6 0x86c40c80fd0fcd20663288647089e114c673849c81bb0f3c1ec828501b61dfc3be8cd718b619fc06e929b089e114a063c647079e0f6c0dd877d0ca20f641e380c708aa334c43c80f924e22b9461381631aea02ac14e881890f31df422a8cd30c8e0f3c1ed81bb018e01bc326863f07aa0f1c43c8a751c0616c470387fb02b207bc6df8b61184e045c08c844b1ba6332a53ac3e10f021dfc32886470966116422f86570cee102c37e83f5093921e63be8cd30c7e0f6c1e38163184e07bc3fd85b51aca06746d647fb87c2040436c91a288ab0d3453a40c78efe1df4573406f8dbe191c1ed83d9079e11540dd806f00d621e41458acd079e0f1c1a7806b1546029c3bf877d018e032440c87fb15cf2f5c5e9874317752a8e323863f0b991fee1e783c7069e19ec55181f90efe1df43b98cd719a6309c2f3836f0eaa181c1ca816311b607543d0c7a10ff52a8e3be8af914eb0d246f9487980de01ac0538647079e0f6c22a81bb00061b7c1f087830f021dfc3be86510c7e0f1c53a86570dfa2dac33d86a50932495c2e6835519ce102c20680bd019220645518b9310f235846a58d6504aa16cc66948798f021dfc3be87730c9a0f6c1ea887902ba01cc57d8afd15ce2a4c2c18c9497271dfc3be8c7318da1d0c62d487983f2036c15387810efe1df43b9864d07b60f54017805b02b204cc2258b9309b201cc0748c7318e21f041b7921f10f12e4e3c0877f0efa1dcc57d8afd15ce0c6c2c192b296d701ac1f086510c8e0f6c1ec849b039a1f9c5e180fd017a39cc6b4840b08ce108c7274a7580d6191c1e783db03761944229849b0fce02f441a44538f061dfc34f406f8c8e0f3c1ed8455037619441ec80f914ea01bc3f3844d08a620d23f3c7830efe07343528bc30fcd2a8e06d877f0efa1dcc5eb8aa317262e4426c82b30cfe2dac468879911421b325b5c77f0efa2f5c3b986470c7e1d542ec85cd17a52be60b2816118792b361f087830f0219b420584210ca2191c24c8acd042a0b9a566c3d9079e32ac1474a7588aa1e0c3bf83d9079e01bc14586770d3a113441a4841869a097241ac7830efa1ae240cc77f0efa321c641874319011156328864707b60f641e78c4b00d203e40de8455039a4a443f3c77d07b20f3c6b4828b0e2b1c54551807915991c5603a807717251156036865100061e0c3c0845524ae19aa22ac6470ca21264174c3e10842100a06dc7830efa191c1ed83cf05d2036c0de8bd48253108c02d40db85d21df43c1865107b60f641ea83cf078e036c08a845501fa489457c8b6b0252073403a8d19028e34fa315c6a5178635a2094c77d0f021e0c68383d9078e0f3c1ea80db022a11549128b6b0ca20f6c17480fd15f204a43bf8d090c561c5437086e319e6326c92b8cd918ca00dc68c8073194a31ba38ac65105d204a4323849b0cf61df43c087831a0e0f641e383cf07aa036c08a8455244a2dac19385870efe34243b992b28c57194417481290c8e126c33d877d0f021e0c68383d9078e0f3c1ea80db022a11549128b6b064e161c3bf8d0906de179c3b986df25611156094877f0efa1e0c684836f0bce0ba43c08d070ee61944323883516d6161c19387150dbe115440c87e7093511560fc877f0efa1e0c68485e706de115431581ab05d20f641e7807918de0a2c3be87830efe34242f3836f106a2dac3c08d070b0e0c9c38a86df0ee61f9e33d92b08e2b1dfc3be87831a12179c1b7802f08aa20d45b587811a0e161c1938527020e326c1ea83cf05e518ae3be8783005e20d45b5877f1a12179c1b784550f02341c2c383270a4e041c64d83d5079e35c43f38799116e1df43c1883516d61e046838587064e4922293c1f90e29115609480db022a1e0c3be86470c7e0f6c1e3815f03de31040b192e88253036c08a877f0efa1e0c684836f0bce1e04683864d07b60f54315815f025200bc22a8cf30a4e1e8e2bf81f9064e042438ac14f257e06a222ac1290c561e0c3be8cd51a02171403680db0c9a191c22a85390f061df45398a7523d111562e281150f061df45398a750c9a191c31f83db07aa0f1c00291f902b214e46208b6b022e04642258cf9061615a438a86610846113c20041298c561e0c3be8cd51a0201b406d811505d229cc53a865107b60f641ea83cf078e03f49128af916d604a48fc8c41022e04642258cf906161c54330867708aa113c1458ceb019e07345e18787815a3632094c7830efa1e1c0948cf28f0f1df43c087831a0e0f641e383cf07aa036c08a922516d60c9c2c3877f1a121dcc3708c850f4504a63be87830c5601b45398a75002a144c3be878307b20f1c1e783d501b604549128b6b0ca20f6c17480fd15f218ac66a8d010b8a353c66c80371a3234cc03a84f7103221bc09487871a5221041f94d4f8c9a191c1fc853899ab1dfc3be87831a1235143a18cd49a8b0f3c1e3835090f30c6c1c783bc8c571e0c3be862b1a021dfc3be87831a120f3c1e3874325c118ae06d81150efa1e0c32683db07aa149c315877d0f060f1c31f80db022a0f6c0f78c410c8e046467c887919e613ec2e548798212365241ac0db022a4b6a315c77d0f060f1c31f80db022a0f6c0f792e51881149e0ac8b6a82531e0c3be801b07ee0fec66c8cf3025220d206ec3cf07b20a143c1877f039a1a945e1929a81b71dfc3be87831a12) (ReplayFast.packedGroup 6 0x1dfc3be87811a16285c3cc8a17105a10cc2d6877d0efe234445288a7117a1e0468587731172313402b824d16de161c3ec872a91a3036c3b986ca917308f495348b78efa1dfc674806f01b61e0c13086810d4a3a2472787ed1b5d18c608485e11c1d16b6017806f0efe1df43c08d0b01b60f6c328864d0c8e0f64318862f09b2134457e8ce901f201540298091011e01c46268b6f18e62f5c192836b1c1e04242d6482d81b61dfc3be82b10566313402a8afc8fdb01bc3bf877d0c9a191c1f385210b591f66037877f0efa1e04685864d0c8e0f541e782f90a821e7e64e86e519ed19ce261829d0d7d16b62a08cf68b5322a41fbc8910f810a3e15984d901cd01be36f877f0efa1e0468587830ee60f6c32383cf00de0fdc50b85a9037a2f5c2d68b6f064e161c39588b911761ef4451828f258a19b2147c1f9005e036c3bf877d0ee60f641e78afd00b20acc26c92bb049a0a3c07545ad994601ba2d4c06f0efe1df42d48ca316dd16a6038806f005e1b7c3bf877d0f02342c06d877303f60c9c2c3872b117222ec3de85a9256a2bf22d4c78100de285c3c180550cd90fde037802f0dbe1dfc3be87811a1629e453d80db0f061dcc1ed8647079e001400d801705ce06f45eb81f907ee336c33984d50b06012c0238b6f15fa0c9c159872b117222ec3de88a301d64aec039867b196631ca1fbc77f0efa0f3c32383db002e06f45eb81f9003200bc36f87811a16036c3b983d9009a01245b78afd064e161c15984d90e5622e445d87bd114603ac95d828f80e619ec1478c7280df1b7c3bf877d0f02342c3b983db0ca219341ea83cf02ba2dbc50b879f022a2d841fb82e7087201bc2d4801d05dd16a63be877f16de29e453d83db0c9a191c1e78ba103722f5c0848cf70a7204042af8015105a04f21fbc77f0efa1e0468583db07aa19340ae8b6f0b0e0c9c36f87730e5622fc44887d903f61e7c08a814d142e22e445d888b116e234c4308a7b0ca2191c1ec83cf07ce339c1fb87ed07ea33a42d481bd01fa2f5c57e8e3f006a01d464e8c4d244e18aa2d4c0db09a21dfc3be8a7914f61dcc1ed86470c7e0f3c0388ba103722f5c2f2863708e210ec2e48d050b5216b470347ed8efe1df453d8a1707ee1dcc36f83db07aa19340ae8b6f0f02342c3cf811516c2191c1e78cf7080a04245eb81b9037a022407f88d087ef0fdc1fc8b568f3f285c3bf877d0f02342c36f83db07aa19340ae8b6f064e1dcc2c3872b117222ec45187ed08424a9c3cf840719da036c26582e70efe1df43b983d5079e0bbc10a8c73055a1b2a3cfc77d0efe0f6c1ea864d02ba2dbc3c0879e8fdb285c3bf877d07b60f54326815d16de194421c8ce70fd921e63c0877d0e311fb6326863f0ad21e043be879f84361b5c38c421b8efe1df41ea83c704351e661928327189a015c5b7421b8616086a229c06518a9086e3f68cb6818f179c95b8af90ea901be10d80c700de0f843c1877f0efa194432383db07b20f3c0de879901fe114c0e686a50c561c5407c80fd03b21e7c43c80148f3f1df438a801b008a1e7c53ac55f0279114e46884528c571e0c3bf862b039923463c0877f07aa0f3c43c801507f60084177870490f30f541e7820705de32b23ccc79919c6112a40cc3e10036108c200479f978639fc6d7877d0c9a191c29c8e4f0a3a2f1c03c8c668f33086c17d8dcd0f32339c22981cd17861dfc3c1879f08a719443238499093a19dc229479f8d4a3a323ccc2fb1b9a0f6c1ea864d02b20f3c32381bd04361b7c06d877d0c7e15ac3cc87ed10f219fc3cf8819179521e63be881918d11e7e17d8dcd0c9a18fc2b586df04360f3c32383db037a0f540ac87990fda07ec063815f07c21e0c3c0877f0efa1dcc3cf8afb19f6042408d8cf51bc214e443c86a48fdb1dfc3be881919f91e7e3b98acc8f33036c3c0877f0efa1dcc5a18b0f16da2dbc5b4836d0bce0c6c33f85792561086e063806f0dbe0f843c0877f0efa1dcc32686470c7e0f6c1ec83d5079e0a2c142867b040e06f410d801501fe040c5c9815916d62c3c5b68b6f0bce0dbc3aa88d10f3222dc3cf844b1b9a0c6c2b58b690af21c9a3cfc77d07b60f541f0806f018e0f3c1ec82850c9a081c10d801501fe056432381bd17262dac58781f90efe2dbc2f3836f02be0a2c33d86df0ee61d5446c879f0fda06ac0818651078e0c2c53a86d7005e198407e8693152601d40e64b93818e01bc1f083cf07b20a14103821b002a040c07f87810efe0f541e38dc71bba2e4c6e382fb1b9a47325b5c145079e0f6414283e100de031c103821b002a03fc0818b6b0c8e0f6c0de828b0cf61b7c3c0877f0efa1dcc326863f028e29d42258dcd023615ac67e8cfb159a2f2a53ac3cf07b20a1410d87810efe193432383d5078e0c2c36b86ff0dfa489c289853914ea34cc69a8d2496d71e043bf83d5078e36746d68b6b1727112c1858b898dae34d428986fc96d70bec6e68dba96c307ec1938587245e052a57dc5e706de1d540d48af991b22b9e44887ec959b0c9c65a4aa38dae198253ac42300bd21e61fa840c8437086c01082e69033046c6f440c7a52e031a22ac45517a62eec0b38b8888ab2be4613816319a503761f08660818f191c1e783db037601bc1f087810efe1df4328863f07b2031c2e685cb08aa1b6451680dd0dfe1bf427f80150032)))) (q (q (ReplayFast.packedGroup 6 0x1f623e0c2030f8131062f79266901722ec4054bd7859e209c12e483d877a18dc91e883c906720cc1de4bd5877a20fc41e4bd3859e2f2e12f8827a432209a5e3c1d9019d2f0e25f88749727018c076809e96df03fc0ec9292961f01a45874b6d82020c2a3c7c78f00012dae00b8ba08f131e24000471f8f021df4326863f07aa0f1c18385690e3d1ede44287b6910321ac453888096d3171422f48c9913a2322574c6470c7e173408185c688972ba4037877f08962ba43a08cb081b71e0c3bf80db19fe1d046664b658b6e111a5abc74b240213e25a1c0ff03b2050a587c1d901a92ba63bf844b193e1cfc650406f8e8a1d0c0374acf8efe073465f873f19792b3662b8b8d00ea2b0a549cacf15d202cc5584a7b815a02bc5ff48df838200a43d9c0b7000246fc3d947db83f20424191814e8f33053c20c87990fb51b363bd82b10d9906f6327864306f606f2468c2bf01f122e627682c701f522de1c18762914b136c92947f1802e06da3dcc1d50fe2237c3dc87e501ce0ecc0d5487989c617ac32a46cb8ef61b2a42ac4eb01f11bee37d85f30ec120b610081bc8fdb0afc14547e7a5821f423ecc01b16c91f06099832d01251efe31c863d09351e7e2c5861d09ba19523c3c6750d811cae331866500b918ae1f484cf08e9140631b92cd03ad13f60fc836102ca06a21fcc57b0232052a1edc1f906d601cc0d6430f8eee177c373875484370b7c172903483730c9c2c386370f7e052a0cac06708b1024e2c7815880df0fe427e809300c6029c3bf877d14f229ec06d83db0c8e0f3c037802f01da005457e821b03fa0acc26c80e917ae1ee40dc8179061e05ec46f815f19ae311468287f10716181c0ea406f80de0f541e7877d0efe19340ca86470a8233dc3c08d0b0fda1df43bf83db07aa19340ae8b6f00de0654323854119ee13f453c8a7b079e34e46db8109028e2f5c6f28ba1037113f60ca8017003a18aa1fcc77f0efa4a645eb821b832a01bc3bf877d0c9a191c1ea83cf0a8233dc10d810d0f0d086e3bf877d00de19340ca86470a8233dc3c08d0b07aa0f3c3f68db6832b024c053877f0efa036c3c187810ee60f6c328864d0c8e0f641ea83cf0b5a086c0ca806300d201ac0dd8bd703f213f407e8afd05661364280867b257622a444887c101d20a3c03a8ce907f205745b780370212336c92d8cf68a03194432383d9079e0a2c24d87e689fb10cc33543f98126086c0ca80631a7e01bc6db877f0efa191c03483cf07b606ec5eb85ad0f02342c328864d07b20f5407e815d1a3a2bf45b78035006e01d40398c4d19b633a4639925b244e1e7a10dc06f0efe1df43c08d0b07b61944326864707b20f541e7801b003e00840de80fd05f205745eb8afd193a2dbc0838db71a3a1b9401b8cf707f2336a0cac77f0efa29e453d8015032a01bc3bf877d0f02342c1ed864d07aa0f3c50b8db7086605745b7821b105906563bf877d07b6193432383d5079e285c219815d16de086c67b810917ae06540de421b80de1934323853b0a0213f40808879043516b63c1878123b1024e2d68093142e10ac210862b80de1dfc3be83db0c9a191c1ea83cf05f205743ec8541193a2dbc6db810b19ed16b6049877f0efa1e043c183db0ca20f642d68afd01f610ac33545ad812616b421585ad0032035c126805c8b5b024c037877f0efa1e04685864d0c8e0f541e785ad00e200743158cdb0e5636dc2108541105b33dc3f6c6e50f0d1f0e36d91b28e571dfc3be80710c56336c1ed83d50c9a05745b7809300de191c0ca8bd7021233dc21085408c571df43bf83db07aa19340ae8b6f00de1e0468580db006e1f0c69c87ed1a3916b63be877f07b60f54326815d16de08240378647079e06f43958bd70212041c67b8c9d0a8216b40398c73042a4a9a2d6c3e70efe1df43c08d0b01b60f541e38d190f8600d466d8c4d07ea48a4315409380de1dfc3be83db0ca2193432383d907aa0f3c2d680fb15fa024c0ae81bd16de2f5c39581070f0f0bcc64e472b9a7e347406c8d6c812b1204033809c81271dfc3be809317ae01c432883d907b616b407d8afd0f02342c06d864d07aa05745b780950f0e0f9c3e18cdb105a00d4626872b1b4920b62d6877d0efe19441ec83db01f62bf40498bd70f0e193406d87811a1601c41ea815d16de0f9c3e18cdb012a1e0c68e872b0cd91f0e2c384d9056607f401b80eb08361f0c3ccc83f10a91e1e3be877f07b60f54326815d16de01bc32886470872150466d8cf7006e042468e409580de007c00e87d91cd1024e3bf877d14f229ec3cc8095188a1e1c0498014812b1dfc3be8a7914f60f6c31f83c703e607c45d08093803e025404988b718e51e663bf877d0f32336c32883d907b616b407d8afd000a01bc3bf877d14f229ec1ed864d0c8e18fc1ea83cf02ba06e45b78ba1020605ec01b853b0ad234146998cf709e633f23c3c77d0efe19441ec83db0b5a03ec57e80db0f0618fc03380870112130c63986a519d233b434087868f3316b432686510872007c0ca877d0efe0f6c53c8a7b0c8e18fc1ea83cf078e05740dc8b6f174207cc6c88c45022e0c1c65b419580de1dfc3be8a7914f60f6c326864707aa0f3c0ae81b916de019400a8103032a0bcc67b810b19391cae037877f0efa0f541e78bd70212041c67b8c9d07ea0be410a80a48b5b) (q (ReplayFast.packedGroup 6 0x4bd60e6873f08894bce15c80f916d603ea978c1fd1112221c3ce87d501d20ed40a752ef8bd21732976c02108014bae1d481f0a5d3015c19b815ca5cf104433752e587464b8e1968308a5c3035406792dd857203f2783c0271e0d4b6e013802d1d994b668d28de4a59b11941f984450a26167c28752c7a3e60972962c7ad0f154af605780e8a577320c12e445387ca114a942c3e525094ade3c787e102d5496e0f780d49c0f036492d4d659aca358c1ee4e059c0e38141ee52b5a3e6096a933c46b08ca3d92701d267108a2164221849f1c0621d2959c001236a48ba413c22304420b4413082cb104e096a958c59502b14ab691d8726a557009c3ca52a790b2111294cc6bd058e034269acd3519b5092e12582eb85d6088a93dc8151052321a93cc01d234d49ce2059271882237a267ec85f0f2e33f442d526787d610442068e038a86380a931c87110ee46944158c86a4b709c403e5257849a10ac337525589ea494e20885430819492623084049b6f36dc42f523d868e2f4a6d2c4331b4948e62cf844510ae46d41f9522f88ca0fca650c78b1bd22164650481190220b32914c2cf244b47143c740a590220fca050c0a50006028220ec4ab0839488e00b805ea43f0d1c1675219865e1cf28e8d1d10139482625591f9884a102a8f4c8010623469412e430d86220f0418651d186fe0a1a8e6c59f0a1e144c8e5cd3507e546fe0148794a36f14c420251b3902a468e424885d07de32866508442a34319bc33583390e7938fe71f850e9ce700a43c84e69803e100271fc005080938f68da83ee9c0713d4438886f10b246d42218ca107d537ce1388f569bd334d41f74de5804a1e2a6f0c0250f1d3776223921109ed37660c88201036219526e9d211088d1ede3db88149b8f10cc9264dbf8a2613da6ddc875081a127c20891bd088536de3cb825a8847006c211924c883b10742054daf8842102a6d6c243041d369600d924c9b3b1fe41de4d9590d622226c8c4210819363600f924d080216242f886549aeb163439e4d718426479412d4d6d87be19826b0c46519ce353e8db84429a97198c35d4d3f99ce34d68da80009a530c24196813c9a4b09b41094d1d852e096a68cc0230f29344e0a380251a170494684c7cf0f1d341e01187909a0b1e4441482ca9a031e5442f844299fb47146434cfba5721b2a67cc2e1059533de2fd8cf5870620b2679c33d04b933b616586eb19d7222c4104ce989221012673c46507dd336e232851d07e5336611e820e918b231466bc44719ab150c24f8874999716cc205840d093e150c2239211118932fe2058871093e21642234cb7804a1e4265ad1dd100932ce25f840a99630b7464d4cad8a3e0b846894cab8522096a650c411093e102a64ec02301b21e2c3d6807c99370b2c8e58212992b2114446868a990f0d1c642c2cd04ba0b44641c261044931ce28d84f48d0b1d34361868498e300842024c6f84e211ac34548d387c2081c4694c6d893e110a634c02104492da68f183f296c311ac2214afb8b660d1c22382cf1056217a469c01d174123162d984f89187217422348bb8d924ae444447b983f21ee23ccc5850f3122ce0fc9272834b07e40d241b983f606e2063c1f9018d22be3bc92d8915b176c91c48a78656498a318c5810c611e8e2f087a2913b07e457d48978eee4aaa448c1f924111c7e8e8871e910b01b45b447db8b021f6a429c77916c10fe60fd83f88c571774315483f8ef238f2394c7790e511c963bc8724835707e40d541a983f206a20d3c1f9034d06b60fc81ac81c707f407140e583fa0392393c7790e4d03ae0fe80ea81cf07f407346c78ef61b1a362c77b0d89053e0fd814e829707ec0a5414983f605220a6c1fb02991d563bb87548d931dec36447ef907e1fba418c89110a51fe644887f88f2b20c43ca482b906220aa3e5c8310f951f8e44287e28f9322143e447b1910a1ec2435c8a710d521964538864903b229c40e487f917621fa427c8bb109d218646988609127227445747e1913a1f823e3c89d0f8d223645988968f5b22cc3d647a7918a1e9a445c8c3115918de44986369113223431b4887911618da41dc8890c6d20e64438636877b20ec1de478590720ef2000c78500011e563ca8000902f0f7c40b41d183ee07420e9c1f703a507560fb81d4839f07dc0e740e983fa03a20ebc1f703ad1b3626a86cc8fe308043f848a58c2e229237dc77f0df522de3bf88b691a308144684855840a215204ac01f0129024e101809288070084201419587c60652187c369061d0a3e0fe828e89fb176c27e4c678ef64aea632c3df24a9061e0ff818698ab0cc493d4c4d8662488a07ec20501f903de10280f681f7081407d440187be100207cc20501f106de10081b6836b08040da41bb840206ea22dc3e308b507ce0ff81f283df07fc0f743ff87be0ffa202c3df080914361f2850c8a170f94285450987ca1422625c77b23410ff61ef83fc881b0f84206440b87c2102a287c3e50a1d14461f2851088af0f8c22b445f87c6117a0aec20302b9055e101815682b3080c0ac445987c6116222ec3e308b91d963bf87648e7b1e0439e4221840e088210ec2070439087e103821e844b081c11241ed83fe07b20f8c1ff03e11dc63be87708ec71dfc3b147618efe1d823afc77f0ebd1d763bf875c9173081445c47d987be) (ReplayFast.packedGroup 6 0x1f2c4254e8d89d603ea744c3ad0c4e07c2743c5ed0ec539fe15c80c301f139e61d387709cdb0084202845d25da164430b85e909ba0f72734c40b10ea363630a8d8c9ccb16c46ee4e598bf220b272ac5f51059393e2f883dc9c9b08841bc82229c73159c09f4e1ba4ce3da26fec147008535662d88d589bb3185c30e85109b9b18643b84d8d8b161dfa6acc447242213e26a8c375030249aa6a2c3a5027218840f94d3b8c4a189c3604d39857a0dcc1ac4d338a420fc2203c4070e31340e1f991e309ed33fe208806099e30d440c74cef840a07fc0664ce588c20272671c02106fa1a5437d840499c31a7c350837d19bf17dc3b04cc18c4207b2654c61d07b9329e1cf861b031607ba651c37f24d5326635c80c30d753206387921898ff162427d856a98d704042b086db0a19318617f8bd498bf041c2bd814a98ab179c903834d0355314e09781588e2f187c1d387170ee130b623f92f697a30e0434d8762977f166c19d815c97130b1c07e4ae98b16166409f4acf8b360562562c0171059285e2b3887490f34afc0a54843892639a241ac6cf105e0eac35c482f8d9e1af23e1c5eb0be2143a3cfc675092a1e0e36786a0809f013c6c64781809e37623bfc04f10f11df6027879e8ee7013c9234655809e49921eec04f0ca90d6602783dc86af0d241a6901285ef0d5c1df835885eb0bdc1e482f48e3f2f4461d467382c62ee2027c04f0f061df433c93130d75194663f8c810e7e31e2326d1dd1161191e65a84f68c7f20ac16645ad905e0fc2225c27104b50f666f087cf02410f565df8c2b02c232f21e7cb7317de05945f143c7815a02ac6db41cd81da016a06dc1ab051e1e743f5404f8f021e0c33683d90cd6013c21583d504a6073406d86510c8e285c02785ad092e1e0c3c0866b085619b441a877f0c9a18fc1e38e591caa1f0c3a785c70a6e39342d88cdf19fe340c67786810dca31ac62a8c98878f20d402785ad0f061e04335866d047a10443288647142e125c06d81cd08ca0f1c3288647142e013c2d684970f061e04335842b106a1dfc31f8d3b1a721f0c3a785c71a6616c466f43c788ca339c0138843108a1e9c42c804300824bd43c187810efe33841e38ce485cf0c9c2c382e6878f0c9c2c384d905660b9e39482198d964ae445e41cd81b6013c6718dcd0ca2191c50b85ad092e1e0c3c0866b08560f641ea866d249620d43bf864d0c7e0f3c1e381cd0db20b9c37e815d042a08641a8844b15d2173498c813f08a630b46ac8ca7195219fc629444b99c637343fd844a839b013c6718dcd0c8e20d431f85c7039a16c474341cd809e338c6e686510c8e285c2d684971a8a330456740db942e073473f86731c72036c7464673906a285c73f85b10c8e18fc2e3804f0b5a393c3bf877d0c9a3a2429b851b19e233bc3a08d45198d073650b804f0f863a3206dc7810efe2e22037c8c7234a09743418748809f01bc02788350c8e18fc38f92970b9a073414880da86c70d3412f40db942e1dfc7328dfd069a16dc668825f01b6205433e930a839b1e0c3be81cd093e1afa0e6ca171cca20d4037804f0e3e191c31f85cd252e1dfc6fe834d0b6e334406d867f0cfa485a037c7830efa194431f83d9078e19ca027c835009e285c3c187810cda08f47328e1b04da01ba027c04f1a8a0d8a027c77d0f06127c35c865b0f061e04323863f07b20f54336866b04a6013c94292970b9a07321b1c6470c7e171c0e6c3cf07b2285c14388350f061e043bf87730ca2191c1ea866d0cd639b41298ca30866125c5c98d591aa22b1459a8c5d039a315c6308c6318be07f426682b30b0e0c9c30185d9071a0d8c41e4e6d8f061e041ec83d50cda19ac02a82528e3f081c3c187810ca21934336866b049a10e41ef8021174e1c7c7364e5f852236da41ac7810efa0f541e392451cbe39e425f924f0ace20d432b932a978f01a45e3524587b20f1c14e87830efa1aec1ec83c7053a1e0c3be8657248a1afc3c187810efa39e49878718a667159c1845331847a19b25e8ccd102c22f42997c34917a54cb62af8510959f1dfc0e68cdf0e822b3a6b4c2711b6d35661ec83d5079e0f1c6b4846b1ab211946b4ca171c9e119c6b4532b860e1c6a5c9c01717254ca62d984f6a64f48ec44353258a360fc2991d1c5059546ee8dd8444a643223434447b780d6035205bc7b7016d4c7e60e8c0d02362c6298ec73f184d4a6e033848108b547be143809a9aa34a6c13682711aa14756416818e9a5b0a946964e45a3de110a696c1d501d21e743fb4a179a5a104450b4d2da3aa0a443c187810efe39142d6866b086619d434f82611a5a096c98bc02723e54a4617282109c8b1e0c3c0877f0ca21934336866b047a4c5c21c824d0cea4a4434f846104c239149618e1aa6370fbc8da880ea633191c31f84fb0b8d36de6db8442a62f47543c1877d07b20f1c14e8675097e1ae298ac6750cc14c4e3c1877d07b20f1c14e84b90d714c461a491f4a54b4a941f7530f880e19aa986c2070cc11e363c6825c80df083c402806f10014c2e42e8444a613012407e5307a55e20ea982cc670b520a3a461c8c310294c0e2d884f880df21748d2844700de0972980c4490b8d112e616844aa5ff127c21f52fd84d61ff410752fb8cee019c243845a91c721ac47152f986922f5a8eac7830efa475297bc67708b5))) (q (ReplayFast.packedGroup 6 0x2e1e3b886b3154519460ff82010326038470483410e9e382c3208205078a2e1c3a18741131e2ae44c68c3d0d4e1dc43288c2e970f07fc100819301c238241a0874f1c16190410283c5183e25ec55689790e7e1a9c6138c190ee219463588aa2868307fc100819301c219241e687630ca22e1c61d8c250e8a0d846228c0118220d046f74c399c0a16c47004c1183fe081461c8abc9803080c0ff8b2906320c9c6088bb118851a9e148820503fe127c9db465181c207fc1008193040a0f343248763187e1a9c61d8c25157a1d1462286ad0d5619449db8c008d4f07fc32483cd0ec603841008193187e382432083c50e9e382c9de8c1f12f625e439f86a7184d4ef632081ff078a1d0c3a0898f131a30f4353c7710d4e2a8a61fcc21186e1d0c61f4c318212364a328c1ff0d56194461853b781a64eda9ddc1071b254ee60319364a76b0a440664b87840207fc9da8651170d4ede0578d72a76b07fc1008b810e862dda9d7c20103fe080c57f857b0b0e2dfc5e48b849873136415981f5240922f6950881b11790a3e26c84d71842198c60a41cb87320e5422a86ad18f1071666186af18f1070e0e184d9056620f41de819f03460fdc96a828f0382052a0e1c2b3038506e61598587064e0dbc0dc81c3839607240e283bd07ee4b5461c41b986de179c26c82b30b0e0c9c41e8637038e070c40d828f033a06e2664c1ff183e08041cc839108aa2ec464f4ba5a5aa0fdc2c28ba4979319041e2870b0ee1221e5d88454906f0c8c1578035077a20dc1fb8886976319041e2870d0ee12e9601b84d7117b053c443c19d01d520de01a82af106e053a328c649079a1d8a070c64103fe08041e282030ca21dc445e870d0e160504070888706964bc45d8816117922e9408f8dc4976307fc1018141181e30d408d8dc4910f07fc10181410c920f343b18c1f19a2332464f811f1bbe1d3c3968de281c319241e6876303fe07d410185a70b6a16bc91593ad0ce61ddc0708163275e4c7c60e857b0ea7221c43f854681c31ddc0ff8203028208140fa820116ee2a6c5d18bb1022e0c641c8857b0a8e377c441887d0ea64a84419883901c20532915c1ff04024ed245ec6510c920f343b181ff040222f491593b582ce05943a18b86a457081410093b124564ebc0b18a9b09b213345da86ab175948ae91593aca76708140ff8aad056630829d8c1ff0402308c0b18bb68ce707fc1008672a75f08140ff8aad09b2133461086ab18314eb60ff820104062c1c0b18b18a45716bc2d381f5245530e6147819d029522f63288649079a1d8c1a688bc979f2f3c0b08c38a64f05842f38c3aa5e307fc100820316460584586522b8ef20c9c2c393270e5122f610281ff03ea08041018c1f15c233445d98b5f199e1ddc2f383270b0e1ca445e88bf25724b7c66686ab19861844266888e8ca319241e68763040a07fc0fa8201040611543ba93a9274e307c5708cd117662d7c30985e724560acc15782a5199a312432886650cce1abc6678cb91986161c01b84d7015a2224978879d033a0392915c201176619241e6876319a2179c1b781ff183e184c1cc877503ea48ac0ff8c1f0c26080c5af820515c21dd40fa8323064e31246678665199a136433486cb197222a42c2888ea757045c18c8d9d03ad4ea60ff82010e8a1d0438f53a783fe080439f86738ce630929d2ce011a9211ac70451ef87ae0f34100820523dd4e8e2f7926aa5eb102c43a84110a864bd29d0d3a1205e147488b4d4f88ca353c66d53a18a36147c812539f8856332a9cec26b041d4e6e0fc81fd03ee2a540298b7880f707e40fe807a99eb17cc67a539982ee4e5e2f781baa72b04e431081eea44703e491180faa727026472c45338a6614d41ee539188fe11729c7c26d04b94e3620684dd10e94e2e8f28212a7130de4177538787020ad414240b7816e097a9c2c45d09b6117a9c1c01b07fd4e062f5849a99c70a0499f84930d42338c351537f87ca1b64986537d851226f29bdc3f1108f211c8ed9374a6f3189c3b84ce9803e33a29bbc52924994dd628e84f6a6e719e422f440387be100a900c4f724021d229b8cc2d0c2e11729b7c4210cdd4db61028201079a194c32483d7092e02849b48286a6d7001404e5369840a080400e809ca6670f4c0ff83c5040604ec999813ca6cf14746815365840a07fc0675363840a07fc25980cea6c336242e28d72a6bf1d3c29082e50dd94d7612192c2a6b70f4c1e683d7078a35942e28d48a6b31124067535785ba0b3253ac1ff0406040453a53558e5a1bfa9a9c1a903a64b043f2535183564ab43f448378faa20da9a7c613073207521aac3cd078a0d529a6c4b9019d4d2e1e683c506a14d2639686709a2f0814101823d006a018468b53478212041c2d653458ac20c229a1c71b0d4e19aa9a0c7a70f1139fe2708e7e80671f244248791022200cc1f8533f803a0a04112533d8b6a13e299dc06903b22dbc07f9339831e4cde2f7882c851b10ac205428985120f2c14653358652088a995c05f00b2162c27583dca6330adc15d866ca5bf0acc26c86ca8ae30c9c2c3814d25be03a22b6c5710c7615b2989c3270e4d4c3e31381f284ff16d427b427d8b221624206427984fe09e41ac427784ee09f41ac52f589ea4a5e8f183f0a4cb0df437d524f80d612cc22d52478cf2491625c845aa423) (q (ReplayFast.packedGroup 6 0x2b466f78e0b07a608141e68ded05e20b7c56846fb878e07fc100819301c219041e98205079a0f5c1e28af50ee22be45e586fb1ae6034c25c8bbb1c021b6c61346fb9796344433d8afd0e0e37bc1a486fa97972e1c4e946fb83fe07d4100820317ee2d145ca8607015a176c63a86ab0df52be60ff820103262bdc57c8bbb83fe08040c980e115fb22ec98a4af987a607fc1e683d7078a080c36d87110e2638146f781410b620d246de8e01263e310c0558d7295ef08140ff800d019a0a5c6b94af581c22bc633a8aef8d9e1aea576c6db0aba1442575c2b309b2480c5724ac38d9e0382359c4b926e50f1e0ff8201032637bc1a483c7158607fc10081931bde382c1488bcb059a0b846c943c787ae0f1414e86b7078e08140ff800d019d0f1e0ff8201032619041e2877115d61adc1e386b30cc12bae3888bc31bf50f1e10281ff078d2b8e3fc88e524152b0e37781ff0402064c070867b04061b7c0528ae30cae37bc1a48c1f16be334c56183990c26333426c8ae50d76227c14892c103a6045c5e94ae585661b22561c2011766038433d8ac318b21a5c34c8cd1197a179c1b7807515c92b0e1008bb301c219ec0ff819315860dac039869519a2179c572c75515f206aa571c0a515c607fc1008193170d2b8e0708ad59446289498a48bb87a60f341eb83c507c60f9461c46fb98f631f42c38340878f003c06743418566136445d40a583fe08040c98def03fe08040c986ef0df603841e983cd07ae0f141a480a506820f1c70085b11c0a2f5c1808dbd0ff637ea1e3c34907c619dc986867707c601c41e683d7050a26e43304341869203840ff8201032635241a08281078e37b23dcc6770d1f019c243845c878f0d2412e8813238a4d5c6c943419a9208140ff820118b62e345f180a10c260e642ed8461090e380490b83c7099a1ee2052c1ff0402064c1a486ef01c219ec1e983cd040609841558ac308c21a3c6a48487092638046fb85a31b260d041b581ab0fd6207413a820905ba0bbc5a782cd021202921a0c1ff0402064c6c983d3079a2eec39f8bb9068237b417782dd17391a3e0ff820103262b0c37d80e100e6254c5dd89550e7e2ee434786609587098410282010142352403b871580e62eaa37dc6d703fe08040c98e0c8ddf07fc10081930e2a1bbc37d8def040a07fc100820306922ab45448a9b15ca2b4430385db0732041c1b39353022e2f5a37dc3cd03fe08040c982050e2a2b8c10186fb1bde0d245448a9b18622b72550c3e30cee198238ac1ff0402064c10283cd04062a845478ae115ee1d0457a87150df630c45794715840608145478201154207fc0c993bb15a91bbe0ff820103260f4c10283cd0dde37b46c98def05de0d2416e8ad08ddf0f3432481ff0402064c1028ae30ec209841a08d490dde2b0c03c87150e8a2a6a561cadb0e8a2bba377c1ff0402064c6c9820515c603841e983cd07ae0f143478ac31c0211fc6fb8acb0dde1b646f78e050692147456e4acb87c64c32561c1ff0402064c1e983cd07ae0f142d8937f1c090d0607083cd0c921d840ff820103260f4c10283d7078a028499f801d090e1bec378809b1c02002c2d8850f1c0903860ff8201032608141e6864901c238241a08acb1586098413680a115fa37b2561cc3d15d611841e683d715860a1c07081ff0402064c7048acb26d2019c70084651bee31c40078207068219041e982050c920f1421e85b10ec6381457185310ee2382c98e874f0cc21ac45784aeb868208146228adb15da2baa622c3cd07ae2b0c1438341040a192457ec763187a3114571cae30e861cfc5724ae395c61d1457e4c45a6ca30f407081ff0402064c32483cd0ec60d047048641078a1dc498e8c44a6cb194c32483e307be125a98ec2050dae4c72622c34101c207fc10081931c120814622931d9c161d3c5c38ae2988b081c1e983cd0ca619241eb83c50cc219e470084970b62381429886fd1792142261ec0e103fe08040c98341040a2b845c3c3491bdd2b0e1a08ac2959707fc100819301c20d041eb83cd051638246a48271158708145618ac9040a0f3432487630e862b2a1a0c0e103fe08040c98e09068211845c38e01188a019c61e8d491a4211b43ec8df6988b118433c845c987b019c0358d4901b235ca5c3c4611c1210ec23293a51bee007c20084211bf50d060ff8201032603847048341040a194c3248b8704c209b41388ded1a920074050809b00c6019c6b98e01092e02b4221885b23b60f4c1e683d7078a37ec2108d911c1a100c2a1855d0a2613d47024b8781c207fc1008193068208143298649187a3114700849b078e2e1c6b95275a76a096a631c2050406093402c4c4583fe08040c980e10682318c6224db780621e42631c06b18bb12e49b24c459ae602ac05492b4988701ac10281ff276930fe1268220987b03840ff820103260d041e683d7187a0a2c62e8c57079a19243b1874318c530f61028201079a0f5c050828726d2018c0338d73078e3802576c205079a19243a1876315d9309e2d88e0498331cb43354c118e5a19b2600c2971b6d2e1e0319365093e4ed46db498f864e161c93a46518ca21d0c3a08c3c8ca34c7460f434183fe08040c980e11c120d043a78e0b0c820f14328898f183e25ec4bc8bf70e7e2e1c613498f8c8207fc1e287430e82263c4c68bff187a) (ReplayFast.packedGroup 6 0x70e10081c30cca2eda0e1c1a1014a07fc10081670cca2e120dcc1c103924b2c0a641a1840206845d9834d0149068e3558454834302940d081b903860d0c0d141c3840a07fc05281a102c22ae407082010ef61ddc56b8c3b0d2a1a5c61580a100ea343a0dcc20503fe02940d0816115720a941598bff15ae1ab410281ff014a06840b08ab905662b5c070820105560f3c34b86510e3d068e0ff80a5034205849788201079a19240d1857b0b02161c61a8c330df62f2422a93a90dea1d820d1c1ff014a06840b092f10402068c18c8327063e303c37d8c0b176211549d483cd0c921bdc3b041a3840a07fc05281a102c22ae41b092f101c219ec0fa82010f0a49441de881d10ca4ae49038ba5034620dc0dc81c3107a4c9c2f283d50d2a2bac56b41c3814a06840b081ff040a2ae4070867b0c521b2456b81c30e3e194435586ad14f630ba0e1c20503fe02940d0816115720d8497880e10cf6080434b8695079e30ac039827507b64d1c23a41b983ea06841b0925103461e1495c879d040a07fc05281611572038433d820101ce01cc03a83cf07aa1a645728ad6834708140ff80a50342058455c836101c2080426984d907aa2b5c34a86990e3e0f3c0398c548343029407083d3040a07fc0fa8201078a080c5128a23183e2d7c57081a1076a0ee437d87790b0e06e456484550732184c0e18ccd0cea068c66186af18f22a8c15280ab27560c2437741a383ea02940ff8c1f040a2b841018b5f07721bec3bc8587076a068410080e10372288c5128ac908aa0e640e18ccd0c260fd433d84cd015a068c1558c590d2e1c7c2f3888f11b21d520d1c785107a1e740d180e68373080c5af83b90df61de41028ae103fe307c05281f5079a19240e28ccd03721bc20e2c1ff183e029410081cb07721bec3bc83b507ea06841028ae101c219ec0fa8201041a2f540e288db18b201cc6b580a10d2a1c7c2f38754841b080c5af83b90df6161c3bc83f50342081457081ff183e0294070867b03ea080415582a518b231e410686990d5a1c7c65e84550bce1d542698613260d0ee61da83f503420814570820316be0294070867b03ea33241dc8d1515d6333433286631892018401a8d368773029466483b507ea06841028ae104062d7c0ff8c1f14462894070867b03ea080456484550eea2b0c66682b303862f54316858111b6331c3aa86f519a10ed61fa81a1040a2b841018b5f03fe307c05280e10cf607d410083b906320c9c18f86ef0df632445d884550c260ed437b86f90e3e331c2f3858102121d5406388d900e601d44478c5907aa136434c8ccc876b080c5af83270df60c8c62483b5079a19243328ccd0ec21a4438f43f5879a192436f83f50de31d8466843f595ea1bec3708cc70dc632441018b5f064e2b441028ae10de2316403982ab0dbe068405280e10cf6193c1e983cd0c920be42a0820907ea09d465c8ba5103d2bd61028ae10de231641558691199a1ddc0d0820316be02940fa8cc90cca198c6248cb906462e941de4ad1840a2b843788c5905561a44666807304062d7c1008cbd01422b4437d86650cc6345c6244ad1840a2b8426986f118b201cc15586df0c9e0f4c1e686490dc61b846488cc705f2150410483e724651bc636f820515c20f4c1e6820d0e3e071415782b31892333433286fb0dc6329464841c5841a1c7c1028ae103fe307c0708691199a1a6465e84d300ea1bc43ce80e7015602b40e246f1840a2b84070820d0e3e1a446668699197a01d41018b5f07a60f343f58e2305e63242348c5e70eee06841028ae104062d7c0ff8c1f014a038433d81f5040206e426c86fb1992319c45488ab25720fdc5ea8ad1063231243778669176232e422a85850c262222106c1a1040a2b841018b5f01c21a5c34d8ccd197a01d42f2820d0fd606b4348810719211a461e983cd05e508361028ae109b20acc070867b25721b220d0c0a5040a2b841018b5f01c20ecc1b581a106ce0dbc62c8c9119a21a5c6668691006a083462486df18991a461028ae109b2038433d821581d60fdc45486c8841b3164070869119220814570820316be288c5128035006231243c88215100a083433086f11c4d20ee3aa84d3260d1a3e34a93a681bf07fc10080a501c22bd4292816312f625e456484550c0a1dd41028aad0bb64eb436f81f50dea1bdc60d8c050b02042418f80de8a4b029457a93ad01c21b7c10281ff03ea08044a9895515362ddc564860708aa1dd49d386f50dee2ebc5ce85d50b020c7c08580df8b6e16d46d385250cee1a3c43d92351a7a4a8441d80df029d2bd607080a503fe08040b28167128a251c5648aef8e8a115256bc1ff04022f340b08c3695a300d419180eb03422f52564c641078a1dc445dc67515451bee05286fb199d1c7e05281ff04021c7a37dc1ff04022f3a377c0a503fe080464f8c0d02c62e8a353c06708b90f1e367866a832708141008ac900ea2e3a0a0c77115e1029605283c701c219d40a08aef03fe08040c982050ece37bc1a48c1f0e962b8405588cb0d4e35cc42e8cc30972111c700414183fe08040c98b8718f102960a081ff0402064c45d83c70dde038433a8641078a029455187708ddf2bdc5e5414183fe08040c988bb01c219d43208205078a080c37d86ef0ee237bc1a48aad15a24c34388871302822b7c56b811f1b79))))) (q (q (q (ReplayFast.packedGroup 6 0x1c62568c2cf0e960bec3b38720959f12141ee4ac98b960292561c2df1535193632686ea95370d2c2da91de94f71b4c14e4a2588b6117c230859f1a05263e3ca887704fd22be2cf88ae92ab12c422d88bd9cd2117a45bc4b125e922be230845c913b1184938488790e613da18bc31718c122160fd93aa90771dd4916483783fa2baa1a0c1fd068120d60fd898e8f0301943c0479983f61e620e2c387038920c600c8c62905f39b422d40c786de031a40fc1fb115d0ece26d83b290370cac99a47bd88fe4dc238fc20726f91c1e18f8c5e839b005c0e646fb8eee2272070c58701c11bce33b93908de310bc9bb46ef82024cb234dc675105d1a461968c528d1f185463f468d8cea20d2339c3e5110919461d293948c6f0dfc9c9462d80d64d8a2ecc3ad26f117461d6930e8b9f163464045af89da2e222d3c33b159d14961d08dcc88ab17dc5e843f58b324ba21edc5fb116d0f5619b8158879f138407c43b9870217cc3b143b58d9e19b21d9c4dd08010d0e1e183d1060d0c562e886390b9d0be62c18728851f17b43b041c9856a0a720e3c2a70d9507161ae83150f09070e15b81b987460a720d0c3d107960bba0a4cc4701f10386193872881bf19d4054c7110cc102960ff820101c202940d080a901be11540ff820102ca059c4a28947079a19249158ac90ec1037e0d08745015302a43bc81a1014a038433d820503fe07d410093ad0b0e0c9c06f86df0292058c2ed8aad12f225ec56484550c0a06e401b84d7038e070c44783b3055623643aa83cf0d2e19ca0dcc1a103fe080405280e101be05240b1897912f62b2422a8605040a2ab42ed86df01524eb42c3877903ea06e4269888f117e4c4a0dcc1a1014a05240b181ff0402038406f897912f62b2422a8605040a2ab42ed80a9275a0c9c2c387790cf6305c0dc81c30d321a341e7836b00e6383c0838c050c6219843798c1a838707fc1028aad03ea30849d984d9038906e60ff8c15040a2ab42c38779006a070c5ed4149814a06842d381a1014a07fc1008b77040a2a6c9d680e101be254c4aa8ac908aa0e6430386df01520c9c2c3877903ea05240d188bf1182223c5ea84d309b22eac5da86990d2a2e420d1c587262505261008205153602940d093ad029200dc5d4803517160acc3338bb4829307fc10080a501c2037c4a98955159211540d08b770c0e081454d86df01524eb419385870ef219ec0fa814903462ed40dc83b305562e3434c8697175620ec33941b9840207d49d68205153607fc5bb860703462ed40dc84d30d1e2eaa0d1c2b309b206e20a4c0a50b4e068206fc1a1014a0f3432481490bb2037a0a4c20504020684052814902c62a6c0d18bb50c0e02a49d685870ef2038433d81f50681068e1028201034202940a481631536181c05493ad064e161c3bc80e103fe07d417c81a31716072431b888f103623641a18b8d05560a3c5d586950ce62e4439f883d08aa0e543568b9486870be4100867b07a60f3434b8673107e32945ce428f840a080454d82ab00ee03ac01b8667175107260d080a50292058c1008205153607fc2668bad0d5607220d1c0e1014a06840b182f9040a080454d860701524eb419385870ef207fc0fa828f09a613345d58bad0d2a19cc39f81a285f308042ec85d70ce61a545d5428f806a0abc0dcc1b90c6e206c07441c988aa0f343248761274d070e0ff8205155a07d433381c2838f00dc26b81c5917a18da0a4c1a103fe08045bb85db040a2ab405480a5275a161c3bc80e10cf607d40a486cf03870d046104149814a16bc0d040df8ec219ca054c1a1014a038433d820503fe07d410082030152058c2ed8165155a2c6461180df0cd2199460a828f18424ecc2c2877b18ce22a45d2888f0632181444386ee81bf068405280a902c607fc0b28c2312f625e4070820117b6052456480df274e11520a4c0a5034202a40b2820303fe058c58c8205155a00d41578c2312f625e4070867b0c9e0f4c100873d051e0524075807300ea0f3c60b869b0d26198433987070ca105260ff8205155a193c1478203163200d415786490f7a0fdc3ea884f11521f6c3648c1b1842198c60a858515b102a60d080a501c219ec1028201038a149405481c3275a2a6c0a481c709b2135c5da86631751071e102820115362e2c01a82af039203a20a4c20504022a6c5c58035055e0c8c0ff8b7707a619ec0fa83cd0382071c3678bb50ef6319c57588a911564b544068149048a082417182f9173908362b3840c839308141008a9b171600d415781ff16ee181c32781f50c92080c3de83f71036213c45486c9176a198c0308ba91a1a161420d863707ce17542a08bae8387068405280e103fe08040b381c916e2070c3678b82838707fc1018201014a06840b38aff040a2a5401a82af0646038433d81f50ef6136463388a911560fdc40680e901d60914015878f0f161f1c3d681c3275e2bba0e1d2d50646223c0a785d70baa473c105807e815302940d081c501c219ec0e18669041a08140ff81f504024eb454d8b77176a2ea4303877b056613646338585006e22a41fb8831111e03a420d85d70baa02a48e5420d83420294070867b040a07fc100820302ce2a5457f8b8316f213646338585006e072e4548831083107260d080a503fe0804302860108aa2f245bf41c583fe08049d881671709) (ReplayFast.packedGroup 6 0x4e447ed846527524ebc25f828d11be4ec29d4c02b19414e462829391275645329c8c15f020a4e4411c823724794e466139195142e0d1c25f87911fda4e3e40a91d2a6171414985800b12aa227431680291b11227600584b10cf2102c44e845aa61700b49168c27229948b6016900b86023ff63c88829247d0ee639682250e020ee437f4dbb8b4e19c246fc027194114162828851802600449d445058202141408188511fb611946dd855d20f52146282885115f24e42428c0050202004c00886db0aba198420688750d621c6439087330cd21cb418383bf05e6088c7fe882788ca2142282c1010026004441388df245a423c23293a5194214140138661276e3b2246fc8df104e2be48a948df904e04042ae938f10ea423c24f84bf11be3f52413cc37104e04049854827986e04040098011000a1b6c2ae938f0cc2103443a900b0d6212fc38c87211f5a19a417d8297104d4ede14686a924ad4ed625f828c986f0c040168c3682df05bc08e82cea767002c6cc8955205137f60128dfca7633b8407f8ed0a75f3eec07f8faea75b03fc87d53aba71e45624aac67912a94ea69d3850526414e9e33c8660a617001484490af08ca46cc64385b7261620a29d2c4651b754e3e232938ea72b0c0483d53938e9a0b443814c378f2230da9c7c15f271e36ea9c8d0f5020646529c7c5670aba04129bec2e1223d2bbe2d98aeea4e3147470151cf8ace2f0a652c26d111700ac6524473805649c20cfc52105c20b3441488210f922124019888b239e044408983f107e61bac0cf8585099e11ca45bc51d116d11ce193814d08e621943eb43eb87d613d29bcd1f323a54dde11c8790a3c713e48f183eea6e300ac3ca4c2f8a3a30ba914c3011a09487e1809228986f20a490f48df852e237a428c55d1b7510663948851083112362468c36a65b051c9968de0a6c70a5c9abc26d04b54d1e2ae8bc2a66b051c088532d8f8e0442994c3c902b14c9e23291a2a64711841f7487b8fde21ea990c4b110e912f625e84ad07b94c7e65a82ce9957098465548c58b6621dc42f88c49ba716cc6e99374a63b0f742b184bb10e94c3e28d9270a60f14749384ca58f223292978c02d23954ba662383f2a597002c45e43eb8a86167c206845d082211841f54b8988ca2e22961c0ed01394a9e1f3867b23dd4a862a18bc2a53b047c1674e3d8fc205ba5c4cb891996215c2088e3c917b18b445e52718f2a30be43b884b185d4956005884923ba22be1f988af09ed493e0af8104a3df001400584b112aa116c324865323de127291ac543251948ce2138551081922f692784b3117946e62d991b8a45b4424080907ca457147c27b522588ca3122908d08b01fe432a68bcd17020604048365203a07204048005091a29a040c8674dcd85c22f42431d08101fe4302427cdcd020241e220dc41b109e218a805d123020242027fed123020643027edcfdb020604048394fdba1de03fc8544e6da5ae0532711d0570202401a707d0570206406269ecd3d0206040483b4e0da476038268ace0d1a2a04047fe4e0d82be040c68a4e09a03203fc8034e058a364ca2700c27100fd37b6138825c9b9b42cc07f90f89a7b42c407f90f69a4b09ac8d54d17a12203fc8684d15a01203fc80d4d118c4a07ba687c41100bd34362fc81b69a070b948ad4ceb84d64a0a669c46d2395333e3e28820999b0b0c1e74cc980b2215402f4cc38a3a146c8324cbd85ba3cd265cc80d115532d60b787e3105132a616e821098071d346014ca5902a347264fc2dd1a49324680080ff2025323e1368c89868e0972640c51d239531fe7ff80ff202131f680680ff203d31ee80e80ff201505160a281109887001400582431b5a310c0204c7580b60164208823d25852006400868898cf147416e8a4898c70b840884c5f9056233262dccb525213166290919a910f16cc4434c5587aa0172629c2e50a42044490883f2989b055402c4c498a42472a623d3211089311615c83589887098406b809e9883146c28e9052987b4a740704c3b875207ba0aac15502b2166402e4c398c72190c2b4409b8136027c2fc926a986f12541ee4c358c2e4bba618d1a3100930be92a83f09857157c2064c2788ca3282611c0272565308622f845b0c2a17ac2e54c1f800a10ac02f4c0f86f20a1a606c201040a026a605c5b3242530263a787489807084c3458801911a20025ffc2310f292fde62080a297a348941664acf88f62b3a214c42908192f3e1ba926a979b0d1c1664bcb88be4e146544bbb90960fc25a6cc89180604645a64bb7991e301408c8b4e976b186c0f64b539762302408b8b5297670cb40ac4bb1823e046c58b4bad813a0dfc04f4bab875207ca5d4c2b901f52e365c68fa105ba3f6a5d2c54b084e10325d1c21110074c8c40148c18f4223025cac5ed0eb92e460c785cc971f0b74575427b850609ec1ac4b8d85be0b947cd46ed99d61bb25c5c5b3068e477a5c4c5b308892e1e213855308192e162f485f108b92dde3fe8821238d2d7e232826d16ee00043c887fd102a2d7a5bcc41104192dde8d9823704b52d7e136825b0456083a57ec42b08192be6232802d19412bde2d991c28a7f217c222453d8a7e190c29e48939126200a57ac5b115df48bc23292a710892bae1a48ae095cb0d1c91291c695c309b49c5938e95b30bec3904ad78e62)) (q (ReplayFast.packedGroup 6 0x285c24f88b7118a12c4707905a8f4b22740af80110026204433086d7033e002c23988b7215a332c208842b1daa009c46f800108c2119c3d287fd18863d1254dc87d0a9122de28d8ac2913b004400988110cc21b5c0cf889d100e382463e85b10a360b7c1a491de9023067c45b8a170ace19e47f78810918b0b7428e8a9a916f067c33c88110cea04148558eb31189204633a810518f6201e16e8c2f100e20ac654822f0595067e0828013002222dc07f8a17041a127c2088cc71bba198436b88111c4610ec9658ed106963ad40cf8ff49da33ad47cf4e239da2213e7078e229023345442782e10a420fc41a488109bbb331c45b8a17020a37747c3c67709663ad47f94ddd820a22dc50b849f198e33f433a8ddc9da30d2c707819f2325383e5b28eb310bd3776002912b1c1e464267ec6751a79331e45b820d0822285c24f8013002247bc33086d709620f9c29e80ff020a0c547688f95069616d4663851d26ea2a6c43882d105c21f7c42c91e116ca3e1c99f9126998f16d41a58cfd20b6146c17b8cc699fb00146ee8b6519fa40ba7cac0ff1f2a3f6c87982e1069218fe31f8c2e9f2b03fc80c8c7d0b62146c17b92889da3330c7ca827f153621c442c8ed116ca0b848cb4f95a1e23e5463d51ef8cf222dc1068a170ace03fc8f78fef8cea041432b849f0d6212fc39082fb2406374c75a8feea4072bec82c51ef8cea10440828c7b21e23f6e28e8f958b624dea768cb6520b122de45b9083069236ec768802718ff1e4440a882904be0b3e11a82ce916f493c00980111fb6198436b8c7f113b22dc44e4eb580560d249bc489da59622747ca4c7f98fe30bc759c797212131fe63f8e0918fa36ec2d8851b1d6a3aca7edc0130022195c98a8fdaa12320ac1a48795059e08cc12f4fdb820a002c8428ddf18f636ec7698fdb12aa42aa7edc51d1f2f16c475ac4f7255621da707ccfd16c9377628d92971c092b261e28649079a0d4c5644c0f8a3a31e45c4c5b1093e3772400c5930a711aa615f8c0e880f285c1468ed0841320041074105a77e1aa4929915324a6082435481050aba2f0c6528fd48413101c3548209229a2d7e63c8c2f10a312fc9b88fd4880f101c5c486a92755101e20388511c1d101e20384f1020a1aa45af90909c1f04148f784069a2f4eb485a4407880e1aa4929914c993f1cb493186ff0be614e2401c80319511aa61048b8f0209101e3548406887f30bc16e882b06020b2a203c4071fb6345c1048105193e4c9c4024407880e082600582091b362554104843f09e2480c57c9036887f082481c843f04120414005826d16be222c81b88bd1f3510fe1048679087e40da104cf971d6a494c70793c3020a082495353c39d6a041464792530cf2383a9e0d063020640829bbc4b310e93e8e8318101201d3e5e6478104824f00a40e081270f1d3e567ca80ff1f2d3ad69bb8eb51f462e246dc905c9f474ddc75a843f1f4641729dec4270e6a19aa7d1d3b3001622f49de8fa2a3df08248f7489d805622729dec02911393ad608280110026198436b82090cf60f9c5af8eb5277909661488258a77f0f9c33d810504123ad29ded05b27770b7c5755377a6ee494c33c905c887f16c421f5377820a4eec647c26d191e0d1c40a937717ad4eee082826d24a64eec97a888b0cf212fc7ce53bb820a09b492986570a26146c33c8e0920b60c0464d82d124c5494e5af81049c7b0d2c27cc029038238f43c7443f88ca478c24f843f10ae216c8da91db07de494c27c51e3881621d4208854323c5300e1688c02a767408407f900e824f1f3c09353b1a19203fc84451ef87ce19ec75ac67923dd3ace75980ff1d694ea639093078d6221d297fc3530149211e66d85b1108d141636b9262820b1414278810525fe22dc005927101fe364c4aa52ff8cf2057c278800b09624bfa938c0130022002c35a4db9801636e44aa47a1a416075c3d088e698f3147497a46b5896219e44aa88750cc20f141eb86410c9e18b414e856b0e221b02239c4b10cf24bfa082c505260e04142038e0908ca11cc07f9021142e12fc9d48f9688e74c1c082850508e6101c70484651b76237c7594407880e119493844078a3a30bc97a840701fe12fc9b88fb8880f12fc9b88fac820b4c1c2828b89020a13c40af8315206e004c00893b10b6a0d2c82e8a17097e3e74203851b20b61b5c33086b505ee0a5c63c4407a4021d3c203905aa763041480352638e5a1c025bcd26304fd041628e92f515de057c2788c2f020a4dc413f886f236a4ebc5bc83f0a75f12fc7f8539184721e52983c5050d5300b4613802d1a9e40dc180905d0d52416c28d92f5097e4ebc7ce46a98dae101c396903725ea144c38082d11a09101e009801115461aa435886d7080d353e0169306880f3064396840688e711cc6a7843b27654bfe61088749a9f11cc2828d4f2052119463f8ccb11be10ac75b4d4f88e61414814902308ca0c042d88349059e475c414854310ba4bfc43a48638dae1cb438c4473a72211cc282851d27624bd424f8d4f10c54ec60168505276234d488353b18a0a00b428e92f5097e0c0469a8fc7275f0a5c997447388e64e460058955113a18b40158d7888e7141428e8aef25ea12fc2398fc69b7709342158dbb183d4c2e2db84448a0b1414985800b0962255444e828d004e34c2985d30b0a0a) (q (ReplayFast.packedGroup 6 0x448a901c02104453fbe5c28feea3df17ac22485cca3c7043406351d78ada15ac2c5840a9a23033468880d0a37317e40dd51ad858e03e28d3c6d90a1d465e1d182bb06b144a636790f18d421a741c085f30ec142ae36c85310a193fbe2c48bca9fb717a42c4861507b93a1674286fc9c6f38dc9264fc189ca19aa7d1c4dd1f3f137c3354f95948a1c7c33f8a409f0f14744e04ed188ce11120a9c15102a63b0e3388eb38cd60b1492547398e72166c09f813d1d170e941844e8586fa0bba727c2f706a20e7c0c84e37880a36342874e23847a2e8a707c331066a19c2704d24d080216247274e058ed61c6a6eec20705e9374e0c7861b032d36ee24084008477019c0368f48843f0a5c445823b04c208f410f4db989722892442c391110920ee305883a992348cc64843418ef60d0241bc77b106d031e3bb80c6838f132c0e347bd8cee1ef2094c01b0251353e2e1845e9a330f848d34d17852e2f4a68ac411264533f6316806b12a93356126842b0ce1332e1a382cd104a46946444ca9a35a36b2650c06712a93246904931c990f093400c8222990b187439048af90ee212c4574c79881e4dca605c3e325a122f603588bc97ef1b5c9aa46b5800a002c35a4b698e9a2da25c4c8771096146c4574b6984c21a8a1f5d1a5238a3212037cc0b16d20fac03790cd01fe4232087c1f903f6043a5b4cb6918162fdc28e806f07d60d2433c8c790b622e248ef82dd19212e260028b8896d30d246058bf700de0fac0028c8719222da45c48c78992342fc07f907e96d301bc5fb8c0b07d6002c5b48c9101fe3ad425c8fb699233ad425c8faa990f14741f582dd059a477c41485b124aa31e685180ff21c9302e9168c0b17ee14741f58675228e2bd433c914298bf162438e4c4383ee07ec0904c0ba45a2fdc016851d07d6002c978879508c221dc9ba859f0b6211748a147478eea1ddc3a34bf780de0fac81a922d202e03fc8024b7989721a6a5afd2af0ea92bee33b8aa2916f12e45b4406f87d601bc81a83eb069a01bc45b8b5f20aa16d41f58013002222ec36b90510cc219e482691b908ca216c57d8c0a96bf0fac002902718822de245bc06f07d622dc82980130022323c82888bb20a92bee289884e95871b5c39686fc90a31b5c427d1c511920b349c9874880df16d49ba887107d621bc8da851d000a002c1f985b500dd201e367869c8f7319e4551406f88c246943ef834d240247840b6825d00de1d340cd826101463df433a86a287d713c41f546b58f72121c1408bf7267d16b616180fa87d7201c1f58115026e004c008800b0d6a16b481b4807826e0fac6a78807005a1b3c00880130cea19846508461207e1a84427826111163e6a403c105207631e461784bf237e3f623cbc0271d451c46148836287d704dc1f58c790962303c5af45ad98f230bc258885087d704dc1f5800b0b5a40dc6cd89548b5b04dc6488011002619d4330903f0dae1c4481e43eb826e04141f5800b1c6e25548a743eb820a40ec21d8c79093e453c81d909301fe374c86942338d9e19ba0cfcc5f0e9504de91683eb0466067c09b82dd1a2e0d1c166882910421e443fe8231195104de119819f020a3a148ce912f216a345c1a3812d170e3c5c09b802726f23fda09bd209001612fc5e1869b0aca04dc14c83dd019e2b0c07e43eb87d630dc119819f27810fae119819f1f4508ce2d68797033e08cc1808c2f105648fa119c807020a44cc9d88675046644a41f592cb26e23f3a119c3470a3a16cc57d888726ea08cc9454c1f86560c222d6d22d033e4ecc60f905d0b6616b466548018e061bfc5c288008853154c2144c1f801619e4258937308b6167c23091e296d3147422d845f08c2167c5b447978f2e04549388c1e8f2f307c0cf800519aa19dc9658c4307d61e5c4158c87025a345407f8cfc9887310c60f43eb8a3a002c43b884b07d64dd266ac10500163a2c4aa4c43833e36e25b4cb6926e9307e60f8d4f033e417460f819f025a310a092c025028e049260fcddd033e31e4617812d097e346257dc5b3068e2bec66a91d6825b36ec57e824d025a307a2d6c5ad1c0937760cf905d033e4ecc665819f1bba38162158ec29bbb16cc2d6c0270b59310e6218ec29a3320ac3cb800519fa03fc6438d159dce34647e04cfd9dae34647d84c9f8dae327a66bc2dd198f00b49144c7d85ba0b2c4158c2e98f719d44274c43804a1e925c4c51d0b620d249ba91df10e20b448d292ba95870a043cf419fa45a067a388c011002619842d98e0510e22164223849f0e2221d244ec51b1139237e016921e918b0cdc90a489d97124bd2427c4bf17861c4636787110d7120462338e028f4b16c42d6c795251a217c66b4473805a4a32203c46704d646ea0cfc473080e285c24f87a5020a004c008819f0cc21b5c2588e22833f11cc2038a17093e1e940cf81051f0e0d2c42782dd059a20a442e8b650cea4642239c407041a104407f87a5033e041400980111a2a0b7467e8aa321f214842d6824308563b82203c7a5033e04140098011001642c433a8aa321660b7c203815f0696471c4148821104a1ff4463821304c2204423990a8902316dc8d1874908c21d3435144078f4a345408290b10022004c0cf8675154642cc29082df06923ad48e38faf105200cc25f84068f4b067c00980111022198436b889d0f4a) (ReplayFast.packedGroup 6 0xd243a18e11041625a44b5812317b9012e04487c1065a021c0fe81f7009a2aa4064837f06ea0e0c1bd8aa7155a2af4555809b0032012c552817b84160d24708409b83ee07f447888ef0136048e0bf817b002903261d181f703fa2adc0fa882d1cb24cdc8cb83590bea17ec5588ab915760ad455a8b6d157a19f473d404d81121f04196808703fa07dc1ff882d0c8605640958123155e013402b80c8824720b42fa8e5908224e0c09143ff86fe0dd455382551559048e0fb81fd156e20b499b85f5156a142c74040c983ee07f447888ef065a05e40aa8aad025609544c18aa702fe0dfc55c882d0bf61d0c55e4089810e0cb43e080890192005c0fe81f7024623bc4788ba102f2055455688a704aa2aa2091c087065a1f0404480c9035e07d40fb80ed00a603d4047865506b20e8c091897b04aa25ca091c1f7156605ac0328017065a0bec09187ab0b2a05640958b6b1aee09544b8412383ee144c1f483ff1afa0a5c4b88ba11b924c746be40c980ca005c0fe81f7154e25b44b78bed00a6023c5b58453002a2f945f3817b25622fbc5f583ff1c91022604380170f820cb40fe81f70132023455888ef11e22dac0ac85990b2a2abc1ff8ab507d21034720408783fa07dc04380890192048c58f801701da03345538291056a0dfc6f54b1f81120324091832d03fa07dc0da81b706fe190c553896d12de05640228e50824703240fd81fd03ee29fc589808d02450326043826101920dec93581b50bf22e4a064c089010e07ec0fe81f70192005c0768a7f019a260c196812b114e0552064c0c9036d260e0fe81f711de23c400a40c98bf217d432180c9065a02240fe81f70f8236a40ac812b130223bc4788ab5156e005400d804d1d022aba4c0c26103ee01140288053043a0ffc3d7897f13120fa44c08983002926264c48987002925fe4be897f00290326044808703f607f40fb8a7f01de4e4c58c8255162a0e8c73f80c9036e07dc0fd8383165217bc3a18b22819307dc0fd8b1f03fa29fc0fa91b9272e06ec1ac8b1d08b22c8c2fa85fb065e10f43828b271ce9022604381fb03fa07dc0318089019229fc05d8b1504aa4e4c58c40c9811209840438063000607dc19680c901de02ec02880530caa34340b581b5036e0dec2fa821d07fe1eac3d783e91567305412a8bf88f5f35541358e128f57306c12a8bfc82d72fec12a8c16826709b41388d4c8193021c03181fd03ee03246868ab0819307dc0fe80870112018c0da8375155a095455480c9156601ac3e081b7156e17d42f78ab51b522ae4279843d1cdd0226043806303fa07dc0448aa702470dfc0da4089a53a021c05e80ef00c607ec0fb8b13065a014c32a8d0d03ee2f8c0fd8b13010e01ac031800305f62f9c0b583470112048c09984091c5902260fb808917d105ae6a38dff08ce10046fa41239a82375423384011b910226044807b0816356a044c1fb03f207dc3d587af0f9a1f84091816b0a8610f42048e5a810f4ec40448051008a021c19681f7179e020407a865517b22f841df926b0c8605640958d7704aa4a9e4b6896f002935de4bc897b00292f86196865503ea07dc17d835906f608745f0825512f225ec5ed8d7718092f8619681f712da25bc00a812b060d2f660448bcf01ea02049d88045010e07dc6f583bf06f62f6414e8be097b302245e793b1008a020407a8bd91bd70cb40fa81f724d60d6432183a302b225cc4b88e5097b3021c9d8808900a2011410e8bcf01ea02040fb82fb077e0a744b98bd912e22fd46bbc015041604ac6bb931d1b812db628585090db62db25e7c1b5036e0f2c32280f8811307f40fb8089036a06dc1ba83830bde2ab455e809b8e862ae2044c1fd03ee37ac55880890bf2005c0438aa701362f3c1df83cb155a095414e8aa89bd707f40fb8deb254e2ab26f5c087002e118404f800b276207dc0fe8aa704aa2aa40e18aa5065a1f049e0837b155608746f553c183ee07f455b8461154e07d48cb926b157617d42f785fb0d022ad42858ab91cf71a942798e7a810f4ec419681fd03ee0dfc9e088ef11e206d400b808724d6190c72881589b170a5c6c553b183f607f40fb8a7f27624f061bf808d276e19140dd53b183fa07dc0fd8a7f16264a9c58c825527622c529dfc2b9053937ae1058deb068e38429dbc08d11a14ece12a8b14a373023c8dc53b1857206e29d6c639036d4eae9d580f8829303b407a8148a7570ae435f539386ea06d2968c3a502ee186c2f781ef0fe24b429bcc059065634229aac7050a16367c5454149874a07ac0f881350c7a0522956d2ad11a94c8e2fd882ca63b00a462151ad89da46b2740c1fd03ee17e42f78ab1157239261f484f31c91394609580149b531f0419681b70c8617bc0ac812b0a15367e6cf8e491b5214847404d9fa63a367c28f8e50a63b146c28e8db0a5eb082c91452f186f60bba968c13500294b2e01587909a130dfc1ac82bd1a114aee0ba92a786ea4872684c2bf00b1310e6848c42a53b0dfc04381b4964f07ec0fb8b27162d4a5e1bd882ca51714bc8d3528983f607e40fe81f715fe011454a4cd5a53a4a325a9c3e1040e2bf49db8cd50e1219825a6cb53169949c694888930dd5498e216866ea4ab17a430c83dc99db0c04676524fa49e494e2da85b722d5493e86e85b121b548a690f90c30b62430290fc5b70b6a)))) (q (q (ReplayFast.packedGroup 6 0x11c02491ad0cdd01160fc81fb0012243c0fe8a7d03ee2bfc48880ed017e030405c8b05008a04d409c80150032011c0248b010812356c70b826b00f61eb4114878a808b07e40fd800903ee2bfc1d2830703f207ec00481fd14fa07dc57f80bf160a01145818255160e0e94025c3c906a101160fc81fb03fa002453e80ed008a0f241db404583f207ec00481f715fe0e941834009808a0e940408009026a05c410e4009808a0e94040800906f607d41948359010e03bc062817301120afc95d81b303f6012c0de40c583e218e40dd4087810e06cc022837b03f607f495d83a503ea0ca41ac87af1a12114a043c37b0652012e00c82ee8013020402283a50cb204cc00481b503b20c1a004c1330cb20ffc0d98045074a07ec0fe837507060c1c09c81d9001223ac4748453018a4b441dd400987fe06cc040804503f602fc06080b9037a001c004801b0032011c3f880490bea17e4204804b25a21164043404b83f6012c3668b4482670ffc0d98081008a0e940fd81fd1a8a05ac1e58375070606e422980f90c7a07c40b98177026600640de4133a35a03e442a83cf09ce116420486a50266021a0b5c0450cb20ffc0d98081074a07ec0fa93990f5606d41ac8173103600645628e590bf60eec04482c70d4a04cc5978b35168205ac59e43bb83f607f41dd8a8e903705ec0bf82b90f5f0adc02c465987fe06cc040804503f607f417d83d107920cbc19593990cb23514664801b158a19142fa85fb01f24d5232cc1b50f56076432c47ab82ea06d232cd3990cb202fc06080b903f61eac0dec17b02ff05fc0de80148f5707ec00d8019158a012472c85f50bf6116438287ab0f5e1b345ac8b5b07d22d723d5cb3b16622cdc59f8b33166a2ce421e86e507d245ba366c1fb0f5e09545a48b4707d22d2a32cc1fb03fa2a1c5408a8300b2082c00c8dc1005a310a229ca851506095454443ff8366020402283a503ea0dfc1db8d0903ea01141d2808103660dfc1db939903f607f41ac82bf151e2b140da85fb02ea0eee548874315110ede1e882850032206a0d9c045074a06ca10ed3ad03dd04ce0998e2104d6359a040c045074a02040d9c32d02f304bc1834149825e18ec5d94081802e01141d281fb03fa0204076806311d601644748015026a05c40f78625114e46c2040c017008a0e940fd81f502f2023404080f5011e4aec10e8359035e0e0c0f581f1026a186c312817b032a0edc0a48919037206ca1dbc1fb0cb224b449c891b128224c43518683087a39c210ec04502f203d495d8081011a005c1d281fb043a05c40bd83b7002a0a740bf43b7a4c206f210ec0f5002e0e940fd81eb026a06e40bd817f029206f648c81b384aa24720bfc91b04aa247a0bdc925124e00520bcc017008a0e940fd81f503fa4de402c8a830656070c5428255151205d432a8e8903e20b14091c6250d7d021e0fd8b3b166e2cd4026c43d1cb5012e0fd8255165a2d3c1058e16808b07ec02281f703fa29fc025808d162603d40768087002e24544898179163209540dc8b14809707f40fb81fb008a29fc48a8913010e07d4025801910360134589837f057e0d6432a83a716322cac091874516450136025801903ee07ec02289151226021c0268179163206cc9d9404d84c2012c00c881b03fa07dc0fd804514fe2454489808703ea08741bd8089162a09540bc8b18809707dc0fd8045122a244c043817b01362c4c025817f06ea0e0c1bd8b1916522c5c12a8b15009a06ce0e18ba7114d05fe043804503ee07ec0bd809b1626012c48a891302f2021c02281f703f605ec04d8b13009607f453f8915122607d458c8255162a0224194832b162e2c441058d0f1636215409192852526387c037882d1cb21ebc2fa840481370dfc142404b83ee07ec0fe8a7f008e2c440248b1b0036001400181f5005e04cc3d7817f03660dd41bd8b1903322c5c12a820b162a365c04d8e7f164a13b40258b211fb6102470b404b83fa07dc0fd8a7f07d2147458e8e1f0b8a012a0bfc1fb03ee07f453f804916362b1472c817e82f707f40fb81fb008a29fc1e582bf05722c4c58a8255163205ec00d8049158a1ebc72c8b1b02ff17d458e83e9164105ee04381f703f6011448a891302f1032615e828481370eec1db86cd19720912044c3a31889012e2738498808b022467b804b00a601440228089010e026c064817f044605ea0bfc7c1065a07dc2ca85f502b220b409583cb06fe4a9c5f9806901f246b41e784e717e21a942048be70cfa398a0bdc09b0096014c0228089010e371c0fb817b105a0dfc1ba896d12de2fcc5f181230e862fba0bdc7c1065a190c2fc85ef03660564095850b02f605f615f828482f707dc5f68be517ce2fbc7248bea8193012c028804501120cb4043837b252e06f4322815901920bba0b5c67d1b1503260fa82210fda4edc13c839b2675026e0258051008a0cb4130809b06f60884177409b84c2012c0298051008a02243e0808703ee08740b583750192301412a8bf51cfe102404d416b809601440228261043a014c044832d010e07dc4168e590c8619142fa8159270604ac3d78981001a003c0be806925e62acc0b583e90f550326130821d03ee0dd40648bdf02f63092064c37504c208740fb82fb009a2f6c1058e11247e2f4c41482290f21026e6ad826b1c2d0136130821d03ee) (q (ReplayFast.packedGroup 6 0x19040ff83d7078a080c21c8351014a0a7428384c3010604f4319408387a60f3427d80831792199435f463387a60f1418382d10a1a1c7428987230e5a30fc6ae86331b0608140ff83ff01b22a4a319cd231a3e33b469b43ff840a07fc1ff86330c6a01e455380b3158118d610281ff04022a5c0598a948c6707fc1008077015a01d45b943ff8c6601d41ff4633840a080456380791539141e1e983c52666157418393a888a71b6c21c444d9a5e051c6d34217876a0a2a0a0c443028219041e6865307ae0f1422681c909861a6c10b828a889b110c03480968887025c1dd843887ff07fc1008b9901562dea0a0c141012d06ee33a930c82830f141ff80a703920f840dd8641079a0f5c21c83bb00ca0a2c33a930d0db605021ffc3ff087319041e68649078a0d442e380a487ff098453a83bb00d235ec6b7830125f10f3e10281ff097e033a1ddc1ff04020f341e2810319e10ede102820100164daa1aac08b07ae0f34142820504020d5410b809c86ab0f5c1e682850006062212cc8c304b508a6129866e806700cc40241bb81160f5c1e682850376085e032809683770814100809d000a062204bc6410c9217340e5408b808a0f5c1e68287050a124c04b808b1a4e0814101805b0856390a045c04507ae0f3414282870926022c130820503fe009c44587911afe205493a41b5840a080c6f4800108221ff466c80608367009c654404587ce098423081ff04020f343298649078a05cc24c81b3008a112422680a50376029419e83d3040a07fc1e683d7078a01bc0da80ff0206376c6988d65004a32743c88d89102a096406641b586aa0292022c1b3079a0f5c0b9828b0d26192432983e709320984230820503fe0114005806f08be033c0da859f0c8219242e58101042e346c6b98d6f043b4b644204217842e32746908d1f1c7a348a10bcd531a8638f46a441b582be040c9b0935b193a34c2022c3cd07ae05cc14586930c92194c1f38499050a19040ff8201078a085c022800308be2b2c36c8351036901161f18207079a011210bc21d07ae0f340b98285042e06cc324865307ce12641f1828b0d321a4c32783d3261a19bc33684390e7a1c2443a421d8c92194c1f3817309320f8c1eb83cd050a081c022c3c5002a011422892fe837706441a741b5831e172a0d9c17307ae0f34418828482e705cc04583e705024db40d99365012e09840da81ba83974d2c05241b5840e06d20ddc20703760054037888b1b1106ee1f38c5d26d906d600a8187830e19820d9c3cd078a113c0bcc351014905ce04b817908c20f341eb8287090e1a640b941958b3e0cf405241898c8207fc10083cd0c920f140c4835117210626327864103fe0f3432983c5014a1e041a74187879a0f140c341798c92194c1f3843b0932025c24b86990d260a041308461078a06240e486bd093e05e46008d7882f30f4c1eb817904a6110c42b91b525ce0fba0c4c6490ca60f9c21d8499011608140ff80cf08c2194c32483e7087612640458261093e397c677417984c205e20b9c2611c3a05e40b941878206141c97f4183847a19ba0bcc205040631d20b9cd2f1c3a0f4c1eb825325ce4d72049c337012505c62ca815682d704ac0ac41498b2e486209ac5930a1904ce3af8e8725161d8a095c58f0b2a1432091c34d069242ea090c5890be60f7207ac06500ce1732077c3c1018b0efc17740bb874a04fc0f640b986fa1d8205ac36b06c2315a043c13f03dd021638e87708107322c179408186660562026c4010a71012602490e50b6a45f2024c5b10b6e439a022c3e3195d0026022832d00120e940bc40098092011400481f903fa07dc54a9289128e251402680bb002a04ac1d1807b865a0c1a026c1f703f2002402281fd152a01445b881f903ee01ea024c045001207e40fe81f7005e01240268a95273601448d68b71170618d431981cb18950126022804901020e94097862503e502060fc800903ee01140fe8a9500a22dc407a81b900f708ac5ba404980f607e40fb8009008a01243e08b7e80f7150c43a804d1b0200240fb81f9052e25144a382fb00f600a46e78b6b1bf248f4716407b83fa00240fb81f9052e25144a382fb016a1ed43e787e100f62dac6fc8e2d068e05a203dc1fb03ee04846e7404d808a01261d2812f029207ca022c00903f607e40fe81f715fe29f41d280451a8a01340f985d10c7a186c3128b0d161601ec0248b0301222c240ca843d10ea396a024c1fb001207e40fb8aff008a0e9402681eb0ba207cc31e862500f601940fe8a7d01ea012414e8b04809301240fd81f9121e07dc57f891104aa2c1c0c1801480f707e40fd81fd14fa46b49d5404d801201140fc81fb03ee2bfc6a28049074a243c0fe8a7d122204d400a804d16060afc04180f9079e215431e84e7161610240f88b0900da062472d843d161901360fd81f90012243c48881f715fe04d40228049002a07f453e804d09d601ec8d680f905722c1412a8b07030e189c091407b83f207ec0fe800914fa243c48881f715fe04d40228049002a0e9417d8b6b010a019c0f88b090c3618945868b0b087a36146ff8297247a38c2026c1fb03f20024487891103ee2bfc09a80451a8a012400a81fd14fa017c16181c3160a095458381870c7a186c31280f9161a2c2c204808500ce0134584404983f207ec0fe8a7d002e) (ReplayFast.packedGroup 6 0x376c2028513079a0f140c984f70b3e05e20c9c63510ee1e544a38d6f036a18b448a40238c6a00c46f18353004605cc2308205040205040508d43032609ac6e18c710a6210e20c9c6350062378c0b9846106a6008c0a08dd7040a08040508d430c8219241aa8003080a14c46ed85c70b62064a1aac02308850d4e31a80231bae05cc23082050402372c23384651a86377c050828106a906d631a80311bc60f7c6eb817308c2081410081410142350c2358ddf087214c420286d9000e4c52011c1b50c6a008c6a1817308c200c46f183d3079a0f146e287dd0a6200cc6c78c711b7a0d4c6e182ef033a0b744a047dd811618ca0dac6350062378c0da86d90cb106d631a81b5001a1f720dac635036a37423eec0231a8605cc6e5846d1542377a0dac17308c218d40118d431b9612c43f3402382e6118431a82050402019c9b488eb0142370c68f82611b1e37443168d6f004646ac16e8dc482e718d43f88dd70cf218d40b98d430fba35bc49c8dcb128a327468f891f005606d24a2c6351272372c4a28dc30c6a00c46f1937f0cb201bc6ed49458c6a05cc1358d42927318d40b98d43123e09ac31a87dd1ade18d40b98d43040a080c64e89388067040c019491f8c6a00c46f187f11bae0f8c6e18207154618d46f3488784d6096a3eec6350fe21f746eb48218b3e48d2349c0170d2623aa0b9c6350fe2375c1008205012a372c0338173002e347c6e8862d1ade008c25892728ffb00340038c0c8fe30f341e281790876025c31a86410c92167c2e384450206217c9a5896b104105ce31a8205040205cc606891f1b951f9e31a846708da375c97b8dde80631b7c1e6803107a60bca045c1ff040201b43f88190806707fc10087e680631b7c31a864f03fe080432483d7078a00c43fe808b1ade25140198d430a82221c03a8b7d01560a745cd48878c6a193c3248d8f0a82221a019c031128a25bc23086350ffa372c102820100ce02846c783bb11d609846e18d1f05ca00cc941496f88c218d46e582050402375c23384651a86377c05083b7267e0d524a2c7fd0c6a00c46e583f3109618d40458821a6e235ba045c7fd0c6a00c436f864f0ca6192404580711b1e1504410892d0fba1262496c2010406324c5de810716c5208631a80311b96022c230846708da375c6ef806b0cee49123fec6350062372c2908d8e811718d40188dcb1a86018c6c783bb1b860b9404587dd8c5a3742349c04518190eee00e8172811718d436f80311b1e193c32485411b9614844438063040a08041018b51028205cc050801d002e11846e18d1f006a2922018c635040a08044968d6f0062350c00f8063104202740458c0c806318d44968d6f0062144c3498ddb1b1e25141dd80a50b3e13fc4b58dbd0ffa1f724b5c1ff040225aa1ddc6351b1e24b46b786930776376a4a0c63504022e741a58dc4925b18d46c789410c6a24b46e2493199d609ac8f4492d928e1e44414927e9043007c1008205012a050411240318c6a363c0188dc510420b846b78da51a3e24c449682050402080c54381091531251e31a82050406008c49ccd1f02523742410c0310c6a1a4c6ed8d8f03fe08041018dc505c20eec4108109162e25bc5a7482184022e743fec6351b8a1ebc1a38dbc87771ff41e683c5001a0eec1a747fd8c6a3714170833d059a20843fe89470042007c6e18ceb1a8500c631a86931bb6363c1018887127235bc4a289f316a237144b9833d059a20a43c889470062006c68f497383fe301c1008b9f0c6a32344b7c1611b7a040c4b5c069031d251e1e683c5250a0d3a4a2c6351b1e25061708dc4927318d46c78887040a080c49881291a3e24b606c8d43003e0ba23f3c5c500da0642349c6351b1e1b7c327864909e2147c29d8693110e1f9c49644038822100a498c6351ba11f9e28f8635040a080406c8d43012a007c3f38dbd124f05049214887840a08041018ad3153e041c54546938c6a1a4c6e247e782be13c431a8641040a19241018dd70b9216cc4438af300622d9a349c6350c921b7c32784f10a76363c28f820503fe080c1708c0715a62d4434989271b861f9c9388035125b369468f49278c6a363c28f86490dbe193c278853b04060b845a88693040a2b4c0ff8c072406100c33487e7192d247e04a81408fcf161c19382e10a3e247c43b882b0f2a33e41668031070e05340e7c7e7039d247e2c3832709ea13dc300859f03a202943fa833d0faa0b340a68db71051246e31a8df71afe13e46e549158c6a00b46e84911a6820102478c06f1c6923ae1028201002e0272461d31704b921566d1819d1ab920c610281ff18ee30740558ade903708140ff820107fe2a4c40d8c4f00e62e5a40dc0ab015e30a2401c59f088a111c24f83fe8fe3171432c47cf83fe08041e683c500ca33c20b9c205040230340b9809c8f6b11846f447af80d20eea3d6c3e5274d18d631a810107a607fc1e2820302764d1409e47ab85ba200a3afc47f08010fee1fd850e8d9b090c8d746bf9b420b7470a46a58842100a349c1ff04022e7c603816302c2477a31ac6350cb318cc0ff8201079a0f1421c835100da063a31ac0ff0c671904564450788420832007c00f0885114e2358d00810711ac14b8d68801f081c0078649079a114c0dd87630ca6050410282010006025c921849b0cc201a411082250016))) (q (ReplayFast.packedGroup 6 0x28201fc0230402081404a862d040604a40e581870066004c946808b007e36246b18dab01b2051c547818d06922a22050d28d1c6900fe9468d308053004c32082050402194c069803f1cba130c6c180290f2a217c2228461028202846ae83ff05224c44717403f8282080c01182050252072c0c384390206004c320864904de361c22683cf007e357c00f80f5181900fe1018023040a04a46978013089a18d406c8a8d15061e242ae868f04d61e9c70e8403007d0f3e0c3864f0c8208140ff82010ca6080c3c08b0d151e2cec0398d5e84df080c01182050252072c3ca885f088e127c6d7802281a7061c21c81030046004c10281ff040601a44b5833d079e034c094844d019e09bc06640d3830e25ac19e8e5d02f2034a1e7c013079e05e468583011c5d0f3e0c38069079d0eee2588dae83eb11fc33b869c831316c4222417391f6089c47b40a5800a0fea04bc55d1b21003e011820707be198433c800e80ff0b845a640458d9e1a7a011c07f012e0114011815f02e601bc1a9407f812e022c0224023812e0114036802303fe080403f81910892102c20880970c5a008c0ff8201008a01b40c88449051a072c3da817280ff025c022803302e604dc0fa404580fe011404b8023079a0f141a7840b0892029203fc09700460114316817308c2104421581cb1bd1011604b802302e60114329864900fe127403387fd0d2630341dd800502e6025c1f1802308c2004c31a864f0c82368c6958e19004a06248e585130a3a398436c91a70a1a113c551856e80ff01fc10384411cd501fe6fd8e1902e6025c011848708c20814101807f047a05e46f4824319fe34aa03fcd5d004611849ce826b100a1ec442a807e8a07006461f4441812e19dc1f186610db618ca0c4c17300461184009814718a6399a04bc0970c92194c011849900ca1ebc0c443b78b624d9a0e5c503002505ce0b981958b3e072a0b9c01302e6355c0ca8d7f00c6008c1db8141181a005c69380252772127c723846108810ede0e581951afe05cc6ab8063004608140ff9358832b0edc0ca8e4b006637dc053891b069638aa1dbc0130052008c23091c31c8d05ce0ca8e4b1c861924329802300e212640198df70c5a05ca0cac6490ca6008c1db8071093215046bf83b70c92194c011807109320654009802909e2029419e87ad0cb238aa0b9c1731afd0ede327864103fe194c6ab853f0b921c540a083b7000a1afc3c08df6876f004c1028201248630346fb8063076d1afe6ab80130b921c540e08d7f00c614fc723802308c208140ff8017019e349c24f80250883470422045c98c92008c29f8e471aae13c4230864103fe08042e480651c561ebc0c7833d02821114606885b003a471435f82cc8f5f08141008005124d1c5627887ac8a7f355c29f84f10e2a1eb610081ff1702080c591864f0c92368429c810918651c5671580130a8235fc014853f014a0cf432cc791105233522a0c62d1c8514fe01184490a7e4ee46bf453f80460656224801300524a342a188751c8505ce0b9819d1b4105ce00980290f1e1f840e08169032a05ca281c0250052346a27fc5b72385110e2db84f887af01ac92343b7838235fa069c20503fe1e548fa885f0522111c24f80d286ab09ac8f4939c86a739840198dfa84df127c14891f0843b09849634193a71634720bcc02d002505ce01481c1256d05be3ca8b888063127c8f5402382f238ac0188e3b02de0f3432783d30c920bcc2a08d9b0a4224b4011808b0f9e38cc2338d52804700c432786490a820f341e982f31b3638ac71d8521125a0f141a88def03260d34011416f80620f341e28351014a0f4c00283b702e6040c28184ff05e608740b78e3b1aa637bc6cd8521069a008c65d416f802607fc101834904de2edc6d98d9305be05bc6418d9884df02942cf801303fe080c1a48bb705c20b747058d6b1c4e47843f1927a843b0f341e9817305e60f141a880a50a06004c0ff82031c56394c6d0834905c22eda0b9c3cd078a0d4432783d30c9214dc0fa82f3043a394c7258da10692147c0b9421d80de3a0c6d583490a4205ce1708c8c80630f341e2835107a60f5c018865908720edc0fa81731aca01bc6ab41738c92193c29c800b040a07fc9a6817304c2087403781371cc108760098d7f069200a49634173814a167c00981731afe0d24014878f10a2395a0b9c0a50b3e004c0378d89005246fc1a4878f119a1d240b9884f0e9a39f432b86a283eb23c47154031879a0f141a880a50b3e004c32081ff040219240188187031e022c3d780f5043a07d47158e3304de35ea0fac14103e909be23391bf0a7d07d61028201069207d46bf8d8708ce315c38a8ada83eb0d2400980a50b3e19040fa865300521e443c588151052232c42c825d04be48fc166874b04ca09bc148883b1006206c4188e770aba130a10ec1791aa506d6180923e82df004c052859f1082205440987e3238a05ba0c9c097002608141008e2b1aa637bc03380a10d26098410e8d22830f025c1e683c506a202942cf801302f237bc1a684f91af618b47174179a45a004a0b7c16f0f2105ce236827118ad00c6005844300221b643d64023840a080456e8075175d004e31a817308c2008c0088013076e350c0188dcb08ce01bc2368dd71bb6377c33b8186806318d40188de302e611840118005236e) (q (ReplayFast.packedGroup 6 0x270403c8a3c8f931f243fe8a1f02ca3d4c7a78af51ea11ff60088007001a042428e817b02ca3d42318c2072452001c02c87fd11ea240448288e911e60dac03c82430c611ff60038405249e081c91487dd0f921ff450f8933134e059401a8e908ffb042428e891704863a623eec07300ea26f23e4cf310b6e3c9a3d6c2071bba1eb42fb85fb0eae1ff23d6c37904261974103877d8dfa0cd417746f98cb61af2377c65b040e1be414442138cb6081c2f885f30efa1bbc038821305120de437cc69d05820a12377c6ef0bd21f242fa85f30be2196c0068b8505a2081c3d68ddd0d461be4130938906f20f04189833106660ca4401895f0fba259240dc02f0299200e36f85d3100620bc53b877906a2284c4d78a6b03f2174c008800d040e065c515881b24520d841c381ab047e4882417c6df0ba60dbc3aa88d511b248ec57381ab02be0d3c40d81a314d1206e1038165243e28044cf822d2355200e0088007001a24dc49f836f0eaa236457381ab02be05941a7817a8ddf17d42f882070cf61bbc3fec6a905111fc61a8817a8fcf090c4cf47dd8e860d444a947ad8bea17c43d686a9800e0034103809d0d52028a3d6c5e90f9217d432d800d170a144c3d647c98022081c94582f48efb191431c820704ee0bd2109c77d0bea252c2f889bd00ea23d437785e9138a196c2f986a3000e003405180110426119c21e89bf1cfe26cc14b8fe1018225b40c8816321bd084e103865b001a2e142f985f10d461bbc3be89bd0f6a144c168916d042620143e4884907e20bd432d85f30be21a8c0068b850dde17d43be894b13960dbc28982d10ba61b7c37c875520b2272446a81110b0648ec98946ef8bea1df44a585f1137a196c003800d014617a45c282d10022081c17a86f90dde14bc3ee846d08d6410c888819d15c2436c19e81968fbb081c3f387dd1eb91f9e4e284650b623dca3eecaeb1ed11df6103877d05e91f3e7018f5a8f7b081c13587b5a22a119c89247ad85a200440068f851f163db45c58cc71ea63d0c0c881db032e1dfe1b883508efb196c2f985f10d46001c00685f5014617a45c2851305a2174c00886df0a5e1dfc3be835b06e2065c3d687b5148a29ac515807902ca3d4a3dac2070eaa2364573871500f228fc3d7c26b24511eb64af89650f031d0c4a9477d8efe1be436f85f30bea174c10382ef06661df44b28963121e0db43aa88d52476068a3bec20705de0ca4198877f0a5e1b7c32d85f30be21a8c003800d0bea028c2f48b850a260b442e9836b0f021d5446c8ae70e2a01e43be8a3e8f0326bc1178a128eff1be437786df0be617c4003800d0bea028c2e982070ee60dac3bf8a4514ee01e43c0837105de0f041898333069e24fc0af858726a11e062f485f314d617c4522852f0bea196c0068b850022065c515924f02ca11947a7477f8be217a43418a3f0efa0dc43a18a1a8efb081c17783c10e860d4450d41a1840e06823b9c9650d06256238acf851f163db45c581aa8ddf191431c865d000e09dc20285f70df91afe806830120790c96192872881d30acc07446b387960f4417946938e2e1b02347c875271a185c0944023827a050c2ca80228cb3076409e465383220dd41a8464fa50e1bbc2af8b870c2e17249c685bb025119262fd838324d5190631a8ee91dde0b8475b46358c6a3bec1728eb88c6b0b7c16e8ec08c6710b4200462d8c3a100426d84408b93143461a85108a831d5c381453f8db214c4007453387c2005c1038503049a04b48fb848c897b1004245804e891b10ac02e444f8692434205bc02b052e02da0bfc17f02f6214c514417f889a05fc12a88531391113648e885313c5003e286800f1c6d022600780888883003c7044121801e048221cc00f232d0ffe0078fee87f7003c5e543dd801e49521e9c00f1fb50f3e0078d08879b003c64843c5801e12321acc00f09790d4e0078ace8617003c650427b801e255213cc00f04f509de007853284df003c7344205801e09da101c00f04f10806007932a83ff003c6c641cb801e34e20cac00f105d013e007804e831b003c3bf4187801e1df20bcc00f0ee50506007927c8253003c1ee40f5801e0d62069c51b2425028603586b2812b008411092ed0d3219ba045c06b0f7901fe03481e125c100fe00b9258806707645a18029827a008e196815c80271184636400f832a05e401480330f2a38bc43b8023005200cc6d1808b001e0b4416e8e19028231a2007c02902f200cc01f8da30a86025403f8e610a3e399c0098e6b0dae0f4c0ff83cd040634145d8800f05dd01fe6d181870046004c31a83d303fe0f341e282030206143485586db1cce0bcc185807e807f00a40bc80331b461e3c3e3803f0a86061c0118c6309ee399c73081032155025601481790066368c3c787c7007e008c2898c6309ee399c2988e60811700a4019818702be0d4c27b80290066004c6d18cc7005200cc0c3815f06a639ac28f8e670dae008c28982d105ba1c0c70c8c6908aa31c201fc02902f200cc0c3815f0026046c717803f06a61e54682887709ee042c6d1403f805205e401980131c5e046c0118e5d0f2a1e446d1887710be20a40a38cf91a56399c00d920f004610148db851309ee3982019c0230a863642014c179030e057c0148033251a0d4a019c029007e008c102862d040604a40e581870066) (ReplayFast.packedGroup 6 0x40e428785bb05ee0d5c51586e713d50c3e003848f080908b613c8257016a197438186430ba60b7c4fe894f13361ddc1b786e1047e090412189fb045a27a42e792190e1a27d44ff85750c160c3c16f8c37193609ac2a481ad0fde220a187c1f9016a190c2e981a90a4e2b9c49083bd0d220e644ba422d848208fc0fc836f0eee0bfc11683bd15ce2b940d4427984ae02d432e87030c860b944fe894f133627cc37081090a3e14844fd8921177e169c19d8da50e7a31ac89d917304f208bc65842798c8618e432d826104d61a8c1e28f7284af02d412b82791336252408689a684f302d411f824104f20c3c4fe810d14b50c3e0fc80b50c86174c3bb836f0eaa233c46b88db10fa4ae45ea830f05ba0bfc4f989e9021224843e08691176627d44ba81150c1a15d42a4430f8cba1c0c8ad86cf0d8e27e40868a5684f3090c05a80110cba1c0c32d894f12b60b7431a915b1b4a44fc28e91570f86201a12bc0b5000e197438186430c7200341038db120ca40f46da80c5047e09041218ec104ae253c4b2895b04160b5c187894b11b62f541c28295067e25344a981c9056a0dcc14283c52585095e05a865d0e06090c7608241047e36d481e90651b62174c103825713fa296c10582d713961eb40d487e915ce1f541de87db070a0bfc14a833f127e284c4f28a2b065a0ad41b9827905091eb60af834714560dcc1a7921d073a284c11389e484af36d46d886fb018e0dbc1a3826b0eaa236c5ea829504ae20543c8802d20a6403483485ab88560832062c207135e252406280c702be0d1c038826b133e265c1b9834f07860a122b5c5e906db004400683731c9d084e3a189ea833f0dcc37740c5935e1bec4a440b5818a0d340cf85eb042602d4062874314aa246c4af836d001a004446a81970f5a19743e18ddd0dbe081c227856b0cf6123c37d851d04d642f22b5c07110a9031648d819f0bd61eb446a836d016a03142b58071001a00440cb865d0f86288c4a9807311fa16ac3d7848310ab09c442a47af840e1eba2d5ca230022001c006865b0b6e16d40ce81631aee3a24060845f20ad15ae53687431459031605a891b033e17ac46a87410e7e288a05ac91b033e17ac46a80b5145629ac062874514f1031605a821314b6067c2f58a6b001a004448d88d5032e19743e18a2b12ca059422784f314c6377437e83350c72081c38580c50ee10db600680111236067c2f588d5032e1eb432e87c3016a084c6ee86fd0c8618e42e9836d12ca296c5158a6b06d605940d5844f0fca16ac27987452582298c53c870b0ad61dc42ec8115070a074c4ca436d9236067c2f588d5042624b41b68a1f0e862952496c91b033e17ac46a88eb92a60e2e3a1895e86db1eb41b6819f0bd6197405a82131bba1bf419a86390ba6081c47582ef077e24b43a18741131a29b41c581610ee206ac385870d0fca297450692c10c1a047c0e9492d840e197405a82131bba1bf419a88eb05de0efc3d6836d1236067c2f588d50c72174c51189790e7e181c0b18a2d03561dc43f2870b0e1a21f45108a0109e6047c2ba854691d7067c2f580b50426377449687430e8223ac536492d9236067c2f588d5016a084c6ee8a230e7e28b4475cac30bb11eb60cf85eb123602d43d688eb13952356008800d11a923ae008800d0efa26e446ac3711c9d1df63a189c4833f246c05a87ad04260b443228007001a196c20285fd01461a8c3be819f137a272c4a589b9125a01d447a88d50cfa271c16388ea91ab23542338349229e0d342de90d2926f44f4233914e925b1eb405a819f12361df44dc8213137a196c3518007001a028c2fe8405119a23c42de83491c3523c61a683491e95067e3be865b0f5a02d43518007001a246c05182130bfa10140cf8965148a28ac03c88cd124e16f41a688f0924f081c136891f9eb211947ae48f1840e1f247a4419f8efa196c3d680b50d46001c006891b0146081c0cf8a1b11e223341a4826b221523c63be819f1236001c00687ad014609c450d820711e1067e2e98ddd0dbe1a0c1688213016a246c003800d0f5a028c32d86a30bfa167c3be891f0ece1014493895300f23db40cf82cc924f23343de85bd069a215248fc36d123e06fc49386830eaa2364573892d12ce28b403c88cc925b1a0c1b6874112a601e40d58f6d196a0b3248fc91f124f286c3a08a46923f0044006818f06da1a0c42a8755119e4b0448f89670e82254a48fc079119a3db45168979186e184c1cc8eb503ad1df61b880b50426081c32e877d1bb9246e32e80b50426377437e8335122b081c97848f184da0d247ab48eb937a081c03a846d08d623d407c83d722722bac88848d5869244f2466c3491ed9215610387c92189214e0b2882f0a36113a428ca5b0e86287a418ca2b14521b8450f482f82ca0d2486a4803a1e616c487c40b5840e0bd42f685f7042617ec1be87ad0c8a081c37b8757016a0bba3fec95b07d225623e4c26b04da3d4a3d1c057249502d6003800d0146196c22e84050cba004428783c107a20c4c198833306520d440cb80b5138a24dc52a8a3f12be042403c8f311e6618c62328f2c816b001c00680a3016a252c4b18949121e25444a9877905520e1c1afc35f106902d60038405249e18c407e802f0f921ff44018a43125602d450d81650f45200e03c846708da246408490588ffb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174c36f852f0eaa23645738714818f0104062865b018e17c42f486a306da02d40718041018a031c2f4820f93ee084c4fe40c78082031405a80e300ea197432d8703061e27cc1a280c7041e201c05a865d00221f0c2f58483033d031e05a89f313fa190c31c865b00e20f1434e87570cca031a1a2c0b501c627cc02080c513fa01d432d869f136a0d14332826b018f24844fd81090dc2031a107c207057a083a1a2c0b501c601d41fa89ed0c860cdc0ae805111f2135c01789f3008203144fe836f0ba6196c34f89b50cca09ac13189fb01d61b845af87ba84af081c107c3730509067e4fb8011001a27ac0cb8853249d038e02080c500ea02d432186390cba0044006865b040e038c0cf869d0d3e17c42f583c509060af4142870306e60d140cb838a833f001c00880b50082031403a86450c721974006865b040e083c3638b850be217a437f82770672095c051809d04c20af4143924b06e603b40cb819f05ba222c7ec425784ae0b7482390591e6609ac233871e8eaf0cdc003800d0146027415e805124950d1632186390cba0044006865b040e1a7434f85f10f8617ac1e28483057a0a141b9819706ae13f45158a1f14461b9c40142579eda09ac49b871e81c701040628075016a197433286ff0d9e1b1a020c075016a174c4a7804104ae2594332866712c6255c2c180e284af01d402082570022001c00685ed0bee1a5c051894b04d60cfc0cb88f112a5095e05a894f0ba61994333896312ae160c07189650eb61d6436340e3864220fc37192ac808301d432186390cb6081c020896501c61a7434f85eb078a0af44af828506e61e02071c0b5129e01044b2836912c201d42e9800d0cb6083c5c285f10bd22564071895f09a20f2c1e4924b0fb21b1445092af0eaa1d0c16f8953126e0dcc0d2420f8cba1c0c36340e3816a253c02089650cba1b1c38185e9067e095a020c0b5129e01d432e8011000e003432d85ed0be617dc287845d12be256c20280410d8e1d6419f8197249e067c16e851d22a9010600385f30bee101405a80110bda257c32d800d08ba1974287894f047a081c3ad87570d420cfc13082bd032e0a14927809d0ffa083c06b89570ffe01543d38641004e010203ac0b50cba0044003820700ea17b42f985f70a1e1014062894f12b625244ac820b063a252c1c0833f12a60d7411f83450d2e25843bd883701c623b495c82bf0f0a0a1c3ab8d9e8d2f0e0410386970ddf0b0414340e389a21b22062c0c501c509068238cc320bd03162f680c5002217b4006819704811b1e36382dd1a051b1e81d82df20c9090600385f30bee101432d800d0bda117432e80110a1e09043ab838b06ae13f450f8a231006405428d901a89fb0d5c51185b70b6a415a1c5c2dd05ca04348a890d50b6e2952120c19f05ba0434869822d869a287a0cfd01d20b216dc1ab8a2281c7001c2f985f7080a02d4008865b001a17b422e865d0a1e27cc4fb80e3032e27ac0b2924f089e214c28e87572039038e2f680c586ee0cfa03ac0b50ba60044003800d0cb608b45c285f10bd201d419e80c513fa253c4cd89ef13ee0dbc11f824305ee0cfc0af819106e606fc35180a3136a09ac7c281ab087a1fac05b89f10f3a038c79180c111f1031603a822d0bd217c432d800d170a031411f82410416067c35189cb129626f44e281f9071627144e5873f13990e2e1b487770ba60e2c4e386ad0d5626cc4df8297052a180c263843d17aa21b4250438b86d21344363920511420a5495789b30eaa1adc16f89bf087a453a0cfc007001a081c1b986ef013a0afc143865b100d0316062819f06da069219fc011001a393a0d2c007001a196c35180a31ed9067e038826b033e265a03ac22d0bd201d44d7899f0e8626aa062c2dd05be031203ac00d0bd2196c2f880b5000e01d435180a3034a082c4e5877d137106964f589b504d6233203ac241047e17a405a85d30f5a01d44fe894f13d60dbc3d7833f071501d63d685f10bd208fc12081a5001a00440cb863909fa28ac4a98a2314360da403a82df2026254c0088007001a058c6bb81f10f8208ac4e947c1800e003432d8207017e0274403828880eb07e43bb86450ba60044003800d0eaa031c37d88db00e201d40b18bd511fa35dc14a88d1017e274a27ec5e90ba60d741a4838b801a00440cb834509fa0e2c3d7c77703f24944903834d035113f64b28a6b03f2059427e8df124411eb62f885e9047e09040d2800d0022065c32d8b85016a1eb44fe8965145629ac16e82e502ca433c41785b10a5e43423d6c5e90be202d42e9825703f20dbc3d689eb0e8627da3d6c777048208fc1728755119e235c46d886925722f5414a83451446286c4e981c9014e1b1c51386af143a180c13cc4c7087a128212bc5e911d506961c283bf0dde01c40d2825711d61ddc05a85d303f20dbc92892af240e1d540d582e5069a27aa12bc00d0022065c05a85d313fa25945158a6b06ce0b740fc81651be248840d541a5801a00440cb80b504ae27f44b28a2b14d60d9c0b281a5069237c212bc89111d508b605a85d30cb6095c13c822d14b6256c4d389f3047e090410582df138240ec3d6885114aa17ac40347ad83f20dbc3bb83730d22057c0d48ae7077a0e141a84691a43a0d3c504839d044e276a116c27904ae02d4008865d045a40ec18790330a36) (ReplayFast.packedGroup 6 0x1c0c109905b08be222c25c8b8c8427066c16e865d0022038c3e185f7016a17c438182df0bf241842f58461008209b433d82070426124414485b11389084e13682dd05be00440069049191e06948298197236633ca071c04104da066c16e82df0cf602d432e8007045a026c0718213080a1c0c82484650482167c1a491ba848301040cd82df0cba19ec04d80b50e06001c20282dd2092119400885fd0a1e28fc0d890610b660692109c0e3008219ec116809b000e003410385130bd217d4051809d057e0a1c1b98213001a00442fa85e9032e10ec0cd82dd048214d429784fd2029090600680110bea17a40cb843b03360b7416f82410a5a13f40d2424186224382071c0410cf608b40cd82dd05be001c006865b040e09042fa8b850146027415f828706e6038c00680110bea17a40cb865b170a14bc27e90188483010433d822d0136066c16e82df016a197432d870320b61a9c2de8c8f034908b6020826d03360b7416f867b016a1974003820705121c7c12089cb0cfa271c171822d080a1c0c79a846d209108b6103867b051217d44a5865b001a2e1438f8f310fba23d42d787d904590b8e10380410cf60a24136871f03360b7412089cb0cfa271c16f80b505c611941e285e9138a10f44df873f0d5627321e2c65d000e10143818f7684830104003800d0cb617b42f9845d080a08b41718630845b3cc423690428337010433d800d0cb6081c0cd8241045a17dc2f685f30bf6026c22e8289206e09b411f42418336010433d80b50cba081c12085f70be21c0c4f9826d136a0a242428491227240dc29091508483010433d80b5040e090404d828904da26d2120c0b513de010433d865d000e003410389fd0cfa1a0c4fc89b505820a2414383c906fe0dcc4a7809d041e17a4632870313e609043a7903c8483081c020867b016a26d41448643021224840ae80ed00a627b41f4888b1fa1066e0cd80410cf602d432d820704da26d412084610bd617dc107833d06e6485c143849f056a0e2e16086bc8483081c33d8289016a197400389ef013611944fe867d13f20b041438373041e17a463287030e9e44fa0cdc0410cf6001c120819b05c609b438f9267080a14d47b7834585ca3caa171c67b04e611ac38f419b8482010433d8011000e0034103809b03360b8c17285130bd217d4051809d057e0a1c1b98197068a14d4188821321950d160d283118b6e0c4204dc007001a081c2fd80a3013a0e0404d42e38482001c2028041016a1974008819b0e060b9489f8465147a1474086915712b217bc2874241808219ec05a85d30cba004410384610f8617dc2fc85f103361c0c17182e522ae09b4445823f051201c40488491227e147457792e9120a036c4ad423f938204344a5422d83360b94020867b016a190c31c865d0022081c11685f10f861c0c8ab915104da11f41a9913f05123e1a116c19b05ca010433d80b50c8a18e432e8011000e003432d8207047e090404e80a3057e0a1c1b9822d0e0609dc29788010bd245340cb90cf0b6a0c461a68a22845b0b94006865b22a22e148f3845d227e16e42de9157034a14741164241816a197432d85f50bde1c0c3539150847f066c17280410cf602d432286390cba003432d823f0e0609dc297880122723da4136846d0e3d08fe020867b000e003432d91511ede09b45c2871f080a11b489f419b816a19740cd8703008240f4136874f016a1974381903d0cf600441038a5b13960a2467490330a3640e43e1850f148a16e4232903683370104006865b0a262e142f885e9206e084c819852d033640e43a785b114d5084e1368465245e291451f88450e860c420cdc6450c7209dc81e40c7813a026e15f828680eb02d432e8540808302d42e9865d0022001c006865b040e01040cd85f50bf217bc2fd8703080a143c22e80750d3a1a8c1608261013601c404681b1018e27cc4fb8213047e090428e905b0b66407a120d16f0b66438211fd157199643e2109c0410bf202d42e9819b0bea17bc2fd865d0e06196c03a86a304c2081c34e82c1013601c404681b1018e27bc47c84d313e627f437089fb0cca266c11f824301d61eec430862b0cc627b2063c65b001a117432e80110a1e001c20280c705ca0b7c81c9033206e404c2d9851b14a9031e32d800d08ba1974008850f01c60694063915705ba4182063c5b3018d069680f82dd21a9038e82d82dd22a1031e5358a55147e24241b4875509a6235c43284750a3a40f480f8c89068e031640a87e302d901d6020865d0bea02d42fd87030d8e01042fc85ef0cba17d4008850f000e101405a85fb0e0627cc03a82411986316203ad17322ee147c8234041816a001c006820700ea010406280e3018e06944f98213057a0a241438ce907920dcc925820f0bd627bc04e875700aa24844f6810907d2411a109c0b501c606944f980110cba01040628703018e27f403a89b504d6084c3e1834523363e44832851d19d245da1a2c9f3000e1b844fd8669249a0904290851f22e5084e003800d080a028c7ba8f910a423cca0d2c0c70082031405a80e313fa0dbc03a823d0ba6001c006865b170a17c42f489ef13ee083c19e836d136a028c1358263042606947c88f85087a27c41a287eb257216c439f8f8b13fe14b47ba86ab08c61b244fc4345835a2ddc94842138cb600345c2851306de)) (q (ReplayFast.packedGroup 6 0x9ca0d5c01100ea17a404d928b001a17d40cb819b0082081c85d90c705c24042071c5d9075a15840f740b580ea17d42b5409b8cb6003403a8b850bea17a40208011032e038c1b68a2280eb010432e8011000e003432d8207016a17dc2f685fb080a11742878075041e295404d89c10702067e008800d040e067a04dc0b50bee081c0208007080a00442fd865d0bda143c03a820f147a256c006826100f2028c17140758cba004405a85ed0a1e196c00685f708ba17ec020820700ea1d6404d833f0512065c914895f147e2714511807911e102d60cd8041016a19741038703036209d481781ab050608fc149820f19d20c3c14442938336081c05a801103621974381804104ea40bc0d5810d0a1e16ec17b836d12a50a0e0d58275016a004432e87030082196c1038261050644c4351830f0f86083a141c19b040e02d400881b10cba1c0c0208275205e06ac08682710ee63d8c3e18ce9041d06ae02082070cba02d438182750022296c0d58283226209c43418f63147a17ac3e1848514aa44b42d89126850706ac1308293040e02d400881b10cba1c0c020827512b64434322800d0cb61a8c2f587c3092a120c52a912d1ec6449c07185b300e60cf4863890511be064416380f903b2421a0d5c2930336081c05a81b10cba1c0c0208275205e256c083893314b6443416c85d313820ab48988755061e1a6446c91170bfa28f457381ab1ec6067423390c70b7a449a0d5c95b00e20a0c3ab81ab134e057c1a38691143d0ab64e082930d86066c10380b5000e06c432e8703008209d4817895b020e24cc321800d0cf60a2423a888b19d20f247e6911702ba4ba40768ce48527066c10380b5002206c432e8703008209d4817895b14b6443416c85d314ae0a4c4e082ad0cf619f4144888b147a01c467487c3090a024488b912d224e241457780da855b010432e80b50e0609d452d8a5705262704103910d002206c4817819b05a60b647148e250ba6196c89887550d3a120c46d85eb0f86125452a80e3067a095c5eb829f18c10a4e32d820704c219fc34f913084eb02d40d8865d0e06066c02085d3040e0fd4160807119d2083c52d895b06d20a4c2fe82bf090a038c1de815f03561fac40e833f06e6270423e8a570cfe0ab413a447d8c86197405a8703040e01041fa81b1058233a4107819b14b61b8c52c8293057e17f424280e3067e0f241b989c106d2174c4ad8071077a057c0d587e91016199433189a7145e0c741548245005e00ec0ae893288eb081c37743bd80820fd40d8819b05260afc16085fd090a081c9144293816a081c02083f50cba1c0c1608ce9041e0a4c50f836d040e01041fa80b50cba1c0c1608ce9041e0a4c50f85eb147a16f41de8349040e441c885846522050ef60cd820700820fd405a865d0e060b04674820f14b60a4c50f85eb0b3e1b8c52c865b0d3a19941a489a7221213dc5ff88768527001c00683f5058206c42f580a3016a081c020865d0e0633a4107819b14b61b8c52c895b03f20da43bb80710ba6196c1b980c70d3a19944d3831d0d22057c0d5835115ce0e141ce83bd0526276a1fac19b00821974008850f0b760bdc1b68a2b0dce287a1b6c20702450b0605a80070cba1c0c020865b040e0db42f58c65041e201c160436d816a06c432e87030336010410385fd08c20afc1b682c10906123c1fa902b0b6240a21fac19b0082081c1709109220e440c701910485830b040cd8041040e0a244e0824104e20f16170910a86db066c02082070dce083c4b2848f021a0a2412089ca857f29ac3738a548363197405a87030336010400382070bf210140d89103222e0b8481241b18cba00442f7850f000e17e420280b50e06010410382bf041e28f452a846703620b8e1608f628363196c00685ef0bf211740208207036248a2160c19b0082081c79482e11ead0afe32d800d0bde17e422e865d016a1c0c139c19b0082081c109d107224e0b84814419b8336010405a865d0022001c006865b040e17dc2f685f30bf6101422e89f70a1e27cc1078759033f48a419f81968337010405a865d0022001c103819b0e0627cc0cf85f90bde1014287820e833f066c109819e848340b41388f28842702d400889f30cba1c0c4fe8041040e0bdc109850f0bfa0cfc10783c9091e02d44a789f30082081c1208921021240bc3a7902c8483190c6d2815c84270104003820718ca16ec107419f816a001c0cd89f30cba1c0c020820713d6067c632820f0b76048a107d3a1222644b4290902a833f02d4107419b816a17a410780b50bea17c42f489fd0cb6066c1b686a2833702d42fa894f0be227bc0208007001a081c06389b501461a0c03c8f60818f001c006820705120dcc06340e38022003410381972451010605a8007001a081c020867b0336038c13689b50512067c2f885f5013a0afc120419f840e010433d80e3016a084c13689b5051201c44fe85d30cba004438189f319d209cc4f785eb0f8617e40488485129e23e41b7819f06e60a1c1e182b505820d3c4e789f902be0a5c06d4273840e010433d80e3016a084c13689b513fa066c33e89f9058209061438373045b0d244f5421381c6010433d80b5000e003432d82070bee17b42f9809b13de11742028289136a09cc49340e383360b7416f8041016a1974006865b04da038c2f585f70be2) (q (ReplayFast.packedGroup 6 0x273a38fc00d0cb60714930871f09d613a406786b90e66176238fc3390beb1b4433741c58cb61b4435e40e78e6e0ce419a832f0676266c39985f50e3e039c19c871f0e661cdc2fa81c50676245c19a899b065e0104008820702521df433187570f0b196c3c0c61f0d711df6003820700be190238fc5f5066a0ce44cd8737065e0cec3b9871e8beb071419a833913361cdc003832f067616342cb805f0be91dce26e875b89be19ba3acd0ad21020b7c84745f5922e0044103813f0bea168e7638ec905be3b520e2c733038911a632d86b8838b0ce419d89170b461bbc39d833513360cbc39b80e781ce18f448b81fb133a004432d83c90782482436886bd0ade26b48d0926102761dec27581d911e60d3c15992df133e4ae40e240e7934a131448b81fb0cb626a4304857b0da21af44d691a124c21dec27584e3014e23cc4d182b325be227c454886907ee223c250846901cd168e19a833913360cec48b832f0e6e004410387330b461d5e09f85f50e29168e39d873706720cec197833513361c7c02081290bfe245c4ce865b0c42187c30a8969136226ac08b83910b4626843aac6630d71168e3ba8969134a00bc0fd84110b0a00dc264866f11e622e405381d70fee4b0443588390b46128238fc041025219740a08c85122e010400882070252189430e813b0be61c5684b908905be42e2377c4e109ba23cc353c03713411a8e4d189ad11e6001c006865b013e265c35080770d023a6a34cc03912511a4650689f70592288a33fc035007623fa329cecf06223b1231cc5810b0a28ba318d2610d7917f6180900e8bf7267401d8a028beb267408d89a88be717cc5058117131517ce08c811b12ed174e085810712b516f60088007001a248c490892b126624d4489817b121e17741398391023e0d840b093528b67284c4fe893f14d6265451589650bb60e4408b836102c2041c9a945af818649822a0c207133a125497a8a0c8a5f245c113891c892b26dc0468950833f252c4a7894912be082c0cf436b86c20dac1b38c5086431b941908726890b081c17741e983d213040f486170c4a18742428495002214bc2a081430ad70a4c20690a68a830044186813d05a60cb4184839b0692274a24ac011092a425c269c143027a0e6c971448583d218f4020863b0282185c242852f09a612ec8a5452f852e12ec7f54485898207a632e801103d2121443a852f0a82186c0f381e10a220c342b58301141a43b42d991888ad707a42a081e7090a21d48534541890a21d40f4800d01aa0b4c853800d03d20354148852f06024cba297c48509fb21d48a5448583d2003430a86210c3e0354148848509a6124424ac011001a066424a44d3822a0c341808a0d142a1d145e94485801a07a431080d50c42185424284918022003417b839d0ca512163108615002200340cc84d283d30044006865b03d21854310861f090a1ae415d81b9053a0e740cc849109a70c44876856520f51246008800d0332124424ac31121ad1246180848f941a28543a28a00890b07a430f83f58cb61b020f4c65d0022196c43a8feb052e07a436086190a220fd44ef41e990ea452c31d926103d20c3485383011416121430d89770232056449144858cba00442888a0d07eb16c48c441e98cb60fd431381e908fb29ec35c4427884e04a2171c65d00220b8a1fac0110cb60ef609e82d302861b0419683a706110c3e15b829c85c716442c5850c85ab12ac09442d3802204f4972814285270a4c85342ad8cba004428686150a1d0a4e1498041055a42d415f82c1884a04a215fc65d0022155c43a86170a210ab6156802708563b5a156c42121421e54617900e8527109c853428384d64ad213ac037006a27b4334899a84e70434085890e847f138404e421394ee296c37289fc83f3197410382f506663a120d8c011000e003451181631aed06ae2718fc08337166419b8eb281770af492540b5817607c204dc011001a078406a818f073a01d61bb83508083001c006865b040e010403a85f10be617d45c2809b016a028c351819b036229144e580791ec206ac48f419b8cb601d42f985f1013602d43518007001a17d40518b8503360104103895912961dcc8858f610f6a14d411f41b183f206c432d80750be617c404d80b50d46066c02082070426099e885823fa2620b848164213813602d432d800d00ea2e142f8819b0082081c13889bd08d6084a0fcc1b10cb601d42f985f1013602d43518041040e14d40fc823f221507e603a8207036214d436f819b06d2196c2f985f1013602d43518007001a17d40518b850082174c11f87b50eaa1c7c46d8265205a081c32d80750be617c404d80b50d4601040d881f903360da43bb85f50bd2004400682d3020e0674862892b03222f5432d80750be617c404d80b50d460cf4020820711be421409782ff140908fe04d80b50cb6003403a8b850be201041038271137a11b423591108363196c03a85f30be2026c05a86a3000e00342fa80a3170a144c02082071eba3d840d58f59123e06c47b1852f0f9e3d7a0d8c041040e001c00680750be217d404d80b50146196c2f986a31ec22e140d5891f0e3e099c7ab833d03360b8416a8891052a0bfc5e941ab800e003403a85f10bea026c05a80a30082081c29a82e2813701d42f4809b03560c4400880750bd24a2c32d800d170a) (ReplayFast.packedGroup 6 0x4e34574812890a7138442949278ace4c8248fc1c11849246e30a85cc92130f8c60948eb88ca16c406948db8c9648c246cc61b11ae172c18a806b019617ac22d42b5856a0a1c97d828491af186c97548d1800a233e2ae8511115b1434450c875271a185c2f4827d0251227e16e91570a3a44fa401c5990b2a192c321924d09311c1e029880286cf041c1b38707257e06a2448c61709b604a240cc5970e790ece00d8afd1b4a206414685890be218741d98128910b164c62f487f89020f5a165c2cb199e4cd243cc3bf07960a72345c46d04e21a2a436c1051a31100e0108c6904420b4411e93351bfa144c20148558db6143c28685b90a9a04a2429c0c31751214615b925f04a520fe23f909a906f21fc470482f80720c0c38e481d83220e7c0cb480d8d7a1fac35c480b901642bc2af9182901715742b090a287ff0ffc287480781e2033a322c617098619142e3480385723a3233fc3ad0cfd200609781f28c5f04242f08879035118a605583950c5218bc69645b3899216ca3ffc0c10ba11ff630980b30f41128e19b8252838f132c0e391fd09451fc61c8861103ad1fbe36c8e3e8fd70eac3b847e985ba0b8486347db8d3a4e1c35047cfa1d22e3c86647c98006101219cd1d926de0ce46ba8d908f83162c09447af86ee03d22d4c6190b8d03a696f85a901d11eb619c80f48f0b15f41f49236885f10bc926477d8e6204a23b9c59b0cd51d962f6877118321d723acc3c70eb91d5e39a81288ea71cc43b8473b8dea1cf239bc7c91e9209c4862471f822e0c640a6457f8afe0c82365c4f30c021d4a19dc33b0b3648521cfc39f03e51a66097867f8c4e07ba318c5f10b7b138c09445b38c12128a2d7c70b1ae903a626c80e88b47168c88e82711eb5168e136826b1ef914de2c781288a5f1b6c2ac851089ef0dc41ce80f486d747148ed88c9059a13dc3738748865f1b3c9674195985a1bcc0bc875e81cf19e4240819480730ce4197833b01ce00e41b5863d0c4a188c30e834f0a5e168c49185fb0cc614da2d1c65d0e42168c2f98913023e24d22d1c2070486422229bc02f0cb60f44491803511f6326407d452f86d61cdc19780390c46197430e872106760d3c31280070cb60ce419a852f00b2017c2d78d4a8a5f0914103892313d217cc2d144958b2e1374094436b8072010419c873b0ee604a21b4c67f0d3223a20b9c65b0ed61ae201cc0390e3e1cdc0208007040e0ce419a832f06761cec3998129069e05cc331805f035b09140cfc64113d105ce19d832f0e3e010439d8129069e05cc399803901ce1cdc19c8335033e06b4122c3691dad06b61e8871f02e60cec197833506721cdc07380390e761ccc0cf80fb01fa010409483130792248c4f48a07141e06b405f87ac833f46840208129069e17fc32e8011001a196c103831307920f441e084330d7a1ae4930861f0c32189c05380ed0a22117c3b08351050a14dc24c819924d6067c2de85b306d617cc3bb8495048a27a45068a050eb210f4503449585620aa44e342458efa22144c841ad840e27a450789d10562071c45488ab15ce2034122820b136e0a140488071092a28141b381070bca06b20dec011000e00340de434f802204ec310813e82e70cec003833900b21c7c020873b02521ccc01c865d0022003432d832f07920f040b980cf0c42079c0f0861b10ea0d3c22f85110ca60da40248a0c86d30c0477e417381ce0cbc9308173065e039c930836906760ce4003805900721cdc10383350a5e27a44e880af1d5e3a8416f8ea28a5f081c320875686d3281c11389d884eb14bc49140398e3e039c020833b0e7604a41b4827511d200e449486630c62003432d80cf0c4e1ae2318c65b0c6109d638f80410e7604a41b4827501ce1cdc32d832f067619fc39986630f0200d447d8011040e04fc3658906870f158c43a436987a21c7c01780fb04ea039c0088007001a0ce4197833b06260f241e0876506d2248c49784cb0f5e244c0fb87f105620e1c2a0c35d24090da61e8871f005e03ec3b286c30f0a039c15880fd04ea1cdc020865d0022003432d820706720cbc18983c9078207ec3d6862703c2186c05f834f08be14443b083690a821f0452e883b14d91f0612192288a8301c450a89d1142615041cb810711211eb6361878501ce0ac43bd85ff014e01c439b80410cba0044006865b06720cbc18983c907821ae430c876106a2117c288819906d21df45038a0b12ee28342a084cb0af622b23bec1fb0ef60044003800d110a26146bb84cb070e48121b4c35d06d228aa3b2c3d10e3e00bc07d827501ce1cdc020820706720cbc19d831307921df4491892f12761eb44a1877507261ebc48981f70d9e1d94143893f12320da415488330f6b237490647af817e14ba3bec73307a21c7c01780fb04ea039c39b8339065e0cec0fd803b0efa198c2fd87af0236045c518862112f91ebe3d68a3b07261dd42ff87af044e27523d7c0a700820044003800d040e0c4c1e483d1017e1b3c4bf8765050e075c51c89bb25820da415488328f5b003431386ad01a91df60088207141e1e1409f8a5f0d97046c38a4275805e1c7c0738041066a0cbc19d83d1124209d401d88f913da03ec2cb81290d96198c4fc46cb8bfe27c449089e90cb61b0c15884cb0f0a27d408d86bd014e02fc4ba86cb07224b240eb4757844e)))) (q (q (ReplayFast.packedGroup 6 0x2c464da891902162702586c1f703f6244a4c3c98704261b844fd4b0b807235d224bc449092d0c3e1ce830e9613143c8eb4aad8eee1de453b4aa58d06099a3ddc2070f75261e3738212841726dc10589e8913f001c02e8aa501e303c455648358c26075a1b2c2e5113d0a864e089db130e28244998a5906ca0a841c88779106914de008813b12ea27a44f98921022e2712100c05d0402138429b4b078b1613ac0944b058b1a163c38d813b23ad2c0e1808d16960317f481f47818c3a1e0257fc0bb13b300e433549798b16163405d89730cd60f2423a495b8b061062481c0cf098205922a8c551025123be22084988fa723bc4c2890301562762190c97911fa02ac4e941a78fa64b5490388bf034e253c4b1832112b52bce094858f15e52bd64c1851f0a4244ea579c0f901ee0b0c1004aef860227144f982c9143d1eee7b08f6d05be3e42072c0e5260a1eec51a8a571482218431549f991f24c144fc4aeb8e1615ba573ce0f1d852b86003800d0d2e1a5404f4adf857a19ba56ec65d040e1bf417a4adb8252163433845878b0e180c13c49ab854e0acc47b45d38ba626ac4a74a8f8e1e19c210dca8f2292086c8824ad3840e0bd449e8921127e1b8c54791488e4b1c941938e6c810f0eb42cd870d010d2b3e2cd819a959307f45644acb8d5619aa564c1fb11d12b1e180914a9393278c514825513911b2e006865b05324a622eac5d50d9526ae2e989ab1241269e3808272922f004409f8ae90b36054a353c36911e61a9c48b410d924224cc487810d127d09ce008813f0cba1c7413989a7127a248449989230dca174c35f49a7934e28444f48a090dca042c83449a7840e046c4d387151356253a139c011027e29845058a5313ea1b9413986be958b21d408d90a6938f0304911497f8fba04a22e9c2730ba624ca4acc0390ce11f762c88670841309b4104434594ea25fc1a28f5680e701cc3ee89bc9297196c35d86b9095e0ea426e829d056e19ba351c4dd000e138402e86a3122d23b61d292e28ddf0e9460f414b864e052a351c4db0dde1a8a0bfc011000e00340bf4571806a15c2083c94b136a041c48c47dd80e61f744a5407391da01cc4e348ed91da01dc4ac4241848209ac1368f32958323ec16488fc938f1f7448046838d06271a55ec2071ec2090c74d47dd8fba01e447a40db8fba036a55dc8f5006e246255cc20705860144129482f8cba20ba4e5c07126091a0603b86812609271e4e3867d13952ade19b8a92956313b45584ab5840e168c47a4ab38da219b433582b709ba0712558c65b09c22ab405f86bc955f214435e4aad8cb613849df86bc84f309e42eb8d94955700bc0744aa9895e003432d80d109da1af2079c4af001a0a6407980d0954f1b44103866d0cd610d41294807801a081c15b8253100e0a72477caa712e202bc4774aa7816602b447b472b89da001c3954aa5800e13b4274805c92d3267408f896895430a5c7d84a9f801a033427080d4953b139435e45db8bb6175c4ac4a9b8cb6136c26f869c953319742cd871d002204ac20680070b2a49341038a99212e422485a90a1200a07e428e82dd13e52a66916914a952f07e43804a9583d23fc2542ca850be6244a0cdc19b0ce12a4e33884e90cd926be83e89af20012a46514825513c52a3e54782dd05be414a547d37d204d1a3e20685970d1d2a360f490ae9517047c1a38a2094e310342cc868f80821a3a2f0c5e10bba25624c6c3a30d8120e62bb84c9153620e2341c6810d0629c2133c2070d8e099a0d8c4e100b90596257812882c306c40b2816113192a263bd877914dd2a1e1cd8308950b06fc2a185f3023e248a3c2c6130f092a0e2f5861502512a062cd85a70286186c0944837906e1da20a5c0e10b0e4b5c0a5468595861a1460c44098aba1022376c6ed059929fe4b385c1025129f600b8d1894f33c6c1388fca8ebf11fc3af8591080929d64bf82e105be3ca2536c70d1cf11e4e24a840c8c8f1b6c28840c590820d3406240918f262da4323928280c31f646d284330a06321c126809100c229ae19992b09493098428146b580ce007410386b50029291e23280d2948b119c0694095849a10cc04a4a3f884219ac9de8731067125562108954947b033c61d80d0945f0f9436d9314939b44b41709108938b2714806909f0a3a42ca4e2c6fb2012148484d49b1a10e41f41708ffe8df7147c28d900288df177423745e58c76190c980446f899e11ba086c6e7021a1bea2f1c5e30bca177c2f08bc08bcb178c5de85e719b9178e2ee85e30bca2f12237c3e908dd26be16e82e521291bde1be86f68ffb273c1ca87fc9357041c08489f2934f17f48004889854600d495e4785899e17743c248658bba15f444488650c55260e81c903d0a3640ca4c0d02b20c20b7c81c476987261da241bc8370a8d25fe7b18cbd1edd25ee3ba860b24d11bde19a86f705e125ce2c5858d078d15a631e864b0ad125be30b861b01a925b63968c190ce20b14129496b8ace1b6c4a4408b811601ac13b84a91859259e288850f12cb155c4b0c52d02511e4e28f82e50f25247e3a7891e92bf138c24d495789ba13ac0674955881a18b4205494982024c8432744bd803e12f2052c5310db20ff4052924c928f170429749458b2a04a2073c06701cd0b5625d82d49283000c13d493980da09ea496c041081a) (q (ReplayFast.packedGroup 6 0x12c433c859f08ae118425882410816104467e825d1bd200ac7d241698b6a05a2120c0a90b6a12c433c80a92642150c0b4c34d267a2d5c4388767234a1c4436040a9896219e40b483e7048202a422b840b2642162c1f785f10a710fbe0b484b101520fbc33c8457081610442308cfd051a2d2c6f443ef896202a49b9840b2642162c33c845708221184036806702d209044a089270aca16f413783c50bee1b0c33386630716113c1f7870505a22252054c0df015103be7dd8eb521a102a6077827b0962102c03389410cf202a4333838b844239341c540a984f64c84258800d0cf20f8c35c80a904dd13e62368b7a889f0fbc227826b08a243dc8cd834d1262417a1f7d12b1ebe16e413883ee88a311b41f7444f9f1a3e2c7a8874f04da1a1c42040ef81de09ec0068169048219e41f1844f124e1b74330444f84f601b417b806701be0a24077816904824c8430a85cb0bde12c420584510b3e33f427c828d163e113c7b58f8d27763e2a227c26b159a0d3422744f9a2120d2427c40ef84f601b40b48241264218542e585ed0bd212c4205800d0cf233f41f18aa304de1b4c331870501de103a2dcd12b08da3d7a1f7cc4707dd09be25886790d7a1ae43c087ea84830904137827a881f1dc414e86c084df12c4207840b0a961f8c3d842418cf212c4120845708c2102c208825d805a37a2120c26f09624a1c33c86731676250467e827b00ce103c2058b490aae152c20887e30f6204a422b91a7090617dc230825d07de21144258849234a223441585b90d160d2c166927b108209045be468b9e8a23c493d91c71e7116e68498f3b212a1d3c345425d85ee41dc7d28f3720da41e41a4874f16f633140598c2482d305a412e826f077612c42dc840b0fc718f4258867909c613a422d86bd0d72103c2ae87ea8b7316e425892870cf219cc8378b3b19fa142c22b91a70aae152c66082f7123e0f1484f8129213a1d3c2fc85f7184a2ee40b18cd08f6316fc59b45b9896216fc2dc81290a9621d212ec0df096219e43d8845708b6167c0368067077645cc7b990dd04e20d3412e88150fc6478482247b1901a11842588cfd04f60c2c1dd806d22e63f7c7b990dd04e20d3412e88150f62381c1468f02901b05a4258867b090620fc43a85530b7905a606f8168878b120c23c812884df12c433c840b2642155c27d863108ad05a60b483bb096219e4137845b08ae019c2df85b908164c842c5855d078a13a4406426fa64212c420585570a960d4c2ae811519fa19e425886731982118459d84e303fe18c424e91a70bee09bc48fc34d0692432a137d179123e09bc78e491f85ee247c137c27104dd247e7a6891f1eed09be12e881510261ec48e2904b04de432c8d48f6484df0b34170917a82d312c467e8b7f04de4dcc033806d077643747ef8f7303820d34138825d102a1f8c0b4819d20892e061a48b0284df12c41378b7f096219e467e845b08ae019c036859f077643747ef8f7303820d34138921a96ff0eec8b9483f907e42c21e2c129093a185422b4241848209c413583c496fb09c41359130939b0b944e64b7ba636112a44ad2a504da09ac7c54211848608422dec40b10ea15942de40df89621a6c19786cf0f021fac258832f07c609ec990800d01bd1e0625886790f02186463c480fa5fa203a1c5d25d07160a2a03ec815101e1ec444a807d01d21a22176c2ed01e91d7e2108cb2811701ac23f875f0de61014632808b0a7514162828c0315851eb62c6866a857b0af43d64b77987a06a25bac06b07ae028425c85eb161e03540f385ca96e72e142c88128847708ec7ae478d84da1e325b8c26d1ae1193628d864d18e52db643c86bc96d70a448fa4b69a45e119464a4b6788ce30c49ce4b638a3a22ba5afc78b0f2a216442592cc83df188409881ee96bb163c54147af873a1eba5adc57712f5014619b80512429011e0238051124200525acc61103a52d4603480d480271a6c00987838cea1e0a27cd083218613e47e44b4f88d6067470045a98bb2063c0cc85ef0b512d3625b8128883f107c2a5840c969700b401580271d3d2d2666081ed0c4a21d25a3c5b50b6e45325a2c5ad00b9151643e854481ff437c07f909c9683316c9154b3f8b6247aa59ec2fb1a092cee005827a967301bc69e4b378b7204a259ac465245e0fbc28984110d092cce31280b496631b4c33643dd8b220f723b2c5eb0f7e1732026c4fb00991bb61a4874f0dd9175630c87648aeb15d42ea4af58dbe2bd2351c4df0d4520de30588368c5f1604317403381fe00ca03fc63d00fd2cbe33a9128956704549ca49878a26261a553cab3154d222626688888c9f040432740e38c4e038a3dcc3e30f7120d61cc88348d6b0f8c35a45e58bca22423f7c5310fdd20061d288008d330e9434c473b8b261cea32cc0ff0cb12cb600f8dba9657185c8f74b2986ee3a1a468c6db11a122462f588908c6316443184b278e5a1b5c37e837d0a092c9607f813c8b5b0a2415e91d080ab13ac02a85ac964700144aa45698e421c6c61c85690c422c862c68128963f13ac07b4b0d88d616c48e1494387520e8c09d49138d5e19aa3c2cb0d122624a4499924112861e144954b1d811e127258dc319064e2842134c26917a92c6693082ee962f01044164b1589c619ba53dc39d14f529e653c826b04da3c8a589c34723e9) (ReplayFast.packedGroup 6 0x18542e5865d002202c410481290256003432d845b030e07fc27d80070cd619c4369836d15ce25e407d809f036e0fca1b6c2f7057e09ec02086150b9613ec00880b10412156c094854f061a0a441eb81ed001a196c22d818703fe19ac35583af0da60f1c338865d000e04ac128805b01ea2bcc23b93b706f60db427ecb11052209540de8487943e042c4f544778d520fce2e9836d852e3e6a104c00d0cb6129c22d41ff801a16342a280410c2a163409482910cb6112454e40b184f60afc17b800d0cb6081c10480b10c2a0db422d81ff0b1a0e2c1a983f283ff09ec058800d057e196c1b6845b03fe06ac54141ff86da09ec058800d057e196c22d81ff0816010430a85cb0a9a452a1b6c2f7041209ec05880410c2a172c27d8a1f0cba0044003800f057e2cac0c384a71436286409483e90a9644da058c27b057e010432e801106da02c430b84a70b9604d609a81288163121c1b6865b0eaa02c21f9c289137209fc6f9910a84ff09b41358f6c8163082417b8a1d001a0afc32d845b1442121c516860b0eea09ec1b6868f13a619740088007143215dc2648e2d219a0d8c40a884923ba09fc926850d143e44dc46c91450a2e35dc8fa8399016200b4280427f88c2144c2c9827f07e6451489b84770f61121e13d836d0d1e0bdc10489d3057e010432e8011001a196c10386190d6e172c22d850d0b260f141a985a307ff0a244dc436d85ee08244e9827b057e010432e8011001a196c1b686190d6e1ab42e5845b0a1a18c4335436d85ee08244e9827b057e010432e871909fa185c25385cb02520b8c489420984120db443a828a86db08241ff827b057e010432e80110c2e2cac2e5850d06da279c3a089e5090e164c37a8129172a137c2de448784120ffc32e8719069a435a1b6c27b057e185c008865d0082172c28686b3094e04a42c98912841309ec15f80410cba004400386150b9613ec007891f04122cac0c38705094e04a42c689128413010413d8615057e0db41ff800d0cb6116c0ff871302521634230866b0ce21b0c11e8737090e08243434737808209ec30a81290cba172c008800709f6003c4b9849c8e27003432d845b0e23139435c43ff8cba09ec02086190b96004400383ff09f6003c48f8711001a0afc32d845b03fe102c1454711808218642e584fb16561adc0c3870593ae276c1f489d487ff09ec020861907fd1ace006865b09ba2dca240c27b00820ffe2e580110cba1434450828a84f70afc006827b057e0b0417b90cd051645142da8a2285831974008800d0cb60ffc28842bf85ee197400882c1057e10f424085c90d660c4486646b38cba0044287858900820b52240c2c1087a0afc17b86b314460a2c25582bf0d660b0421e80410e0a061c51982f714460a2c24080070882109c094891f0b12154c52a830d07d2283411c915915ee435a382c2f7058210f4511828b09021bce02080d889030b0421e82bf05ee1974008861d0a221acc51184bb051510f602086170b990afe020914309020afc2e6870485830b0418a843d09030c5417b90cf0de62d1c511443d85ee01043598a230516102c43a858b084a04a421381e885830bdc32e80110902143c38282c1143a288c2db843d219a286c15f863108150b06008865d0a22143c2c4804105160afc160840a8e0b00448a18aed22a51bce1a690ce890301042e686190c2a0afc8a181e905ee218c24086f3051628aa379d1490e9e0cbc8a3448180820cbc3ae435786da0d3424083568dbb081c17a8011000e00344f58d77144205ec08c89ae8d6716c42db90d089030b9486a4431840e0bd417b828b043627aa0bcc041000e003432d8b2d09024a6c22e8179086212a2345c65d002204ac2a780b502790976311825c8d0f0d241a690d28be301bc082813722a917be2308513242517b62a1849f1ab117a60ee81288ab71b6c42a85bf0a1d07d633b81f50de6156c35045bd8cee43c2254c4a91699156e1c0828e804704042ad81e7004516e627680d08ad304048f64565803e019c0ca456385c21bb22a8c3dd02f21b022a2c67908b6117425387b0805300a40a14287850e2eb4144452d8202008a284c5eb0be2142a1bcd0510e9e414a145c34d069243320cec6b306f20a2a062c19d018912c629886d90a111226060805a89073c340a3905485970c0416544598a8a213222bc58912c10eee03587b1025211641a987c302060eea228c01d1211113e094852d19d1109e2b1855087f710140ff924c814b108405243ef8fde257c05243bb947a03f496e83c324b50e2e33b848308f22a0c1fd430b90f606a2137c6d9262901a65d38069161e033c15c93088483154c094423b891218ca101c6750f061a6c367868d04061f6a0b4cc6b0ac2144c91c864681bf17442b440d9a71a109c20640a98cf212c405488750a8605a433c84b11282090418580df0816249c1378667071609ec0368737051a33f405491ad07760fbc14486c3082210ec06c90c508a208ea06ccf5508a23ef406c8ee287df0a2414683ef1db642f47da8f4d0e6e036606c8243157d0fbe43a854302d1090618580df015219e4258824107de4dcc03693210a860eec22b846119fa05a47da8f4d21be09c464e828d1db50fbe258828d264233f45a58821015109763898e78848324e405493210482150c67e825d251a00ac0168fa484bb))) (q (ReplayFast.packedGroup 6 0x2b402081670282236c05882f7060207b438b827b140107b605686230de5059e056843d02c202c4020863d0c96138426e816703da13ec16a826314da0ad45758208856b001c02d82f70022003413d865304d305ec50c803711f9098e7d180ac83db02b426f81eb8cb61aea0b3c0ad09be196c74486ba82c3059c744865d015a18940f6813110021c84008892d02c243b20b3c1eb02ce02b402084a70d5e12d409485990ee507ae0b3826902c202b405882f700820d2425a84a703d604a41608a230b1e16547dd8a2109e6287a0b3c161015a059c1318fb682cf059c134c2f704f60a5c4e9416784f6059a131c4bb0956098a0b3c2f7015a004400680071aee0a440b0849f0162059c50d84db04c618740b182bf0286391417d8d171f71059e17b80ad0d6e28b41cc81f70d5e289c21e8a230bae1344134816711f909a635b8a2d09c21c1c1318a190c3a2d6c510416785ee21e405686af144e09a421e8a230bae118435b8a2d0732181c93081610082197400882b302ce04ac2e4850f05aa061c50c83410b061cfc8748a2914562cbc60c873a84d3010433d867d0ec628aa0b3c4d105ee02b421e8a230c0e0afc08a81d319f61fda0b0c0ad01620bdc020834704d2059c21e826309c20ad40b0895306220c8443c926a86230bdc058834702ce02b421e826904c6138426f8a2709b6286c15a816112a623f40208681194626e215ac0ad04d2059c13184df0cb63a2497586ba82cf09a405680410cba00440b3812b094e04a20b3c26901620d1c17b80410cba172c0c68a23025215cc2c785950b36288450f8a2909e60ad40b0895324da059c38086e51d6a3fd215ac26901620d1c17b8e8903da20045168115090109a605684b505ee02c41a380ad0c2e288c0b186230c3a197418885b51fda345c56c919484c7010409484c30b1e166420641eb8c2e098a0c6c041001a196c31e85cb2709059e4f5897502ce27da0b1c65d00223762059c20710f22c62056c27b01660bdc006865b040e28740b1845b08be02b44e981eb04d2098c23d8479031a0ffa134c163001a196c22f80ad0c321b02131c0410cba00442e5812b025106361308875001a196c22d820708f6139c23c818d156907ae006820716ba163c1c5847b09ce0a2447e89b9031b02bc53c40ad8cb600340b1845f08b60bdc50e80b3040e21e415a89b9015a1ae40c684e516b902b6008800d05ee001c46b8d770082197410386190756172c9df812b11fa0d4c1e280ad14f1063617b8a2100220034003865b02c6117c46b8d7703ee081c43c82b5137202c432e8a2d031a1dd41cc8a010e42050c08f87692112239c13182fd04d1058e17b80b3008219740088007001a07ac6bb81630b9a1124538861914420db40c68a010e42050c08f90a686db058c02085cd0c320fd20b1c1eb016601041b6858f02c6187c09484770082163c0e2812888ef187c93087eb07561c2c4038a9282c702cc1b6858f05ee288c50e8011001a001c0f58d770c2228b41fa839924c2482c47287f902b2045443c839905ee01045ac816308ed0db617b80110cba14442ad8a2283d70bdc05980b10cba145c1b6857b169207ac1d28a0101be16f618090a68af70bdc28b8a2301660db4098855b90ea01221b6c65d00220db409885108167196c05984fb08fb11f436045178082186c2e6447d8022196c4a1847c89f70044744813d08731c5c09d43578d82063632d887924c210e435c40b3831a0bdc0208011000e003432d835709e20db413d817b1aee02cc51185cd089218645108a2d023215ec36083f3090320dc50040b385ee2874008800d06da001c6bb848113a602cc2cf85171402045c27d854586223eb228bc0110cba144432d86928903167c008800d05ee0db40038d77008221e41f98a01022e120427dc0b100224e5457690708903058423bd26b12a51126020891a87e70d0c0dc436d8cba00445da8cc10a210d5e0c6831501620bdc13d8a23057e16dc2da90a917023fb215fc2f7062a288c05882bf1f762e0483a42bf8b6241cc5818fb884f70d24058418d857e003432d818d1842004422f80410b96186c09e80b1041209ea15fc00d0cb60634610801108be01042e5861b027a18641a181b90d8109ee006865b184221d422f80410b96186432e83f510f2498435c84390e42429a104c5f306022a145aa41b7851628020c6c65b001a117c22d85bf036e063402080070252139c02d820709ca19bc42881c483ff1a9c74f41b785c6102c32d800d08be16fc345828b05c6102c00682f70022001c0bd84310c9602c417b865d002214ac286855b143e163418686fd140219242fe810912a502c617b80410cba0044006865b057e09ec0588291036e07fc104845b0d7a1b0427286191d1204a42e5848102561a2c286852b0db9082605881ff036e09ec15f82f700821974008800d040e185c59585cb0a8a1434095852b0d1602d417a86dd06ae27d4490897502320a5c7d341ff857e12e40db80110cba09ec02080b1052207fc2e5850d057e196c45e800d08b6034427381290a5610c20ffc00d12dd06de058829104f60afc020800d0cb618542e581b7089207fc06a80e30d8107fe15f827b036e112405880410c2a172c27d82910022196c10386bd0d8213945ae855b0ee20efc1e082ef016209ec9d183f2836f0afc1eb827b0082) (q (ReplayFast.packedGroup 6 0x4a210cc65b13a61af41518667133d079e05682f70d5a02fc51382b311f9046605a82f70022001c00681e7145a1c5c3868a211452046434c867f02f60c0c160832703f619fc08a87790af202d43b6876b015a029c17b804113a62aa40948219143a1b2c30480f506b6098c50c82e30b22172c50f8a2309e6151c14a8bd51105098e30485b31102152210cc1fb0cfe04543bc80ad05ee12e435580c1087a289c47e8a2309b2098c2ba8a190b22287a08cc2f7016a079c516870d14521c5c5108579015a1db4008800d02320c1c09e821901aa03343558ab90cd9086605682f7001a1adc3568a1d019e289c55c84cb133e086419241198022003417b80071aee02d40f38a2d0e1a28a43bc8717144202b405380b106260cb4194817b023227ac13c839513a60b0635b86ad143a289c26582e684f318340fb81d70fea4b043ea883305b20fe20f3c0b5015a029c05882f70cba0044003800d0ece1dd407089d30536047451487190ca235dc0fb86130732482c47088e511ba48ec3fc8835022a0c1c189832d065220cc0bd89eb05b6068a08ec0ad05ee03844e9829b016a029c0088007001a00e4387830714420454305811d03ce35dc1cc87a0823b1d9c05680410cba0044006865b023a144428685cd0b2612a422d87110f6104760568bc305ee01042e58a2301420122070c767016a02b417b80410cb60a441cb8aa90d8212e4260843d0252288c302920b11c248ec39882f7015a01042608129016a19740088007001a28a438c858f01c205ea05ac0ad01620bdc020865d0022196c103811d0bb228b405a89d31a762aa43608397025212e40608573087a23f451181fd054a09e450086511d1617241898039065248a451482c113d509e617b811d0bb228b432d80b50d8202b425c843d144618144e980411a762aa40948573072e1aec05882fd044e482c4cf88e10cca48ec3948a28816b02c417b80b5022a0c341808a00816b0bdc08e80ad0196287405f88fd099a029c0088007001a02d44768e8b0dde05ec01c899f14520abc2b840b585ee047405680cb143a02fc2ec8a2d014e0104008800d14020c4451e827902522ba450c80b514421da447185b284f30bdc08e85d9145a0e4c05680cb143a02fc47e84cd03fa183c32d86b90eea029c00684e909ca286422d8a1b0a2e288c2eb827916b61614510813112490c4608e80ad001a186c0f393731519047617b8011000e00346bb811d145a0c4435b87eb0756187c30c8a21036e0b4c9b98a01023e2a32188c2f7023a28b4008800d000e35dc05680b1008203540668a9f097213040a0843d1cf21dc42b98a2314020f041e1860705ae2acc08b8a8b0b1e249216bc2f71402274c1ca80ad014e02c40088007001a081c0eb87f50faa0bf4113899f1572094c40d817a823b004400682f7000e35dc1cc8613015a029c058920b11ca1fe441a81d5022a0c345008117023a2a2c492858f16d60582160c77905be0b5c3cd41b7802234a4186418d861a197433f83a50e3200e4183416785de1c020b0c041001a035454f861d025102d617b80410aa615542a785cb144643b42da9188815b0bdc13d80b5015a01040c3861d02ce129c094858d02c2244c4e9416185ee09ec05a8041015a18740b384a7025216340c38007001a0584008817b031a33046bb81b71402045c50c8aa11452197438d86ab144e0a9c13141b782c20bdc003800d002209ec0bd80ad008202d40c38a190b0a06346608d770c3a059c38b83f3061a1c3c51689d314520e5c3098327094e482c09488e10b1248ec50f87270afe1b7c41880b913d502d60b380ad096a058417b8011016a06dc13d8119031a02c475a8faa82330044003800d023205ea15fc7190d561db4183832b0cd9098e26a82e68483164c39789c5143d07c632e87310e3907b62f98a85126906de9908166831b0584056801104c602b402081b7030e1d6c0db80ad0c3a0584008818d027607c41e183c10082061c09489c70b1a07b20dbc0ad0c3a0584008818d027607c41e183c1077e01040c381b7022a02c417b865d000e081c129805b09c204a4177926b0d1616242c687010ba6172c33583c70ec21a4423a817f04261d0c418418d815a01040c3816702c2001c12084e109be063402d85610cde0cac92583c3183d0906056861d0082061c09485530aaa163412082b5865619c2120c0ad0c3a0104094858d0b1219741038309077e0bbc380843083db0584003820700b6094c33841b782ce05840568041002249842538943096a07c4094813d02761554184416782c202b4008816703da18f497581b7027a4984008894302760c243878fa2836f02b40b381ed09561374270843d02c202c417b83f3056a0c040db41ed82ce02b4357804103da061c30e82098f5a04a20f6c0ad02ce1adc0b080b10cba00440f68625027a0fcc1048721151907b605681670d6e0584058801109860afc05a840d05a60c34104829282cf058405680410022059c0f6824104c72ccc09e42418c3a090426141ed85ee02b40b0816703da098c058830104f60044003800d02f6280418682bf0c3a189408cca21023235da15fc0410cba130c21387930e31098e056843d05ee09ec4e98a23052e3eb42db8fa483db059c056843d02c20bdc020865d0022050427d88db04fa143c0f6827b13a60afc14b854483db) (ReplayFast.packedGroup 6 0x1bf448a821b13da011c4fd89ef099e0c9c20c408780920044003800d040e021c18683430e1e079c0ea80db0656094c1838489039a0efc99c929281b7021c547830c810f18740208007010e080406d865d023a1994355871a82cb06f440f89c8823b187402084af0411021e30e8041010e16340b24087810e3b0a06dc0870c3a010408e81290b1a036c761417b8bf6248a09ec1af01e9036e020861d023a04a42c7858d010e036c1488007091219ac10c813d0d560eba09ec3bf008204a42c781cd005e081c1d082ef008204a42c4858f0b1a15cc053804902be19740088007001a1c0441687610322174c0bd84f10b8a23bc14a8b1b029e09e43e8813d25824d3c50a42198082187408e81290b1e001c02f8087049e0734244802f0b1216342b980a700920044006877101ea0d6c10c837106ee0dd40c885d302f613c42e288ef0bc609ec14ac933130e1e1213dc04902be2c6c13c8527027a254210cc0870082187408e81290b1e001c02f824f01ea122401785890b1a15cc06d8291014e01240af8011001a4a4c0c783cf06f60e0c0bd84f1037a2c6c13c813d142227a45048219142509e60088007001a264c4ba8989132a0866085889682f7010432d856d117a171a043c0db0522187402480410022001c00683c90096021c0bd811d0252163c0e7c489039a47520bdc61d009201040088007155212e4094858f0a9a12242e39292810f00e40438670823b187432584ad0add021e08e804b0072036c148861d00821974198866b010e1aac094871b0b1205ec580897909f905ee02083c9007219743808761009605865008a150e82284a09ec391022e073c38f411f840e0adc489803904a5047630e804102f503f613592f881b712fc07e813d000e081c08e89d301b6122402f805b039a05841618257136625cc2d140db814e1874024815f0082001c2c7812902c2137c26d84e103be062c0ba89e100ba23dc1a889df129a176c19b81cb06b6036a08ec041000e003406580c300b6163c48140fd895e03f430e80410cb604a42c78219023e22f42a5811d0b8e09e44ea891d13a2091401d8037133223dc161924b00970f0402542798196124208fc0410c3a04a42c4858d0cba081c08f421980821874094858d01fa07be32e8acb0e3503f6186870f1f4603f40f3c39b06a2075e1e48306827b0cf409e830d0e1e3e8c07ec1d706860c3438781d50e2e187402081290ae616242a680fd122627544f1891d11ee0c9c26b8037083103f6053804902be0104008800d0186030407e89d513ce25c44ed9293031e01c4047934f0b8e275c38287f30876133c2ee886108e1075e186870f03aa1c5c053804902be0044003848900be016c94988a709c20f4c4f1891d13ce25c431c8327269e230439441d58c3a01042c7818d9f3e04a209ec61d008204f40bdc58f02c904f630e804102ca0cf408e817b0b1a162409e891313a104f609e80c30182247408b897082f70d24846413d8cba001c103805b023f2b9c48989cf0e02086a08ec61d0092010400880070cb622f41ac84ad0a96109c2e3858f061a4a4c06580c10912275448e89d111ee046601b824481c70cdc3d140e18cb61ae43a9866a81af166433840b589d617d2058c37d15b9012613d8048815b196c69d4087801a137c2dc4049815a0bdc020865d0022003405a811901c21dac3b68049155204a40588a270d56035433f8555010e0212058c2f7016a197408c804101c21dac0568049155204a44428a1f0ae628044e9838f014e02c40088007001a196c36186bd097210f45118301044e267c06b88fd01820b0c6bb860703ae0b5c3fa8039066248ec514857f13d5035e17b8119140202c405680490cb61b0c35e84b90cba02d402080e10ed62aa40948885087a0c04511877b143e1db400680d703fa136468885750aaa2882024c0b105ee046450080ad053202d4070876d0ed619740248085007203d41ad86ad144e1dec07181e7017e23f40fe80a7023a267c96f831711550476555924a81c70bdc07086b7143a01245108609016a1dac32e81190eda021450080ad014e01040088007001a35dc1c8811f03ae1fdc43585b31432165c4ab812880930bdc07086b7143a1ab451384cb0ef602d43b58119140202b405380410022001c006870b14520c6c0248d77019e07dc3088391160e286417c8583116a22fc43492c1111e12840ea843b0b4a1734511404985ee02d407086b70ed602b4020800d0cb619fc07191cf0b9630840248a2281c30bdc08c8a01016a02b432e8011000e003432d8a2d0e421c6c3ba80e1072600e44e98299053603d41ad811d017e07bc06588fd02f6287435c920d0cca267c564831911ce0abc5ea411d85ee28b407089d30232197405a871b0e4216345008393015a029c05880410022001c0068d771206184c061920b143a23943fc83010fe1046605680a705ee0044003800d02320ec408e8a29027a1c5c3288a2d1aee038430989d324160a6c47088e50ff220d408a8307065a38340bd411d816a0bdc386811d145904f608c80b505ee19743918719027a1adc35589d3054e289a09ec0b50cba1c8c38c876d023202b417b800d027a063418380d506561ab44cf82b1144d04f617b8a1d016a197439187190ed628842bc8119015a029c0208011001a04541318a190432079c09e89570b32))))) (q (q (q (ReplayFast.packedGroup 6 0x36c54c83d48187036c06180470cba196c18688a70e32199435d413588de0fa420d40db8ce2169c01b40c3806e030c06d81198b3619c206dc047006e188c06180db0782010400381290362485206dc65d01b601ec04240db8082166c19d889f0251030e01b8041018605042cd8aca818700dc19b864b02b100de02380370232138406180db0c460e840a740db8186081c06d803702320b0c12980490082004400681350c2e18940c88375027a0734416413d8186079c02381350c4a07b430b800d009200440c8865d0e42046406d865b199a023c22e8a8c826b030c0f3865d008e1c8419e80db040e08f432d8135073e0c3c0f686bb0d9e42dc3c69088826b030c0f3865d008e1c8401b80db040e04641618253081a001c24481ed214d030e01b80db040e0464161825309c204d40238041012604a40d68179061a030c0cf813c834f05e418681ed000e081c2c98735249a0bd40d3413d81260b0c0f98ccd053a04f20bcc65d15ad030e1df81ad008204642708093025200dc06d82070586094c09a8047081a012432e830d0186244c335859d075e077c26191ad0d9e05e43b191c90a79030e18683bf035a010408c84e1012604a401b80db040e04d402380070cca164c39a924d05e207ac0618bab03da069a0d6c041023213840498129006e081c09a804700920044003800d0ffe06642f28401029e0efc1d381f103da1aac33585930e6a0bc40d3c7150a6d053e32e8307010a069c3b84119806e04d406d8047081a01240088007001a016c08f924b1d660f0c1e5834306a2024c08c81a71552129c0f986450331046601b80db000e016c92583c307960d440498343058a0a7c05d811f008e1dc40a781a10231053e003805b002200340a78245023a09a4003805b048a2b241ae81ad04aa2aea0d6ca3b107628c20a7cac913a2280c4918a0111f6283c26b831f0712150201bc0db008e197400380390656012c198871d13b21abc0a7805b023200dc1228efd0692280201bc11d035a280c491803711f506b656481ad126a23a449e8925054a072a0d6c65d0e3a06b401b82a5146228dc50c81cb86ba49da0d6c9071582046c84b4119800e016c4f489ed1242046447c414f81b6053c02380390656012c32e871d06620f44103825101f603040f6900f212e422416e822c833f024c02480410022001c006848903a9053e01c8f9e826b04d47cf81350cba011c06d819f06561c74198814f0022144402485c50a1a058c2068041040e130c094852b035a012c1e4804900820044003800d039d067e09a8011008e197428880490b8a14340b180db081a010400382071d66016c33584e1098604a4244852b0d9e1aac38c830d03da42e484b9089277642da09ac14f01b6011c2068041000e003432d80390cca04d426d84e100b6492c05d83cb0d42027c3b180871e11053e023816301b610340208007001a196c017811f033e00e43328135249602ec26d84e107860f2c1a186a1013e1d8c04381cb1552053c85241cb8cb61dc435d419f81b600bc08f8011008e19742868163081a01041038eb30cd60f24195804b09be1c74094852b0d9e11d40de90a7028e40c48339069277640fa06dc1cb033e036c02381ef0ce200e409a830707462a7a0f7c19f01b607bc02441cb833e079c06d80490022072c94981ef83be256418341cb81b6067c0f380930082072a0eac199039712e42e3419f808e036c0cf80c103da13842068671034e429a01dc9a9126a00ec51841358082197400881630269069e020865d0e421cc40a0419f81b6001c02f8047001a1a9c338866f033e1abc066419f89be0124020865d040e0784355819e81b7001c02f80db0d4e011c206866f09be069c33881cb03da3b320e5c0410cba081c31285d1033f04a43908735048a0bd40cf41a78cde137c02380410cba0c340f3809302521aac56b414f8cba1c842e881ec821b079c39040db808e010432d84e110a603ec45c83c307960d0c1a8809302521aec0f8877081270124008800d0c2e18940cc4047808218740238adb0eb6011e049804681471ef455289b4810f196c35086831f29011e04380070c3a01240208011001a081c023812909be136c270805b15fe19ac04f803904a60f0c1e581f306a24ce40cc404781b616242c685730c96011c04380070c3a01240af80410cba0044006820703aa3acc017805b122619ac579807103960e7c0f983bf05de1c043b08201103a174c0f780a30bc611d40d3867b029e0432100d3b7011e0804104c4fd037a276c08589ce84032c040de8a03140a2c6c2678798839718742c681d51d6619ac3558041000e021c325805b15e601c41278913005e1624023862d0cba0044103813d067a072c1df82ef0e021d841008d51276e143c29b82a1138a083c1b288df130508062c4858d0ae601240af8011001a06442e981ef0bc60a540d3814f9636053a0e5c0490022001c00680f503960dd40c880a303df22942a585e4827b0124008800d031e0ebc09e41d58b1a192c04380070c5a18740248041002200341e083d10792012c0f98199031e4cdc12880fb0cd61b3c4bc8497013d04764ea891d006e23da06dc58d03de011e04380070c3a0124020865f0cba004400682071a8a0c341a1870f03ce0cac0cc818f04a600bc33584df0252109c1e985730b1e229402d83c707b6) (q (ReplayFast.packedGroup 6 0x29043ba861310c902ae07280eb132202ac4f040c98082011c2cd80c10c3a04a426f80370262012432d80e28183011c2cd8041019204a4049c09301820dd409e40c9806e052c023859b00720124020865d0022001c006820709be136c270840100ba03240b183db0b5a49bc94b882d010e0efc1ba818d033e099c3818bf70a720c242888177028506864db89b9137a0b2449b419f91f226d403b89ee831b081c7b08f6d119a3ccc16e89ea82c70324003814b09c2017426d840109be131401b802f008e166c08a804902be010432e80110cb6081c33d8a9b0d4204741c18cf70dee14343b082bd00e2327c1c281db05a6050c1d3800901d6297c5398a351322278448585770eea182c05586290a0103ae4d586c911520fdc43380eb11fe241431589008193001c0a584e100ba136c26f800d0cb6081c04e816315361a841c080c882c700dc003800d09b6138404e84df081a012402080110cb6081c144807302821d8c1df8377031e065c0ec85d510f21aea0a0c207051205020a7c007001a136c270809d09be011c01c8037093e012400882070dee0bbc9c48a9b06e201cc043818f119a02da0a5cbbf008d05060438f7c827b00dc0248011001a077430b8190816f06fc0ec80b71e45047626d84df008e196c54d86f521e1030601b804900220774049814300ab0e6c1a840478282011c00380c100be094402a80370182001c023805f027a047416381150092010432e80111226052c0ed81d90d5603d466681af078e053c09f85890162174c380875d02c605fe4c380db13e5058e22682971f41053e32e8d450e321bba0a5c11d006e001c02380c100be081c489805508520124020865d00220034592813b0b12155460f8a87077e063c2428701105a023410d81528183047409e8047006e004445c80c1027619c408fc32b1d65047602a8047006e0454020865d000e081c0a5858f0b12016c0a7811f1d66383c1e4804b0e021d844bc81530c82036c08e84fd02fd054e4f589cf04aa26d20a7c0470ce1052e09e8047006e012432e801102822c9409f86ab0e321bbc338414180aa011c0a98036827b011c3354055806e011c020804900aa07740c64055808e010402a804b02790156023804100aa04f6049818c80ab011c02080550c3a0632084c3c307960d42071c37503020d4424883a10d75036612b83c306a1015601b80410cba00440a18a870e322a9c0a04047806e0124020865d0022061c26e8047028204a438c81dd09a6024a023c041030e00dc08a804902be19740088007001a16642c882e315d2196459281db01b2011c1958c1f00aa1c6456486ab0212298449e8a5901c617940c58177013a17840b18963244e0d9c4fd4109809200dc02081870b321964023810911b60454592801115d20cac0ed8c1f0cba1c6435580d9033e04f40c584370b22166492580bb029e068449985d30295067e54485910b320124006865b02ea05dc22e863702c6295c50f89db12662704153838906bd058e21b814f8b221664020865d24960f2c0d087010ec2261c104817e821318ec37940e39512298452c8a6f14d2243426c8574808f00dc0088ae90b22081c023832900af02c417740478082061c008803715d21974023804b150e015c38c40d98cba1adc93087190611011e2c8865d0e0200dc0248041030e1664592801115d219b435587191d160f243b0804701b2036e4c382130dc6296206cc65d0e321c04065865d0e321c04492848720d1032e1a4915e808f27ac4ff874113f900de0208047061a197401b818703ce024c24a82be808f010401b81870cba011c390871d0c46125202bc6ab0cd9011e01b80410cb6011c24a86630c2e1894311814e808f011c1178056808f036c01b84dd0082003406580e30252185c312816301260364506849112ee012c02989d1019a23ec02380ab09e63fda071c437006d032e02b8a1101b600dc26e8041030e01240af80cb12460364094859105c628240718a850bb228540bc8a010e8a28342f281770bc22544084836116ed05e6024865d031605d446a89a681c7081c84482431dad03660208037030e18940f6819e819700dc26e80410b32056c094804b0125015e01b84dd0082061c06c899d033e032c0948625012607b4025805702b5032e0208037030e03644ce8669033e036c508863b0b3205e44918a8503e6030406588fb13a20a943338a0f09b20b9a06cc0370082061c0718625033e010406c8ac681c7036c0208037030e0124008800d035a185c049819106ea0d441e1819f03da038c4b441ad81b600dc26e8041030e04a42cc8a85033f0a4c01b4179840e0f041e1817881b700dc26e8041030e197410380db14ca188c0a08495010a1aac1e083c3266226a40bcc43704a5053e04984910d75036e0208037030e053c4d480db141613740bc80c30b3204a404986250922089c4ee417994ba0124008800d032e0cfc1bb873f14c5053e06d8041006e061c09e80c30b32015c46240c394ba030c52e860514160e4c024815f02ea07b44c58ae303a504f626e8049008200440068207032e0cfc0c8804b0796189412984370251036e32e8041006e061c3b387211416137430b81290b32164449a8a5301b625740848b0081b719743b38721009206040bb8a2103da0d2484b40c38e8a2882023d2b1141100de02380c3006e) (ReplayFast.packedGroup 6 0x2b1c24740c3818629920c1c04101621d8c01b80490022003432d81970b8e116c34a92ce817301043b080b9070609ca0b9c041015616643ac414f823a038c024804103ba245c0944121823a038c0248041002204840a781dd128a04fa0a7c11d008e038c090803710ea499432e871b029d059e02480bb03c22a540f481639702454a0a7c13d029700dc43a820713d241548a582dd2241047607180c7008e0124020865d02960cac08e81210e320c340ee897e82431884090414b8cba0c2418381390e310476020865d07920ca4380876081c7031c03a80470092010432e8011001a063c1c1876101c604a408e81210e02052c19483090aaa0c1a0a5c041001a00440248075031e0e0c3b0811d0b1e162c008813b0cba1c6c020800d009201d40c783830ec200dc36f814b140e248c5088a01142a068c1c687b51169052e01b840b027b16f48a5411d8dbe00dc024815f0cba0044003800d0e3206dc0a180ab03da425c1a48a29124a28845008d77143a068c30482ff1182074a071c041001a004402480c700ea063c1c1876107b60324023865d000e196c31d86150b821c6407581b702860204380817119ea4ac429c884300a6027c930855081930124008800d032206641c18350818f011c01b80490082004400683bf07820f0c3b180c70192038c0948135023a03ae024865d164a1c6418680ea826b0124008800d0c320e840cc411d8c2a06643d7878681d71974702834f017603960f68a8c81c7032402083bf0ec21d8c1e183c1006e0124008800d0c76038c29580e525f6171c0cc87af07420fd2072c0c7019201240718589164a01041df83c3078200dc32e8011001a20b40c787af0736035444281ed01f21f4c7d840e380820efc3b083c1008e1974103816681b30a6c5a840c980820efc3b18037075a0ea43c340c780820efc3b080470092031c0f180ab0251031e02083bf0ec21d8c1e08047006e0124008800d015604a406492b1018e066430a861902860e8c3c340c7878201041df8763078600dc3d780c6819301041df87610cba2a5a063c3a10f0d02ae32e8595152d024e31d815c809b01240ee8011001a0322023c0ab008e1bd402680410ec6024c2cb812901760ab433180370092004400680c706a216a496740c780820134063876281930d4418481990c2a050a063c0370d19026e01b8172812701040268763012608cc01c8037013502ee01b8049001a196c6a74093977e01040268763008e024c9918735025202ec047808d0f05030601b840b1d9902ee01b80410ec6001c32d820700b62b8404f8aaf0cdd02ae3968046813f00dc024800d03c2033a049c007006e010402687630072024c02f809b849e1a3407a4093809200dc02082070dee011c37a85d30e6a04a404d80390022001c926804d0ec6003432d809324960b0c33280bb0786490c35083510932170c0cb4093800e003433788b90d2e1a5404e807301b10136023804900820044006838306ee063c0cb861b0ead011e01b804900821974008800d0cb61d843ae83bf07060ddc0c781970c3604a42cb858d0b2614342e3845b0d2a038201bc0490082004401b80470072024c026809f027a02ac06081290b1a031c32c8b25027e1d843ae88791d161c3457840c18182024c0268007013e011c10380ab0dee00e4020865b09be136c27080c90d42016c039875d0ec61bd41e585d304a603663538e8e8183024c0268007013e02ac09e80410d2e0e043b080c70252138402d80c0818f011c01b80110b1a1cbc39c40ab813e04f4049804d008e00e401b80490082004405580d91536031a06cc09f027a024c0268047007200dc02480410022081c14480c70193027c003800d09b608fa055c0c9153602aa064c09f027a024c0268047007200dc02480410022031e094858d164a04fc05bc7311d1502ae04f8093009a011c01c8037093e0124008800709be136c270926f00b601cc0438183119a1a8c05b924b164a04ec1e1870f183d027e04f8093009a001c02080ab0c3a011c2c6812909c2016c26f8039040e0f2c114409f81260134003804101561874023858d0252138402d84db09be0034416809f01832bfc33740ab812601340238039006e01240208011001a196c592813f03ba05dc74580ab270a1df2055c0470072024c026803700922c94008813f1d161c340ee8659081a130c26f894a8127011c020818701261252026c0470b3600dc02480410022001c006865b01821874098812909be136c27080ab013a063c0268a9b0d420ddc06c404d801a00dc0608131009200440558191031e0104023859b0c3a04a426d84e1018e2ca40398007001a010430e812909b6138404e84df008e00dc32e804d029e0504381820d161502ae02080470b36030430e812909c2136c26f80370262012432e8011000e003432d80c9033202ac0d7837f07060dec043804d0d421c0c0c68267033d02ae02080470b36030430e812909c2136c01c8007001a081c0558b17013e2d140ae40ab808e01042cd80c10c3a04a426d84df0cb6081c35080ab15be0a12055c65b0082011c2cd80c10c3a04a426f84db0d42098408e867b0022012401b8131001a03240cc859f09c2131401c849f00e2057401780ab11fe241448589010afa03ac09a829104b102ae0fe80ab0d6e038c159821481c7295c5398a351322))) (q (ReplayFast.packedGroup 6 0x81c2c880b905ea245436f8ae7005e00240638725126a24bc494893f0186243a063caad006e29344b18a61146e29dc061c6090bce20e205cc0990082012404781dd025215cc01b813910ea07641d280470cba001c10386ff15a6030c9df81c300b61a9c32080b8818700dc04c808f027221d4023865d0dfe2b4c02481dd008204a42b981d9022a001c32d82070d7a030c02f80db11720c8c1b4814d0c821f5c4f889cf11f21e7444440c3806e0264047813910ea011c32e86ff15a6010402481dd025215cc103811f005e086c05cc03713e227ec4f6832709921062056c049011e076401b865b01590266047803700920104008865b013207740ec813f02521554056c5d908f9026604780470092010432e80990b3e05dc30d8129015a1bfc05c871d110a15342a1817f0ba61afc81e929520c102e6056808f013201240bb8ca7008e176405c83d30ba603aa05cc65d0dfe00dc43a8ad30ad6052c08d8a2114c2298c058c9f50dc6032a056c041011e026430d8129194e011c01b865d001a196c10382f515ba09dc295851304fa22142e385d902c22b1c85a8a252141026604780470092010432e8011001a081c04c82f50dfa02b40948591016223540cb40b19c1e2452056c0490cba078c702877f0171026604780470082197400886ff013218ec3108e050a2202e429d81788133023c05683a9008e01040948099006e197438d871d0b161ab407040ad808e197437f800d011e012402080110162065c19e80ad02520264442817f0ba640f446f900c81331764064809914c6299439f8a5c8163023c024865d02ea02c470280b88163023c0248175008e197437f80370082003409480b10e361c7444284270ba205fc068808d0276414a046c20706fe02340be40b18bb203240618099806e21d432e86ff15a62b140a5408f806e0124008800d0cb6023c0c8819909220dd40588350811f011c01b804900821974006865b040e026430a83d3023a04a437e82f502fe031c09585d30302023c2aa854f0b8e116c31b813b0746307c338413b840e0bd4104408f840e1974023809907a61bf417a80070082047430a812902fe031c09585d3006e003432d830d068619c42a688a7023e171c06a805b08b6023c07c412b806e102c82940c781320f4c02382070cba1bf417a817f006e010408e840b20a6011c04c83d30082047430a8129018e197437e8207000e0fec17a817f006e0124006865b0ba6060409080cb0ce215342e3845b0c6e082415b83ab0d5a0a7434f8b1d019d031e008813b040e197437e82f502fe15cc00383fb0c2a2ab401b80490cb61c6c5828673018e03ac0658121890e2492075c65d0e362c040b040c7840e0bd42cf8049067a06042e980c700e22c0401b8a0714262854501895106de179c30784c91165031e10380c7024203ac46f90228243081c17a8f2b14ea2c044f440eb81d6237c81940eb880e4172063c207200e3ffc7928407200502660238049164a026407580c700921974008800d03ce0c340c7871902563952075c04701320124592865d0022003406381e7061a0d0c0c78719035e0e9c1ee82b501e9036e10382f5006e21d410d899a818f197438e81ed00922c942b5409980922c94020865d0022081c37e850d05ea031c04c81ed0e3a048406d80eb0b8e42d438a90b923ce1bec4f940db8092060410382f5006e0044006865b0c3216a43f5845b23ce035404785370fa62e344d84099840e197437e82f50022143401b80490082003432d81e7061a0d0c0c78719035e18641d385c701ea116c04c808f019e49843e9815301b62e347e640c780922c9432e8011001a031c0f3830d031e1c6499b812b874e075a063c049164a19740f6871d02424cdc0c0837f018d048610382f504e5047630a87c081ef00dc02480f725ba2d42083c58b0ce1038e32d847c819300dc32e80110b122c22063c207212e42247a3834904d626e205cc011009200340cc865b006e117c0b340b187421b0203ac049002200346e94057840e015a023c0c700ea011c0248011001a081c064819707060f6c05882ef06620ed2058c0410022031c03a8049001a03240cb83830ec20f6c02380b1017204a432e87010b220f1a064c0e3018e02c405c80410192171a071c047018e02c405c804102521dc4171811d0eb1032602380c7016202e402081290ee20324024865d01c60f241be810703b20c1c04288850e0225cc3ae410781c60df41e5800d006e196c22d8455018e02c405c8049008e01040948771019205dc2b980750cba07cc14e81150aaa1af438e869510021d7436f870107ba19c408f802f02ca06f408387251521038e063800d006e196c22d804700821d8c34a86bd01c600dc06380b100821d8c3b080470cba1b2c07a81210e020f741e34121866219b2064c075006e01240208011001a03240c7838307b61d8408e85c725f64c8a08ec65d00220b8c2a6812b0a561672071d319053902e63138619019102c602380370092010432d80e3023a048405c86210252162c2c780b103b211f2058c0370c42197438d80490022475c2878177006e102c82a82070ba602c417783310ce102e632e8047023a1c6c071814f017202ec0b3c167151902e60a7811d008e0484008865d0a1a00dc43a871b01c6031c03a8049008204a40b9859d01721c040c181770526) (q (ReplayFast.packedGroup 6 0x12432e81d9161e0b4c5e3871915721ab4337403b8212012c0538009008e00dc024815f0082166c09485ff017207843328b51073a124435684f706a20d6c1b9803b03ce045402f87770132026c02a89ed12fa28ec4d0807f1375026e01b804902be29444c289f1134a01fc4df40998092057c4c58a6513ea270c4d4807f83ee07441cc831d0552367202fc037149e28e453180558aee098a01dc041001200445404009808e0104003865b040e002401c805500fe00ec332810904a619a402f81cd0172095c094869f0b261cd42178731093a021c8cf405f801200ec03f80370cca196c18786bc807701fc02a8009008e00dc020800d016e026c094858d0b2602b402f80d50e6200ea02fc0ad000e017c024839d09221dfc0c08098815b001c02f804902ea062c46a8098807700440048041013604a42c6807f00722a1c09f8007016e017c01b839f03da0304353803b02f603ec15c8ac504e9026e00380b700be00dc205807f001200e404d8a87069e19bc0568a7b11721a9c1228a0711f627440578ea6815b01fc004803901362a1c1a780bb006e012402081e116a2124405680e4813701fc0048039006e0124020865d011e026c5a880b909221ab40568b250219026e0048039011e001c05b805f00fe015401b809b14f622e435387d30e5a3aba05bc07f001201042cb81290cc602dc05cc0370092003432d81e1019e2d442488619193102de004807f0cc600dc32d80b716da0d4205bc07f006e0e841ce83f480ff002402480410022001c006807f033202dc06181290c4e032402f866301710326004807f016e030c01c8011009200340cc8041025207840f18197000e19a4127805b01ea06bc07c40c3802201240068199006e001c32d859700be1cc433285d90d7102de0048039016e199492582b7006e1be205bc0110092003403f8199001200e402080b7025207740f181e10c4e023c18380b90cc622e43538245091d02e601b8468816f0044024800d00fe065c00480470cba163428880b70072081c97885970b2600dc205865d040e1c0c398821b000e493401b840b13e6248424189c4816f00442c680370c76012432d8b6f027e29b41ab407f801200e402080ad00fe186c09480b9016e245a05cc04900fe05dc00480410c3604a402a80470171026632e82070e06174c04c80db048640ba05cc0370cb602e436087310bb102e600385930b2e00e401b8207175602fc365805b04a61a9c04c873505e9026632e87030ba63b0203fc041001202b401c803700920044003800d0cb6063c59280b9060e030c30c86c10d72199415d866300be03d404c81af00fd030e0208009015a0124592803901720c1c0f680550252165c2c980c301921dc40d340b9809200dc06c83c30092010400480ad164a00dc003865b017218641d383ab025207b42cb86bd0cca488c02f87d303fd032600385970b26493439782410692425205cc3c30092010400480ad164a00dc32d80570746026435c40ad8c2a2c8204cc0090cca001c0f686632446017c35380c080af00dc1fa40558012015436f8056811f026401b8387009219740474099809200444a3408f83ba078c0f0830701bd015604786df0012011c024815f040e030c17a80ad13fa24844f981fb0b02177c06490390e9e1d441a4905f13d602e402a894f03521f9443e80d101320c64180862e81a300dc4f885cf03ce27d408a86090a8d015610382f5009205d41ba80550a6d02e610382f513fa27cc2ef804902be0f9c05c85230616253a064c2070dbe0bd44f98039006e0104003851b019240cc9268597103204a41c390348193081c36f82f513e6146c02389fd0bbe00dc4f880490082001c006865b06920b34414882510ba47748d288c7018e032422f85c30252165c205924d2081032601c80370082001c821924d0b2e206482683870251031e1a485b12606097c222874b072e131c4bd40ad811e1b7c06382df0082081c056903e818f1b7c0208207206202b61e6821a811f1b7c0048047006e003432d820705ea015c2e9808f0132030c0568a5b13e60b8417291090e9e099c05c9103144a441c940939110ed02e6003865b249a101431b86630d3d02b600486df00ae030c023820705ea023c04c85210a3e273400480c3007202b405c873c81870124020865d0022143c2e08b210a1902e649080090082197405681290172185430c8720817300dc4f880390092004400680b90c4216bc0cc897513fe124408b87fc817319743b58720815b00dc0038597081649348b1408f8dbe002401c80370092173c0478b2503b23a2c38680e2813327a450986e71411015e01c80410022164c02b81290a7614bc39e408f801200e401b865b061a0c1c386898c80af012402085930252170429d4009808e0124020808f01320e9400481e7060e0cac194805703c204a405687dd02fd02b62b9865d0dfe02e43ee80ac8173081c81e902f069228a4492899f0486207a056c121020e0d2401b88752291015e186865d1a8a174438c400981320bec0478047006e012432e81d9027221d4056830300121bf402b817f018602e48a480c9018e3c2a064c2071d6a3f32063c2430f5502e605c903c8187002404c80410092023c0ee8129027210dc2ce40b99d6a3e82004c08f013201240ee8139015a0c0c02081290ae600dc08a8047155a) (ReplayFast.packedGroup 6 0xb7428e843f18fa30bc83982fb0f96051471c404d80320934146853324ae123405e91ac8097436c02590f31dbe009c872930f006d012e86790f51dbe009c872872d0dae3ff417d83010e3a159c8394049a466327a023c00701b901063348718806f00dc872403b8db2040445687fa806f00dc86740398042255201bd0ef006e41cc87a855d17862e047dc40378c9e1b6c87a403584860c045d140298db6233a008c5130b3e0022006c00707c62bea004c55f0202142a003c00d001200a4271800709ce016c008864b18a900a601480370076196c35e86b9075600340788008805300dc01d800d001210d4277400d80121b4400880090c7a131401b8049000e003432d82070d7a1ae43f5803510a2229c15b8029014e492c1e4803900960cc40d5866b09d6255c564804100e249bc04e85ad02ee19ec023804d0d8a4c1445188e91c1a2432026ca890012131401b893b149629bc2c38a66808f2904982890080830024335842d09d6003401b865b0356116c2628041040e0a143ed8763010e2fdc023819f014606844958a411202290c15582e6808f1eec4fc4035801202d40148035009a00dc32d86bd0022002431e8bab0d4e138c023404d806e196c35c86bd075600d40e48879002200240248041000e19bc271926f0d421d8c0438ead1df22e047694035801200dc006865b006a2c5422d4035809a00dc006800901e618f432d86bd0d721fac1d58041000e081c02886a709c630443369263007203d45d6820305121d7401a8087157a01cc3de837b04ce27ba028c04d001219bc271800901e618f401b865b0d7a1ae43f583ab00220104003800d040e3044336803901ea2eb410182890eba021c77c8ed31dda2af418080fc809b002407980a7006e196c35e89ad11e603a447989ad0012196c10386a709c6268c3408035009a19ec4e587da809b001c0068207050d00a600880090c96485419d8ab6802300243688029001218f401b80490022196c35c86bd0fd60eac02681d9053a0adc028813f0e162a4a01ac91911ea00d44cb4051801218f45368a92809b00a4024801108722c92023c03700920044003800d0cb61ae435e887907560d440e48199031e49bc99b4029805200ee3688008805300ec01480090c7a00dc02480410022003432d86b90d7a0eac3b88561008e2f1c273845b0b8e0142023c0370cb61ae435e83ab001218f43b8870b24c22a9a01dc0110052050c01d80370012003436a84ed019e06e40048037038900ee008802902860cb400480370c7a196c35c8a6d154d00a6004864b005200ec1e8815c807700dc02481db03b2002414e81c4805304c402481db025e076432e80290e42017c00480370cb61b5435c4029806e21d4004863d0092010432e80070cb602143958ab10d7a21e414e81c9056e227c271926f0d4220b43b180748013012402080110012014c014804d0076050c0a885e8807700ec004804100ae174403d8047025101ee31d932900f5015e03f8056808f014c32e804d0012169c38e80470b2a02ac0fc817f0ad6052c180915e80ff014c32e804d0012169c38e803b008e0044003926101660564958816b0dfe16640bf8119249a0c3c0a58aef22bd01ee0248011001a04d430c928e809b00ec01b865b009a0d5a03ac07302810136004832d005201240208011001a0e9c1838151025e04a430c81990322042432a402980a6002432e8029009a0cec38c871d074e01ea026c029006e014c01d804900820044006865b105e013403a8129011e050c0cc861906ad01d6004859b0b32066a026c0090082081c08484a3009a04a42cd80d6809b014c014882f01260022014c053001201240208011009a1654094817103ba00a2026c009009a01d490a815b159d01d632e80470012013419d86fd040e012c199833702fe3c6489a80cb0fcd013602980110cba1434004803700920104006865b009a166409480bb03ba0b4c0a1832d150e16a4360404d8012010403a83c307960f440268acf025101d6029803b006e004432d83bd00bf00dc024865b03ba076c2074053801200dc02480410022003432d858f0252188430a861f03321244360403b801200dc02480410022003401d858f0252188430a8b5100a312440cc403b8012012402080110076166409481e1013e014c014815680770024023803700920104008800d0076014401c859b025217fc03a81e1013e06645a88ab90c32017c16985a680bf00dc0248b51011a029c32e872107460224183835b06f6045402f87770132026c02a8a3b0e822862028c03b001200dc02480410cba004400680510e3a1c6419683a7060e2dbc0ec8b0f178e18640c78089025206bc0a880f680a300dc024800d00fe01440ef80d480a301fc1d1805080ff0024028832d1d1606da028c04700922d0c03f803b001219740288a2114c2020453586fd14a61b84065408194c2197437f80b080a301245a1803b006e21d40048041040e2a6409480bb00ea078404f8a8d011a02040288969158e082c890407f806e21d409e8a12807700ec084804b0012011c01b804900821974003800d0cb601fc0f3871d015a1b041ce84f706a21bfc1ba8373015e062c0f080bf08be04a49218595100605fc0398f92815f00dc01d804b001200340678ab90ce102b601b80490bb214942488b5080ff00ec02580370012)))) (q (q (ReplayFast.packedGroup 6 0xac02780110abe1c5468240118056364468287950e2a0b7c42f884b002245ea028c6db0aba0f8498380ac809f013c2ae802d087600a443a81030231013e02783b301ca0c048878fdd22ba450408b8051020a020a072c04f005a03947fe8fdc81cb2bf42a1828d093e00b421d83e1024e00d4081803f027e443c072915c827f34143ca834510be2d843639132809f00b409f830122ba013c0168c27228104fe02d813f011f443c77e808f22b904fe0168ffc82570ce41748d910da204aa027c04f0671016e7ee8ffb1d62016c7e7411b883a046a09ec2d1265904e61f08139023a450209dc5b716ca0d2c42d91c511922b4209cc0b922b900462af840d250e104424f8010825b1b6405c404d825a0f8400c804d002904d636b83b8821b0f9c086413188fe07d2097c657268504ae294896481ff2ce407f40cf87ca033a094d1510dae454a048c51f0121046e081811a82472c8c04b8a3f0672022436c92090235013e2108c2b164610ec36786d11b22152c2ab8457009e04a422083fd270217e4001881d1b5e046608c803482431b6c08188ce823f00c4204411d820a2d7a08dca7f0b76259a08cc49f0b6e47aa08bc34d0885045605d914a819b033477a410d93062bd428e915680d30764034409f813e3afa078c02d01dd027e078809e81d703ac077c791100a03ba066cf69019a450a042c795109646ac04291ae82131e5442f8467239a3b42083cbc3101642a48e7919481fb0d1c07dc791162620a416740a395ca0b7c05140f98ebe450a07bc69b19561e0a07ac027005a3b3a079c22f235d03c611c82310f5503be141822b273903ae11b8231101e221a074c0271d5503961d98083a6c620541f0828d007e127c99380831ec9038e05c9146813f0b7404f40e1a5960d1c9c740df80563a8206ec0a91f89036e013802b1d4903660138ea68127009c77f4073820202ba02fc5310845015e425889b1669014686b8b8f204100461f88011088d00d602f8051006e015c03980350b62433404990eb05be0364055c0270d99024e1ef86d7017202aa01ac0370a0e024c01a85b10766036c31a8ed9198e3b1201ac3b321aa3b9483c81a50069036e01382430d9a2d0416f901280e742ec85f8507012641ac016830100e6404206ccedd01ab36942f787d8818f09ac0d9405780be014406390c321ce141c1d9842120ea3b8402b90f900b64342063c097019642fc055c7cf202d024e1d9842100ad017e04984f100a200dc02f90bd249e432c6fa891f0156438416f836b238e477c42d88131052209428c8515088e477446380c68157432c86c804720de0c045c0929525423ed204dc28d0bda2bf202fc09300a2026c01b805f01ba03542d880db0156291c06c40dd81ba16c4866828b21d60b7c28d91de81bb0f842d880db017231ec06e851b1cca4a0424f8877051a2d2c3ca40dda1aa3ad47df40db942e083424f8411239e111c42b885f236a4c949b88fbe80bf026c2788315006e017c06a8037008e029406cc68721a6237c83b40478dae011c50b85670d62218a02fc6d705ee16c402f828b15a9035e1f080b881a321cc940409b89e200dc91490bf01361b5c863851b01a64a04230846510e243148d28c7b0f063ecc1308d1c813742ec1f080b9218a119406990c70246111442d91db1b7e213a049c0510126437485e90cb21b21b6c327855d20de2bf41808edb04861eac80a4099820a00a2049c03701a2014404c90c321ee09b404990f92776434204cc0d100a200dc04c809b01ab43a4866826d2776024c875409b8db6193c2ae809b20ee2f0c7de8b8121a5026604c803681a3014406880cb21cd03461f080cb017231ec0774007800e1142034c00700d1033e00392a2819b001c53e40cb800e28ba064c00710d9030e00387b8807f001c01f40c1800e49e205fc0071a3102f60038c0a8177001c45d40b9800e4c5205bc007250902d60038d6c8167001c5d340b1800e2a8a057c007102d00560038014815b001c33040aba1fa2be483c40a584da024a051c23104722e8a04fd1af045e341204ec0271a69023e1368297011d026e2ae8105115a2bb204cd0c5104e42fa049c4650a0a144c5b492a90e9a0b445fb408fa6ae47946d6408d84da06ca028c0512192023486b802720420b74366408d9dce0ecc8764089884214c40528daf16560ff2043c00707be4c52039c7e91a090146871803700a2432487685b121ae01cc7738243010e43fc2328c672041021e2d8802703661e54130885f241e1e0a039cafd0856150c65f930280a3432487d90ed006e021c87f805100e5021e232826d21ae0d249dd88df2376440483d859f0ff501ce00383e5262a1b6488090d705be331c83d92870ad212fc0394085847a09841198d150f0501ce31292eb0ad217645784051800e0f9498a80730db20e8c60f80508103001c1f2826e80ff1a2430181c68077157c01d407b804e37a203ac55f129101ce578825d0d3501c633a8ce280bf001c36b83e12629014e130878280a308cc0a483b4809707940664037806e012c010895521c9012e025805120e6430476f90f5006e433c029805721e6016e16f803480af001c1ef86d70e5a2a8c4b6867106564d0a029c03708424392028d0f5006e141c872404b806e0ecc8724037809643d401b8b5321c900de86090e521b600dc03790cf2032) (q (ReplayFast.packedGroup 6 0x3bac013878f238a00dc75a8fc9036a420c5c380330ace44ba01fc05f007e00241f080ab05ba260405d906280bf00fc004805f05ba02aa02fc08d20bd00fe21d80310012027a01bc43b006a00dc00480e1186e3f2484191cf225d00de21d8035006e00fc1a3802701f500fe21d803100120f840518f1501763c5a01bc43b006a00dc64780e100123fcc61b91cf216100de0048c8f23390046026800900be020c8a6808900be020c8838011006e0f8401f80851ed1022603783b32271021602f808304d64ed44458fd481070ecc026805f00220214041806f242200b42d8923515f9020e02f8085001244ec2f88afd0856456404180d6810b004402f803501360f8401f8009227644247b5846704d6468c40a8d1d276a3f5a02fc04d076600c402f8eb50109017e0188011006e017c00483e1011204dc01f8eb5011e2bf42b38349012e0b7431f40979e6203c4803408fa76a3fc2044c03100be45c48218afd0856150c2b3909906021eac656823d269245ba02fc0092246415c8ca8afd0ace335c854404f869237b2018c3b3013601340048031026e013c0448467011e0d24146849f1c8a0a5c02f408f88ce46cc443822b16cd0226004834911be3d0457e85671f1d017e9da8fc8809f00441f0803f006900c6026803101360024889904515fa0b742b38cc7213500c604d800922e900461d9804f002200bc018913900de017c7ea80cd01120d34077823106a90226026910680bf00ac02f4085a76a3f1a027c34701fa00ee11c823717a500c60048011229a00248ca8c370b5642a2008c3b3276a01340048011168e4e7c00480851fad0046027939f02be002401d92291f9200440159083006244ba01dc08f0b6e0d2c0448a17041a159c24f8411274a111c01d885710b646d43f091c511920fc40b68bcd238e478c3a440898696002404488df1f5d023e0048ff7011316dc042c28d093e00ac8f5404f8012494c02740838e120f1a027d39f00123f7c89d802b22ea004484d80318062285a008c30100210026027855f17860022027c009268e013a03dc5b7069a478202dc26d1081013e004804f00f6425c8a9802d097e2f0c3af85572282016c613915c80f7013c00484f1097e32cc5e1875f276a10442ab922d020e428476b802700b634fc85b405b8d361fac197405184c2100a027cba5001212cc45e937700f60a3432b8557077501061368ef88077119c8de8ed080534b145a740098152002401480411fe100a6014803b0042025c027403b81060144015802900120214327896b007630ac32b841100b60a5c8cc84f91f12234c8a98b13006d02160048041215d020e0288009010501460048163008300a42ae86db11a2021402880410e32088c726873305e5020e84c896b22e101ee25291f880eb224c9af4029801202a403a807b020600a48a9407b815200247ea802b006a017e14b805e80eb3ad403a80a90012040c0148ff080eb00240548eb5006a0d2c03a8101250e00a49d74075801202a446f8fac80bf0d348fa404f811204aa008c1c1069616dc98f4009809e002400886db00ea3e9c04b808f1f51004602780090022035c36c867500b63ec2008c04f0012004401d80831f4d004600880e5009e00240088fb11ff23f8c026855f081a1194758841100f5013e04c804f005a0f8400886db0376025c02f40998022013c4688cc705a2088c020c6db0aba0144020840c80bf00247e8811d1fb1013e016800920163f72004c04f00220f8400486db037601d475a805f012e422a047c6db07c200440dd855d00520f9c08280ff10ea127c09d4009809e3ad4004803b212d002675a804f002200ac3ca884b212e30ac9438411093e47ac2cf80090a260fc4079404f811e025c047804f0132045c09090ca811f013c008808f01e60044027808f01124502079c0e52281022636c8088811f00ac3c88809198e0b44180808e81cb0084095404f87c2039436d80110376013c015811d022e0484869404f87c2004407286db037600ac08e87951096157446f868702062bb4286859f0a26013a072c09907ce00ac07286d902710396445826100561e5442f915f01ca457400987830d9e21e466f92d281cb4acc290903e81330c0466382d100561e444048011011f00ac10f405f904e424a008c05f002202162ae805110c5017e042805f1fb90226044841f0235017e042910f002202141f086d901724574047936300be20549939140810b004401d8eb5010748b47d8404f87e2104408f4011809e032c008404f802210ec027864f0cae016e9438b870202157c36782d50a121e0c597869d07020a3c004404f809e3ec4008804f00561b3c09190890e2a0214850404f809e00b400886cf02464504887915f010a0b9481f404f8022013c180805b1ff63f3c21582df1c4608ca027ce7310520c04027913519f240c2027ccc705be0b748344011809e10ec00880830db6025c327908b0132424a041c011009e425c2af8c2b250e3644208849f22ba35848a04011887600442ae86db005221d4081849f027600d2008c04f01ca013c041801105f603cc9438569093e06fc01582350f6503ce0158011009e1c540794011809e0044072cfcf1f623fec7fc855f18560b7c57e8d9108223ac47f18ce7253e0842008c04f0022020e84491330abe30ac9438d910822127c6b091188023) (ReplayFast.packedGroup 6 0x44dc08d914708ca02240a28c48804b003c038800f003a01e407c802512aa03068bf9181209a45f4030c2e10a3e1bb2012c4f1001201cc82690a300c200947824079801e04ac00e80790182004406a91448183255404dd145007a3bca03cc4f1001201cc81a908d00c20094779405382020302021c09b017d00ce9558ef2801f003c019815b0292010c029805d00f2417406b8eb518f63e7203cc05301ea036c03c40f5804e03d408c91cf1e2501e60ab8001232601dc788400180021f143c88829102a0b842908c4919f2044c11a807904b5036e01c805280bb3e2475a80d718f63c82029d181209a04dc0a940439ed240dc8a891532286453477a80d70072147c0138c7b2272014c7ea403380ba04ac0048039023e00cc81e903301b640e2019c0090106047c0198ef722ae010c89d40b582ba45a202ec00f0256452c81a9149019605748a2805d1de501a603482351a0901fe01392ab10be226c00087a908d609c403484531c0e01fc222400f801e00440ae80b4801f003c08280fe825f0b8429086ec81ff04ac07f812f1dea3da48a690372272453c013814c825f04bc0199033207a23ac81d4033823e043c019913e825f455c8aa8ef722762bd4611411f9ed63dbc44e8f64820b003c00480b502561b6c0048ef322863d9c89b80270295003e02c800f09e200e407fc12b01173bcc7b3802702a1003e02c800f0072461c8c28f7b228a022c8be400f8012003c013812b1de5003e00480b5001e0a2c0108141258e047c1389146816b452c8c68f812306463c045c74f01fd003e08180210db6003c0048021011604ec81a408b801200843c88829113222c408f808b02764522045c513001202d4391808b05f633e48a18105228d02d637586e905c21d3c8a3408b8db602d4097871d1c0a022a08fc02102763d9a088c01d023d006612680170031036e2d88a44813f00ac0138e9c80f70f8c33b930c80cb009c75d405f8cf2017c05083d716ea17ac46c809e805b19e405083d709720a6c2f586c10ede172a00ac51f07c205640688871005600b411b91a506c6484405f801500ca3ed2026ccd31e1d00ce28f85b102b20344732810710e221dc24f87df009a00b41f080db1d2a04fc03d840b00663b6a02ac01d0a3a16c40ac8e65076e0344083887110de118c015802d046e46943e291b504b634cc1308055044a0b443268111064e256a04ac4610311010e2338027189100f6013803e804b009c1f38147196e37843c488150f8e1e9c201826104b608ac11a8043007a344c012857709ae183422c841680a337843c492c70f8e1e9c028403fa556034442f803e80bb16c40834059812a017200cc019049a140c6438e4d00b21fb4199815480bb00641268503086639343f6805c82bb02340adc019049a140c6438e4d033a0bcc19a83b4811b006412685030e5a3934598821680bf12e41eb80a1011a017a0acc5b12455055e8b7904302a70d246e64151a28a451c5869142829f09c4099414d88da32020a5c467011242346f2810910b2040c98590cc821f119c1db410b86923ad48fa8feb05222de48c64077804e1e5443b93750a3a13d430080010f8a043c4258791119620a41a4923f00ee168416692c70e8e0bfc17e8413082a0b64132883c80ef0d245e8879110521e243d38349247e47d4963822700862444085807707d9013e138804f1d6a01f202cc2211c9a1fb402c40ff81fe013a0a4c0090196460a0a2c02d2119050e33c8db8817b01bc05e813b015203620a0cbd105a20874112413fa5563b2a09dc78f0f160d241f54139a2e2460c03780bf1d6a3fc209bc0271e0904ce89c8f010692230a093c51b024e16c45239147009a3e5c77c411b8502046c99f4131869a16dc8dd4053a396334c445846100a624da095c34900760d2463f4127869216c4940836b10ee204c8484123805604640088fe4823719d408d412180223bd2074c02b01d1047e1028220823b02a48b8404b8536012a08dc6cf19c1046601580271d51036601580d8820b1d3c6374085804e021206fc01f01bd0236325808c81bb00242f840838876020a04dc009026d02260808168806300c40448fc900123f12044c0311f8a00c40448fc31f32037428e8fc7250221dc95580111d41022601880dd1f8e0ecc04d87a480630224082911b015200c2082c1051d6a4412082c10501523ad4883411780564c3a083d2ab10ee48aa06ac5b101a9041601587a481ff47ec63740fd88fe1b3c59787c9026102260048105223a03fc278910506922e048e980fd1026158408080891192167c3a58c090ece218c88f4105819603fe004912081fb420c004907e81f701b40b740ad8db602b2078c01f092603c2079c72d0db21bf4593813281e32cbc20240ad87c619e405640e58cf2033a024c2d1009103861418f6681bf1bc4227403180624422066c34901090096012814707b1005e07680171899031628e9136814709ac062407580ea4a0a04fc5cb00d618f425b92e08137009c06f409982020222018c0312245017e02f8b0e811f1b6c00f8103001e14a404786470b82113c04bc48b0c65023e2ac808b097902362738891178d022e2168456811315843234085a3e637b2034d1f30895002e002800b0116065202fd2dd178d00fe2d885132492111201bc0270f4900ce21280688063002401f843b0062))) (q (ReplayFast.packedGroup 6 0x33482c402f80064134003c12b0006000481d800720661194017801d001e00440648eb91f36027c68391cb1bd2226428984110d0a40fa017c003207640d40088eb9004e002481c8b0d1e55003e0019034800f000c01c90348007003c0038047003a00041f08003005e01c4004803f017604e2023c02f000e000c1f080010dbe0062017c00f003a000c0038009000200bc023804902724652024c001000e000c007802f008e004407a80150dae1cb400e81350eda0b4459e871a808f00740048121229a454c89c851d008e04d409e908e80871b5c396876d084e1c62007c0070012000c00883e100021b7c07a800f003200fc0218049009602ec03b8f12809702ec8b8404987c2002401f80210d4a08ec28982770f2a21dc27a8543097647fa021c0010dbe001c1f08003001e017400c403f8176465200cc1290171003e0178019000e004400180f5001200fc021851d001e01dc026400f800e0024008800301ea006401f802f00861474000800f1f12011c79f80490595010e7b8814f22d900fe7c180cd232100660038011000603d40048f69229e45341388039029a04ca001c0070002000c017801902560f8460780bb22810066000812b002f00241f080bb22b1000e0038011002e00640018001002a04ac000803f004e010c28e80d0808745043b685b1246a218a01fcef9108e3bc2001c12b0012000489d800322aa015c8ac402f8072001a00cc00701ae005e0038011007204ac0048019005e009c95580171096147466d88111ed900be749810f1de100660018f6b00fe455200bcf6522762c3489e4007800e460c00086d7000e010c00a872d0eda1c6c38c82fb060a150c8518043003a00041258007228648fc5c088231fca1f3400c81251e09005600e824b040a0444112824705d9001e0958017005e010c00a91450a0603541408007108e451a00ac0170086000400a8fd31492222a00ac01d00aa093400a401780863bcc013801d002e451401f80c501a1005e7798027003a00041f286d9002e038c000801d020214fc89b86d916bd005e00086d907ca009c84692ab1096226c05c9147002e44dc59a914a802f14fc02881030515005600a80168033140c102828100c60064076804a808701648a1804300be45f47bc9161230601dc0ae8f0480bf45840a48f7922fe11b47bc9143069209c4461804e80b3010c02c812b1ece44dc087914480b30164040800080af4aac02b4059808604ac7b39137228e0164423914480b3119c02c80892295016600086d908ce051427f810902064332021c12b008601641ef811500010166095914680ab092417540438256010c33d80012296023404540438cf60084000853f236e14c408087bf249a138c9c0849b0962190c2fb8ac30add00ce0158796801f3de40088e96800f44dc0418ef0800745140418ef68003003c054800f000e1ad433b8001206a4154829815d0196019475d904f01fa4aac820813b00062e22000c00f000e1ad40ad80550066010c00780070cee016402f800300023c1c45b80d8800300043ca8b63230d017e0198043001e02f4783813a80b300cc021800f000e1ad49168eb51e7a017c78f4055801e001c35a815b0066003c00380fd0692459c0498dcc8067010c00780070d6a19dc8a59149228a057407e851f1de600cc89b8107115e16d403690cc8087003c003807b0d6a19ec02986db02b6042c0138f0c800f003c054800f000e015402c867900864144829904f18820de41a486ed24020b442da8c87202e019407d4043801e001c02a80590086019c33c8eb500c204bc8c388b71fd1018633c8fe7116e4612021c00700aa056c0214059801e02a4003800f00b2410482880e702b63cbc03280cc80b30154003800f00b2039c8b2916700c2458a02cc00700aa010c02c80b4808701a47bf918b00863c2a034c2e100f2158c28f8f7b1e0e01a203ccf090692009c5e84055800e003c02a800900f202b482a4079801202b48c6812f231d015600780550012039c056916880df08e409d4055801e002400380ad02b646347c08f0d00870d240424007801e010c0298055021a019c03780dd000d01be02991450cf2289445784b926e23f4a02ac0a901ce44da021c00f0086014e00480ad2295010e0549035001e02a40ad8f67228a45248a38ef304e2041c445859f01423f4a012c0dd017d00561f28052801f003c0128043002a048c06d801d027600248a891391faa045c8a6401580860094007806f00aa04ac0418015013e40e44c180d0802b046c0418079002a456c77d809d227d005600e8127002901e689d80e922ae48948aa405582560152037c12b00f1010e012800f008601bc01c80710182450a037c01d0012460c8a1806f1fc9010e00780430135035e00e8954813700e400e812b228a035404d406f812e01bc06f4043804a003c095804280df002436d808f0ab21dac145872105f6345a021c0091fa6452c0158297011e0a2c8fa4025801e007401280d701f2036c00880bf00de010c8b7904322d6047478082e10a3e473c165909880df44e4037914c81b7450c8c0904d22c2148417091810236036a07cc0092306450c8c0904d22c2032c29082e101b71bb48bf40d7804a003c095811b00f2007402a80bf01ba40cc89f80152275015603c9149206a451402a913680f300248a490352296) (q (ReplayFast.packedGroup 5 0xc05483e103661e441368805000e453c00c9291206d001e0018001000a03ac01b8027015200241f0914d1ed606cc3ca826104da217c8aa80170cea02e4009879f008a31ec43c8760800b000c05480110002002477b81210b623bf400280331d460034020888a800b002405480111dee2f0c8e7854308e63b22000c00300120004018910919664ed43af84111dd2440c811851d25562eea001c003000e0f8c005914b0cf202c48a4851b000a3f4c015898f01f64332005c00700a64512003c0070006450c005914b001e16c439680a5228e0f1c20890350a3a4dea007c5b12292034c5238461228e19d404890348017450c0038003228a0f9400586d9229602e40529146801745141f28007000645248a586db0172451c13680752069001628d806b0285000e89b8001000600c4002802b052e002c8a1800f228e1594070400b800a00ac0079147001600348a2400b801e451c00583df0259003e000800300623294002400b8002000c0188005052e086c5b88193228e09ac0788f66800b3f4c001c003001e001c00291370016451c00a826d206a029c43f80a107ae3d9c2cf846100fa028c866887f014212e413f81850036096a002d137003a003c0029143007a0354779401d8006451200dc2910f6d003e003800f226d003659f87950f22003200ac0c710fe3d9a007c0af01d63d9a006c49f10be205404a80f68007452c056800d226e001436d8087000614c407940038036003c00f8002801f31ac2b08099004614b40ec92ee8007001c96d80ef000500360659137001a00040038073028a023c01a878b234a016c8a3400d81961b6c0069137000214fc29891b7020604042308765006a05141f785f70e060b440078d252046441c014910a801f3d5c7b4827f0261003689b83e5001a31ac04c80b325de1d943ec8022801b00040a280b7001a0bdc17a82891eae0d14478827f18a10036077800780024412001c0011eae0d140558e928003000c054801d0002001c75a8fea80030084000800d002a003c001402180020394001400f89720a6c01681df16a1003600180a90006003c33d8001004200341a4803b021500860078003000200348a5400f800602a4007801d20a9003e00180a90042003c00080030cf2030c0679169231a3e048c4846d00ee013a010c01d0042003c8c68f8104e201bc97c401d8006030c000400f800602a4003c0030002030c8a54003801e0f840008007000604ac05d903e801f04ac0074007807200740038003005e40dc01f9043004a3ad47ce403f800200e400a801d0006001c01786a5012e14d4021905c8073000c0038f31005e004475e8027206e) (ReplayFast.packedGroup 1 0x958001000600240548005000e45648a98027001a06cc136915c800f00040028243004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41897 : (runProg 6 (evenMask 217) (s41897,get4 s41897 0) p41897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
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
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h2 h5 h9 h19 h21 h50 h51 h57 h61 h67 h74 h83 h85 h89 h114 h116 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u52 := (R u51 (R u49 (R u19 Z2579 19) 49) 51)
  have u55 := (R u51 (R u49 (R u19 Z2588 19) 49) 51)
  have u59 := (R u51 (R u49 (R u19 Z2590 19) 49) 51)
  have u35 := (R u51 (R u49 (R u19 Z2591 19) 49) 51)
  have good : Claims4 f s41897 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3491,(R (R Z7177 u74 74) u89 89),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4470,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1761 u114 114),Z5233,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2402 48),Z6318,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z275,Z3721,Z7312,Z275⟩,⟨Z1140,Z4735,Z1140,Z1140⟩,⟨Z1957,Z5541,Z1957,Z1957⟩,⟨Z2750,Z6641,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z4014,(R Z7486 u59 59),(R u65 Z447 65)⟩,⟨(R u19 Z1374 19),Z4905,(R u19 Z1374 19),(R u19 Z1374 19)⟩,⟨Z2119,Z5865,Z2119,Z2119⟩,⟨(R Z2996 u114 114),Z6840,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z654,Z4218,(R Z7773 u35 35),Z654⟩,⟨(R u96 Z1560 96),Z5068,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),(R Z6133 u35 35),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7007 u35 35) u59 59),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3553,(R (R Z7200 u59 59) u74 74),(R u65 Z71 65)⟩,⟨(R Z932 u114 114),Z4530,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u116 Z1847 116),Z5264,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2434 112),Z6381,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z297,Z3827,(R Z7360 u59 59),Z297⟩,⟨(R u32 Z1203 32),Z4763,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2001 u55 55),Z5661,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2783 u114 114),Z6734,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z533 u9 9),Z4070,(R (R Z7537 u35 35) u59 59),(R Z533 u9 9)⟩,⟨(R u32 Z1426 32),Z4930,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2156,Z5970,Z2156,Z2156⟩,⟨(R Z3051 u115 115),Z6893,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z679,Z4274,Z679,Z679⟩,⟨(R u96 Z1602 96),Z5126,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u61 Z2301 61),(R Z6194 u74 74),(R u61 Z2301 61),(R u61 Z2301 61)⟩,⟨Z3339,(R Z7050 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3632,(R (R Z7248 u35 35) u74 74),(R Z164 u2 2)⟩,⟨(R u19 Z991 19),Z4606,(R u19 Z991 19),(R u19 Z991 19)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5309,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2476 112),(R Z6533 u35 35),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z335,Z3864,Z7403,Z335⟩,⟨(R u96 Z1242 96),Z4799,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2023 119),Z5724,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6761 u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R Z563 u67 67),Z4116,(R (R Z7695 u59 59) u89 89),(R Z563 u67 67)⟩,⟨(R u61 Z1479 61),Z4964,(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨(R Z2188 u74 74),Z6037,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u61 Z3109 61),Z6925,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z735,Z4342,Z735,Z735⟩,⟨(R u96 Z1644 96),Z5163,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2334,Z6237,Z2334,Z2334⟩,⟨Z3397,(R Z7080 u59 59),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3672,(R Z7275 u74 74),(R Z192 u67 67)⟩,⟨Z1095,Z4682,Z1095,Z1095⟩,⟨Z1924,Z5478,Z1924,Z1924⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6574 u35 35),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩⟩,⟨⟨Z372,Z3883,Z7450,Z372⟩,⟨Z1317,Z4854,Z1317,Z1317⟩,⟨(R u112 Z2065 112),Z5812,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,Z6786,Z2958,Z2958⟩⟩,⟨⟨Z621,Z4174,(R Z7733 u35 35),Z621⟩,⟨(R u32 Z1522 32),Z5011,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2231,Z6072,Z2231,Z2231⟩,⟨(R Z3207 u125 125),Z6954,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z765,Z4406,Z765,Z765⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5208,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2361 48),Z6276,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3446,Z7132,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R Z7181 u74 74),(R u65 Z23 65)⟩,⟨Z883,Z4486,Z883,Z883⟩,⟨(R Z1812 u115 115),Z5241,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2406 48),Z6330,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z282,Z3759,(R Z7318 u59 59),Z282⟩,⟨(R Z1144 u85 85),Z4740,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1962,Z5592,Z1962,Z1962⟩,⟨(R (R Z2757 u50 50) u53 53),Z6680,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4030,(R Z7515 u89 89),Z472⟩,⟨(R (R Z1408 u83 83) u89 89),Z4912,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2130,Z5871,Z2130,Z2130⟩,⟨Z3028,(R Z6851 u35 35),Z3028,Z3028⟩⟩,⟨⟨Z659,Z4228,(R (R Z7780 u35 35) u59 59),Z659⟩,⟨(R u32 Z1574 32),Z5072,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),Z6142,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,(R Z7014 u59 59),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3560,(R Z7207 u74 74),(R u1 Z99 1)⟩,⟨(R u19 Z942 19),Z4542,(R u19 Z942 19),(R u19 Z942 19)⟩,⟨Z1853,Z5277,Z1853,Z1853⟩,⟨(R u48 Z2456 48),Z6391,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z305,Z3831,Z7370,Z305⟩,⟨(R u32 Z1212 32),Z4770,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z5678,Z2007,Z2007⟩,⟨(R u119 Z2816 119),Z6740,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z539,Z4082,(R Z7544 u59 59),Z539⟩,⟨(R u96 Z1440 96),Z4935,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2164,Z5992,Z2164,Z2164⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z6903 u74 74),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z694,Z4290,Z694,Z694⟩,⟨(R u96 Z1606 96),Z5138,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2306,(R Z6205 u74 74),Z2306,Z2306⟩,⟨Z3372,Z7058,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z180,Z3639,(R Z7254 u74 74),Z180⟩,⟨Z1029,Z4620,Z1029,Z1029⟩,⟨Z1899,Z5368,Z1899,Z1899⟩,⟨(R u112 Z2480 112),Z6541,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z342,Z3870,(R Z7409 u59 59),Z342⟩,⟨Z1255,Z4808,Z1255,Z1255⟩,⟨(R u48 Z2035 48),Z5738,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2864 u55 55),(R Z6768 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z586,Z4126,(R (R Z7702 u35 35) u89 89),Z586⟩,⟨(R u61 (R u21 Z1484 21) 61),Z4970,(R u61 (R u21 Z1484 21) 61),(R u61 (R u21 Z1484 21) 61)⟩,⟨(R (R Z2214 u35 35) u59 59),Z6042,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨(R u61 (R (R Z3130 u53 53) u57 57) 61),Z6932,(R u61 (R (R Z3130 u53 53) u57 57) 61),(R u61 (R (R Z3130 u53 53) u57 57) 61)⟩⟩,⟨⟨Z739,Z4358,Z739,Z739⟩,⟨(R u96 Z1648 96),Z5178,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2343,Z6253,Z2343,Z2343⟩,⟨Z3418,Z7088,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3680,(R (R Z7290 u59 59) u74 74),(R u65 Z231 65)⟩,⟨(R u21 Z1100 21),Z4698,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1933,Z5498,Z1933,Z1933⟩,⟨(R u116 Z2674 116),(R Z6592 u35 35),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z378,Z3974,(R Z7456 u35 35),Z378⟩,⟨Z1333,Z4868,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z5816,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6795 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4190,(R (R Z7739 u35 35) u59 59),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z5046,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨(R (R Z3236 u55 55) u59 59),(R Z6984 u89 89),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨Z769,Z4422,Z769,Z769⟩,⟨Z1723,Z5214,Z1723,Z1723⟩,⟨(R u112 Z2375 112),(R Z6288 u59 59),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3454,(R Z7142 u35 35),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R Z7188 u74 74),(R u65 Z31 65)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4502,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z5256,Z1818,Z1818⟩,⟨(R u48 Z2410 48),(R Z6357 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z289,Z3763,(R Z7346 u89 89),Z289⟩,⟨Z1148,Z4749,Z1148,Z1148⟩,⟨Z1968,Z5603,Z1968,Z1968⟩,⟨Z2769,Z6716,Z2769,Z2769⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4052,Z7523,(R (R Z483 u2 2) u9 9)⟩,⟨(R (R Z1412 u83 83) u89 89),Z4921,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2135,Z5895,Z2135,Z2135⟩,⟨Z3037,Z6860,Z3037,Z3037⟩⟩,⟨⟨Z666,Z4238,Z7798,Z666⟩,⟨(R u32 Z1578 32),Z5100,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),(R Z6172 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3325,Z7028,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3613,(R (R Z7213 u59 59) u74 74),Z146⟩,⟨(R u51 (R u19 Z946 19) 51),Z4566,(R u51 (R u19 Z946 19) 51),(R u51 (R u19 Z946 19) 51)⟩,⟨Z1859,Z5290,Z1859,Z1859⟩,⟨(R u48 Z2465 48),(R Z6501 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z318,Z3848,Z7378,Z318⟩,⟨(R u32 Z1219 32),Z4775,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2015 119),Z5700,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2827 119),(R Z6746 u59 59),(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z545,Z4092,Z7558,Z545⟩,⟨(R u96 Z1450 96),Z4953,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2170,Z6002,Z2170,Z2170⟩,⟨(R u116 Z3086 116),(R Z6909 u74 74),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z706,Z4310,Z706,Z706⟩,⟨(R u32 Z1629 32),Z5142,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u61 Z2312 61),(R Z6221 u74 74),(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3378,(R Z7066 u59 59),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3656,(R (R Z7260 u35 35) u74 74),Z184⟩,⟨(R u116 Z1035 116),Z4646,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1906,Z5432,Z1906,Z1906⟩,⟨(R u112 Z2484 112),Z6557,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3874,(R Z7437 u89 89),(R Z349 u67 67)⟩,⟨Z1307,Z4827,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z5745,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6772,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z600,Z4142,(R Z7709 u89 89),Z600⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z4984,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2223,Z6048,Z2223,Z2223⟩,⟨(R u61 Z3165 61),Z6939,(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z746,Z4374,Z746,Z746⟩,⟨(R u96 Z1652 96),Z5185,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2347 u125 125),(R Z6258 u35 35),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3432,(R Z7118 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z247,Z3701,(R Z7298 u35 35),Z247⟩,⟨(R u21 Z1105 21),Z4714,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1946,Z5507,Z1946,Z1946⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6609,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z386,Z3984,Z7463,Z386⟩,⟨(R Z1355 u89 89),Z4881,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨Z2979,(R Z6829 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z645,Z4198,(R Z7746 u59 59),Z645⟩,⟨(R u96 Z1546 96),Z5057,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R Z3260 u125 125),Z6993,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z774,Z4438,Z774,Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5218,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),(R Z6307 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3460,(R Z7150 u59 59),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3527,(R Z7194 u74 74),(R u65 Z64 65)⟩,⟨Z923,Z4514,Z923,Z923⟩,⟨(R (R Z1843 u35 35) u52 52),Z5260,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2430 112),(R Z6366 u35 35),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z293,Z3816,Z7354,Z293⟩,⟨(R u119 Z1184 119),Z4755,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1972,Z5645,Z1972,Z1972⟩,⟨Z2776,Z6724,Z2776,Z2776⟩⟩,⟨⟨Z519,Z4062,(R Z7529 u59 59),Z519⟩,⟨(R u32 Z1419 32),Z4926,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2142,Z5956,Z2142,Z2142⟩,⟨(R Z3046 u115 115),(R Z6881 u59 59),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z670,Z4258,(R Z7810 u59 59),Z670⟩,⟨(R u32 Z1582 32),Z5107,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2286 112),(R Z6178 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,(R Z7039 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z160,Z3617,(R (R Z7241 u74 74) u89 89),Z160⟩,⟨(R u51 (R u19 Z956 19) 51),Z4582,(R u51 (R u19 Z956 19) 51),(R u51 (R u19 Z956 19) 51)⟩,⟨Z1866,Z5304,Z1866,Z1866⟩,⟨(R u112 Z2472 112),(R Z6516 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z328,Z3860,(R Z7395 u59 59),Z328⟩,⟨(R u96 Z1235 96),Z4779,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2019 119),Z5712,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z6753 u74 74) u89 89),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z557,Z4104,(R Z7689 u89 89),Z557⟩,⟨(R u96 Z1457 96),Z4959,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2184 u74 74),Z6020,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3094,Z6918,Z3094,Z3094⟩⟩,⟨⟨(R Z720 u74 74),Z4326,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1638 32),Z5146,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2326,(R (R Z6226 u59 59) u74 74),Z2326,Z2326⟩,⟨Z3392,Z7074,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3665,(R Z7267 u74 74),(R Z188 u67 67)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4662,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1919,Z5459,Z1919,Z1919⟩,⟨(R u113 Z2516 113),(R Z6564 u59 59),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z354,Z3878,(R Z7444 u35 35),Z354⟩,⟨Z1313,Z4848,Z1313,Z1313⟩,⟨(R u48 Z2050 48),Z5785,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),(R Z6782 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z614 u74 74),Z4154,(R (R Z7716 u59 59) u89 89),(R Z614 u74 74)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5002,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2227,Z6064,Z2227,Z2227⟩,⟨Z3203,Z6949,Z3203,Z3203⟩⟩,⟨⟨Z761,Z4390,Z761,Z761⟩,⟨(R u96 Z1656 96),Z5194,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),Z6264,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3437,(R Z7123 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z267,Z3708,Z7304,Z267⟩,⟨Z1134,Z4730,Z1134,Z1134⟩,⟨Z1953,Z5537,Z1953,Z1953⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6624 u59 59),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z403,Z3998,Z7471,Z403⟩,⟨(R Z1359 u74 74),Z4900,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5859,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R Z6834 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z650,Z4210,(R Z7761 u59 59),Z650⟩,⟨(R u96 Z1556 96),Z5063,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z6114,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7001 u35 35),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4454,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1753,Z5225,Z1753,Z1753⟩,⟨(R u112 Z2389 112),(R Z6313 u35 35),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R Z7165 u59 59),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7178 u74 74),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4474,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1762 u114 114),Z5235,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2403 48),Z6320,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z276,Z3724,Z7313,Z276⟩,⟨Z1141,Z4736,Z1141,Z1141⟩,⟨Z1958,Z5580,Z1958,Z1958⟩,⟨Z2754,Z6642,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z450 65),Z4018,(R Z7512 u89 89),(R u65 Z450 65)⟩,⟨Z1396,Z4906,Z1396,Z1396⟩,⟨Z2122,Z5866,Z2122,Z2122⟩,⟨(R Z2997 u114 114),Z6841,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z656,Z4220,(R (R Z7774 u35 35) u59 59),Z656⟩,⟨(R u96 Z1561 96),Z5069,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),(R Z6134 u35 35),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7009,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3555,(R (R Z7204 u74 74) u89 89),(R u1 Z89 1)⟩,⟨(R Z933 u114 114),Z4534,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1848,Z5265,Z1848,Z1848⟩,⟨(R u112 Z2435 112),Z6384,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z298,Z3828,(R Z7362 u35 35),Z298⟩,⟨(R u32 Z1206 32),Z4767,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2002 u35 35) u55 55),Z5662,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R Z2785 u114 114),(R Z6737 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z535 u9 9),Z4074,Z7539,(R Z535 u9 9)⟩,⟨(R u32 Z1430 32),Z4932,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2158,(R Z5986 u89 89),Z2158,Z2158⟩,⟨Z3052,Z6896,Z3052,Z3052⟩⟩,⟨⟨Z680,Z4278,Z680,Z680⟩,⟨(R u96 Z1603 96),Z5127,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u61 Z2303 61),(R (R Z6198 u35 35) u74 74),(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3341,(R (R Z7051 u59 59) u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3633,(R Z7249 u74 74),(R Z165 u2 2)⟩,⟨(R u19 Z992 19),Z4610,(R u19 Z992 19),(R u19 Z992 19)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5310,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R Z6534 u35 35),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z336,Z3866,Z7404,Z336⟩,⟨(R u96 Z1244 96),Z4802,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2025,Z5727,Z2025,Z2025⟩,⟨Z2840,(R (R Z6762 u59 59) u74 74),Z2840,Z2840⟩⟩,⟨⟨(R Z564 u67 67),Z4118,(R (R Z7697 u35 35) u89 89),(R Z564 u67 67)⟩,⟨(R u21 Z1480 21),Z4965,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨(R u61 Z3115 61),Z6927,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z736,Z4346,Z736,Z736⟩,⟨(R u96 Z1645 96),Z5164,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2336,Z6238,Z2336,Z2336⟩,⟨Z3399,Z7085,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3674,(R (R Z7276 u59 59) u74 74),(R u65 Z221 65)⟩,⟨(R u21 Z1096 21),Z4686,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1925,Z5479,Z1925,Z1925⟩,⟨(R u116 Z2671 116),(R Z6581 u35 35),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z374,Z3884,(R Z7451 u59 59),Z374⟩,⟨Z1324,Z4857,Z1324,Z1324⟩,⟨(R u112 Z2067 112),Z5813,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,Z6788,Z2959,Z2959⟩⟩,⟨⟨Z622,Z4178,(R Z7734 u35 35),Z622⟩,⟨(R u32 Z1523 32),Z5022,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2232,Z6074,Z2232,Z2232⟩,⟨(R Z3208 u125 125),Z6956,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z766,Z4410,Z766,Z766⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2362 48),Z6282,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3447,(R Z7135 u59 59),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R Z7183 u74 74),(R u65 Z28 65)⟩,⟨Z894,Z4490,Z894,Z894⟩,⟨(R (R Z1814 u67 67) u115 115),Z5242,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2407 48),Z6338,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z283,Z3760,(R Z7343 u89 89),Z283⟩,⟨(R Z1145 u85 85),Z4744,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1963,Z5597,Z1963,Z1963⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6682 u59 59),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z4034,(R Z7517 u89 89),Z475⟩,⟨(R Z1409 u89 89),Z4913,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2131,Z5872,Z2131,Z2131⟩,⟨Z3031,(R Z6853 u35 35),Z3031,Z3031⟩⟩,⟨⟨Z660,Z4230,(R Z7788 u35 35),Z660⟩,⟨(R u32 Z1575 32),Z5077,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),Z6149,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3321,Z7017,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z100 1) 19),Z3561,(R Z7208 u74 74),(R u19 (R u1 Z100 1) 19)⟩,⟨(R u51 (R u19 Z943 19) 51),Z4546,(R u51 (R u19 Z943 19) 51),(R u51 (R u19 Z943 19) 51)⟩,⟨(R u116 Z1854 116),Z5280,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2457 48),(R Z6494 u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z308,Z3832,Z7372,Z308⟩,⟨(R u32 Z1215 32),Z4771,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2009 119),Z5679,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2821 119),Z6741,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z541,Z4086,Z7547,Z541⟩,⟨(R u96 Z1444 96),Z4936,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2165,(R Z5994 u35 35),Z2165,Z2165⟩,⟨(R Z3078 u52 52),(R (R Z6906 u74 74) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z695,Z4294,Z695,Z695⟩,⟨(R u96 Z1607 96),Z5139,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u61 Z2307 61),(R Z6206 u74 74),(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨Z3373,(R Z7059 u35 35),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z181,Z3641,(R (R Z7255 u59 59) u74 74),Z181⟩,⟨(R u116 Z1030 116),Z4634,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1900,Z5414,Z1900,Z1900⟩,⟨(R u112 Z2481 112),Z6542,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z346,Z3871,(R Z7434 u89 89),Z346⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4811,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5742,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6769,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z588,Z4130,(R (R (R Z7703 u35 35) u59 59) u89 89),Z588⟩,⟨(R u61 Z1485 61),Z4972,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨Z2217,Z6044,Z2217,Z2217⟩,⟨(R u61 (R (R Z3131 u53 53) u57 57) 61),(R Z6935 u89 89),(R u61 (R (R Z3131 u53 53) u57 57) 61),(R u61 (R (R Z3131 u53 53) u57 57) 61)⟩⟩,⟨⟨Z740,Z4362,Z740,Z740⟩,⟨(R u96 Z1649 96),Z5182,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2344 u125 125),Z6254,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3420,Z7090,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3684,Z7293,(R u65 Z233 65)⟩,⟨(R u21 Z1101 21),Z4702,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1934,Z5501,Z1934,Z1934⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z6594 u35 35) u59 59),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z379,Z3976,(R Z7458 u35 35),Z379⟩,⟨Z1348,Z4871,Z1348,Z1348⟩,⟨(R u112 Z2074 112),Z5834,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6799,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4192,Z7741,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1533 32),Z5053,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2238,Z6090,Z2238,Z2238⟩,⟨(R u119 Z3254 119),(R Z6985 u89 89),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z771,Z4426,Z771,Z771⟩,⟨(R (R Z1733 u33 33) u50 50),Z5215,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6293,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3455,(R (R Z7143 u35 35) u59 59),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,(R (R Z7191 u74 74) u89 89),(R u65 Z32 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4506,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1831,Z5257,Z1831,Z1831⟩,⟨(R u48 Z2411 48),Z6361,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z290,Z3764,(R Z7348 u89 89),Z290⟩,⟨(R u21 (R u19 Z1149 19) 21),Z4750,(R u21 (R u19 Z1149 19) 21),(R u21 (R u19 Z1149 19) 21)⟩,⟨Z1969,Z5618,Z1969,Z1969⟩,⟨Z2770,(R Z6720 u89 89),Z2770,Z2770⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4054,Z7524,(R (R Z484 u2 2) u9 9)⟩,⟨Z1413,Z4922,Z1413,Z1413⟩,⟨Z2136,Z5934,Z2136,Z2136⟩,⟨Z3038,(R Z6861 u59 59),Z3038,Z3038⟩⟩,⟨⟨Z667,Z4242,Z7800,Z667⟩,⟨(R u32 Z1579 32),Z5101,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2280 112),(R Z6174 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3326,(R Z7034 u59 59),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z150,Z3614,(R (R Z7238 u74 74) u89 89),Z150⟩,⟨(R u19 Z953 19),Z4570,(R u19 Z953 19),(R u19 Z953 19)⟩,⟨(R u116 Z1860 116),Z5293,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2467 48),(R Z6502 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z320,Z3854,Z7380,Z320⟩,⟨(R u32 Z1221 32),Z4776,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,Z5704,Z2016,Z2016⟩,⟨(R u119 Z2828 119),(R Z6748 u74 74),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z548,Z4094,(R Z7559 u59 59),Z548⟩,⟨(R u96 Z1451 96),Z4956,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2176,Z6004,Z2176,Z2176⟩,⟨(R u116 Z3087 116),(R Z6912 u74 74),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z707,Z4314,Z707,Z707⟩,⟨(R u32 Z1633 32),Z5143,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2313,(R Z6222 u74 74),Z2313,Z2313⟩,⟨Z3385,Z7068,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z185,Z3658,(R (R Z7262 u35 35) u74 74),Z185⟩,⟨(R Z1036 u83 83),Z4650,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1907,Z5445,Z1907,Z1907⟩,⟨(R u112 Z2485 112),Z6558,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3875,(R Z7439 u89 89),(R Z351 u67 67)⟩,⟨Z1310,Z4831,Z1310,Z1310⟩,⟨(R u48 Z2045 48),Z5746,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6774,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z601,Z4146,(R (R Z7710 u59 59) u89 89),Z601⟩,⟨(R (R Z1515 u89 89) u125 125),Z4985,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2224,(R Z6058 u89 89),Z2224,Z2224⟩,⟨(R u61 Z3167 61),Z6941,(R u61 Z3167 61),(R u61 Z3167 61)⟩⟩,⟨⟨Z747,Z4378,Z747,Z747⟩,⟨(R u96 Z1653 96),Z5186,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2348,(R Z6260 u35 35),Z2348,Z2348⟩,⟨Z3433,(R (R Z7119 u35 35) u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z261,Z3703,Z7299,Z261⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨Z1948,Z5508,Z1948,Z1948⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6612,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z389,Z3986,Z7465,Z389⟩,⟨(R (R Z1356 u74 74) u89 89),Z4884,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨Z2982,(R (R Z6830 u35 35) u89 89),Z2982,Z2982⟩⟩,⟨⟨Z646,Z4200,Z7749,Z646⟩,⟨(R u96 Z1547 96),Z5058,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨Z3264,Z6994,Z3264,Z3264⟩⟩,⟨⟨Z775,Z4442,Z775,Z775⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5220,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),(R Z6308 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3462,Z7153,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3528,(R Z7195 u74 74),(R u65 Z65 65)⟩,⟨Z926,Z4518,Z926,Z926⟩,⟨(R Z1844 u52 52),Z5261,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2431 112),(R Z6368 u35 35),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z294,Z3817,Z7355,Z294⟩,⟨(R u119 Z1194 119),Z4757,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1974,Z5649,Z1974,Z1974⟩,⟨Z2780,Z6726,Z2780,Z2780⟩⟩,⟨⟨Z522,Z4064,(R Z7532 u35 35),Z522⟩,⟨(R u32 Z1420 32),Z4927,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2144,Z5958,Z2144,Z2144⟩,⟨(R Z3047 u115 115),Z6887,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z671,Z4262,Z7824,Z671⟩,⟨(R u96 Z1599 96),Z5108,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2287 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3333,(R (R Z7042 u74 74) u89 89),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z161,Z3618,(R (R Z7243 u74 74) u89 89),Z161⟩,⟨(R u19 (R Z957 u17 17) 19),Z4586,(R u19 (R Z957 u17 17) 19),(R u19 (R Z957 u17 17) 19)⟩,⟨Z1871,Z5305,Z1871,Z1871⟩,⟨(R u112 Z2473 112),(R Z6522 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z329,Z3861,(R Z7400 u89 89),Z329⟩,⟨(R u96 Z1236 96),Z4780,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2020 119),Z5718,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z6755 u35 35) u74 74),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨(R Z559 u67 67),Z4106,(R Z7690 u89 89),(R Z559 u67 67)⟩,⟨(R u96 Z1458 96),Z4961,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2185 u74 74),(R Z6024 u59 59),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u116 Z3098 116),(R Z6921 u89 89),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z721,Z4330,Z721,Z721⟩,⟨(R u32 Z1639 32),Z5147,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2328,(R (R Z6228 u59 59) u74 74),Z2328,Z2328⟩,⟨Z3393,Z7075,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3666,(R Z7269 u74 74),(R Z189 u67 67)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4666,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1920,Z5463,Z1920,Z1920⟩,⟨(R u113 Z2517 113),(R Z6569 u35 35),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z356,Z3879,Z7445,Z356⟩,⟨Z1314,Z4850,Z1314,Z1314⟩,⟨(R u112 Z2058 112),Z5788,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),Z6783,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z616,Z4162,(R Z7724 u89 89),Z616⟩,⟨Z1519,Z5003,Z1519,Z1519⟩,⟨Z2228,(R Z6065 u35 35),Z2228,Z2228⟩,⟨Z3204,(R Z6950 u35 35),Z3204,Z3204⟩⟩,⟨⟨Z762,Z4394,Z762,Z762⟩,⟨(R u96 Z1657 96),Z5197,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),Z6266,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3439,(R Z7125 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3715,(R Z7305 u59 59),(R (R Z268 u2 2) u5 5)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨Z1954,Z5538,Z1954,Z1954⟩,⟨Z2734,Z6633,Z2734,Z2734⟩⟩,⟨⟨Z404,Z4002,(R Z7472 u59 59),Z404⟩,⟨Z1360,Z4902,Z1360,Z1360⟩,⟨Z2110,Z5861,Z2110,Z2110⟩,⟨Z2991,(R Z6836 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z651,Z4212,(R Z7766 u59 59),Z651⟩,⟨(R u96 Z1557 96),Z5065,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),(R Z6126 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7002 u35 35),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4458,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1756,Z5226,Z1756,Z1756⟩,⟨(R u112 Z2390 112),(R Z6314 u35 35),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3467,(R Z7170 u59 59),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7179 u35 35) u74 74),(R u65 Z21 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4478,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1763 u114 114),Z5236,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2404 48),Z6322,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z277,Z3756,Z7315,Z277⟩,⟨(R Z1142 u85 85),Z4737,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1959,Z5583,Z1959,Z1959⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6646 u59 59),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4022,(R (R Z7513 u35 35) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1405,Z4907,Z1405,Z1405⟩,⟨Z2125,Z5868,Z2125,Z2125⟩,⟨(R Z2998 u114 114),(R Z6848 u35 35),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z657,Z4222,(R Z7777 u35 35),Z657⟩,⟨Z1572,Z5070,Z1572,Z1572⟩,⟨(R u48 Z2260 48),Z6137,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,Z7011,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3557,(R Z7205 u74 74),(R u1 Z90 1)⟩,⟨(R Z934 u114 114),Z4536,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u116 Z1850 116),Z5266,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2436 112),Z6389,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z299,Z3829,(R Z7365 u35 35),Z299⟩,⟨(R u32 Z1209 32),Z4768,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z5671,Z2004,Z2004⟩,⟨(R Z2786 u114 114),Z6738,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z536 u9 9),Z4078,Z7541,(R Z536 u9 9)⟩,⟨(R u32 Z1431 32),Z4933,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2159,(R Z5988 u89 89),Z2159,Z2159⟩,⟨(R (R Z3073 u52 52) u59 59),(R Z6901 u74 74),(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨Z692,Z4282,Z692,Z692⟩,⟨(R u96 Z1604 96),Z5133,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2304,(R (R Z6200 u35 35) u74 74),Z2304,Z2304⟩,⟨Z3351,Z7053,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z178,Z3635,(R Z7250 u74 74),Z178⟩,⟨(R Z1015 u52 52),Z4614,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5312,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),(R Z6536 u35 35),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z340,Z3868,Z7406,Z340⟩,⟨(R u96 Z1245 96),Z4804,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z5730,Z2030,Z2030⟩,⟨(R (R Z2861 u52 52) u55 55),Z6764,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z565,Z4122,(R (R Z7698 u35 35) u89 89),Z565⟩,⟨(R u61 (R u21 Z1481 21) 61),Z4968,(R u61 (R u21 Z1481 21) 61),(R u61 (R u21 Z1481 21) 61)⟩,⟨(R (R Z2210 u35 35) u59 59),Z6040,(R (R Z2210 u35 35) u59 59),(R (R Z2210 u35 35) u59 59)⟩,⟨(R u61 Z3121 61),Z6929,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z737,Z4350,Z737,Z737⟩,⟨(R u96 Z1646 96),Z5176,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2339,(R Z6250 u89 89),Z2339,Z2339⟩,⟨Z3412,(R Z7086 u35 35),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3675,(R Z7284 u74 74),(R u65 Z225 65)⟩,⟨(R u21 Z1098 21),Z4690,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1930,Z5480,Z1930,Z1930⟩,⟨(R u116 Z2672 116),(R Z6584 u35 35),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z375,Z3885,(R Z7453 u35 35),Z375⟩,⟨Z1327,Z4858,Z1327,Z1327⟩,⟨(R u112 Z2070 112),Z5814,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2962,Z6790,Z2962,Z2962⟩⟩,⟨⟨Z628,Z4182,(R Z7736 u35 35),Z628⟩,⟨(R u32 Z1530 32),Z5028,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2233,Z6076,Z2233,Z2233⟩,⟨Z3210,(R Z6982 u89 89),Z3210,Z3210⟩⟩,⟨⟨Z767,Z4414,Z767,Z767⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5212,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2363 48),Z6284,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3451,(R Z7137 u35 35),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3515,(R Z7185 u74 74),(R u65 Z29 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4494,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5247,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2408 48),(R Z6342 u59 59),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z287,Z3761,(R (R Z7344 u35 35) u89 89),Z287⟩,⟨(R Z1146 u85 85),Z4745,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1966,Z5601,Z1966,Z1966⟩,⟨Z2763,(R Z6684 u59 59),Z2763,Z2763⟩⟩,⟨⟨Z478,Z4038,(R Z7519 u89 89),Z478⟩,⟨(R (R Z1410 u83 83) u89 89),Z4916,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2133,Z5875,Z2133,Z2133⟩,⟨Z3032,(R (R Z6854 u35 35) u59 59),Z3032,Z3032⟩⟩,⟨⟨Z663,Z4234,(R (R Z7789 u35 35) u59 59),Z663⟩,⟨(R u32 Z1576 32),Z5091,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),Z6152,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3322,Z7019,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z102 1) 19),Z3564,(R Z7210 u74 74),(R u19 (R u1 Z102 1) 19)⟩,⟨(R u19 Z944 19),Z4550,(R u19 Z944 19),(R u19 Z944 19)⟩,⟨(R u116 Z1856 116),Z5284,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2461 48),(R (R Z6497 u35 35) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z309,Z3842,Z7374,Z309⟩,⟨(R u32 Z1216 32),Z4773,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z5692,Z2010,Z2010⟩,⟨(R u119 Z2822 119),Z6743,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z542,Z4088,Z7549,Z542⟩,⟨(R u96 Z1445 96),Z4941,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2167,(R Z5996 u35 35),Z2167,Z2167⟩,⟨(R u116 Z3080 116),(R Z6907 u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z697,Z4298,Z697,Z697⟩,⟨(R u96 Z1608 96),Z5140,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2310,(R Z6208 u74 74),Z2310,Z2310⟩,⟨Z3375,Z7060,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z182,Z3652,(R (R Z7257 u35 35) u74 74),Z182⟩,⟨(R u116 Z1031 116),Z4638,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1901,Z5417,Z1901,Z1901⟩,⟨(R u112 Z2482 112),Z6544,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3872,(R (R Z7435 u35 35) u89 89),(R Z347 u67 67)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4812,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z5743,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2866 u52 52),(R Z6770 u35 35),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z590,Z4134,(R Z7705 u89 89),Z590⟩,⟨(R u61 (R u21 Z1486 21) 61),Z4979,(R u61 (R u21 Z1486 21) 61),(R u61 (R u21 Z1486 21) 61)⟩,⟨Z2218,Z6045,Z2218,Z2218⟩,⟨Z3158,Z6936,Z3158,Z3158⟩⟩,⟨⟨Z741,Z4366,Z741,Z741⟩,⟨(R u96 Z1650 96),Z5183,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2345 u125 125),Z6256,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,Z7092,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3688,(R Z7296 u89 89),(R u65 Z238 65)⟩,⟨(R u21 Z1102 21),Z4706,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1943,Z5502,Z1943,Z1943⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6596 u35 35) u59 59),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z380,Z3978,(R (R Z7459 u35 35) u59 59),Z380⟩,⟨Z1351,Z4874,Z1351,Z1351⟩,⟨(R u112 Z2076 112),Z5837,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6801,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4194,Z7743,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1534 32),Z5055,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2239,(R Z6104 u74 74),Z2239,Z2239⟩,⟨(R u119 Z3255 119),(R Z6987 u89 89),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z772,Z4430,Z772,Z772⟩,⟨(R (R Z1734 u2 2) u33 33),Z5216,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2377 112),Z6294,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3456,Z7145,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3524,(R Z7192 u74 74),(R (R u65 Z34 65) u67 67)⟩,⟨Z920,Z4510,Z920,Z920⟩,⟨Z1833,Z5258,Z1833,Z1833⟩,⟨(R u112 Z2428 112),Z6362,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z291,Z3810,(R Z7350 u89 89),Z291⟩,⟨(R u21 (R u19 Z1159 19) 21),Z4751,(R u21 (R u19 Z1159 19) 21),(R u21 (R u19 Z1159 19) 21)⟩,⟨Z1970,Z5624,Z1970,Z1970⟩,⟨Z2774,Z6721,Z2774,Z2774⟩⟩,⟨⟨Z512,Z4056,Z7526,Z512⟩,⟨(R u32 Z1414 32),Z4923,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2139,Z5943,Z2139,Z2139⟩,⟨Z3041,Z6866,Z3041,Z3041⟩⟩,⟨⟨Z668,Z4246,(R Z7801 u59 59),Z668⟩,⟨(R u32 Z1580 32),Z5104,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2281 112),(R Z6176 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3327,(R Z7037 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z158,Z3615,(R (R (R Z7239 u35 35) u74 74) u89 89),Z158⟩,⟨(R u51 (R u19 Z954 19) 51),Z4574,(R u51 (R u19 Z954 19) 51),(R u51 (R u19 Z954 19) 51)⟩,⟨(R u116 Z1863 116),Z5298,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2469 48),(R Z6506 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z321 u5 5),Z3858,(R Z7381 u59 59),(R Z321 u5 5)⟩,⟨(R u96 Z1229 96),Z4777,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2017 119),Z5706,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2829 119),(R Z6749 u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z550,Z4098,(R Z7564 u59 59),Z550⟩,⟨(R u96 Z1452 96),Z4957,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,Z6012,Z2179,Z2179⟩,⟨(R u116 Z3092 116),(R Z6914 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z718 u74 74),Z4318,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1636 32),Z5144,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u61 Z2314 61),(R Z6223 u74 74),(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨Z3386,Z7072,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z186,Z3660,(R (R (R Z7263 u35 35) u59 59) u74 74),Z186⟩,⟨(R u21 Z1044 21),Z4654,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1911,Z5453,Z1911,Z1911⟩,⟨(R u112 Z2487 112),Z6560,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3876,(R Z7441 u89 89),(R Z352 u67 67)⟩,⟨Z1311,Z4833,Z1311,Z1311⟩,⟨(R u48 Z2047 48),Z5749,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2876 119),Z6776,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R Z612 u74 74),Z4148,(R Z7713 u89 89),(R Z612 u74 74)⟩,⟨(R (R Z1516 u85 85) u125 125),Z4996,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2225,Z6061,Z2225,Z2225⟩,⟨Z3184,(R Z6944 u59 59),Z3184,Z3184⟩⟩,⟨⟨Z748,Z4382,Z748,Z748⟩,⟨(R u96 Z1654 96),Z5189,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),Z6261,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3434,(R Z7120 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z262,Z3704,Z7300,Z262⟩,⟨Z1121,Z4720,Z1121,Z1121⟩,⟨Z1950,Z5534,Z1950,Z1950⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6617,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z391,Z3990,(R Z7466 u59 59),Z391⟩,⟨(R (R Z1357 u74 74) u89 89),Z4896,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5851,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z6831 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z647,Z4202,(R Z7752 u59 59),Z647⟩,⟨(R u96 Z1548 96),Z5059,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),Z6112,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6996,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z777,Z4446,Z777,Z777⟩,⟨Z1749,Z5222,Z1749,Z1749⟩,⟨(R u112 Z2387 112),Z6309,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3463,Z7155,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3531,(R Z7197 u74 74),(R u65 Z67 65)⟩,⟨Z930,Z4522,Z930,Z930⟩,⟨Z1845,Z5262,Z1845,Z1845⟩,⟨(R u112 Z2432 112),Z6370,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z295,Z3823,Z7357,Z295⟩,⟨(R (R Z1195 u83 83) u85 85),Z4760,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1976,Z5652,Z1976,Z1976⟩,⟨(R Z2781 u114 114),(R Z6731 u74 74),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z529,Z4066,(R Z7534 u35 35),Z529⟩,⟨(R u32 Z1424 32),Z4928,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2145,(R Z5964 u74 74),Z2145,Z2145⟩,⟨(R Z3049 u115 115),Z6891,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z676,Z4266,(R Z7825 u59 59),Z676⟩,⟨(R u96 Z1600 96),Z5116,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2292,(R (R Z6192 u74 74) u89 89),Z2292,Z2292⟩,⟨Z3335,(R Z7045 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3619,(R (R Z7245 u74 74) u89 89),(R Z162 u2 2)⟩,⟨Z989,Z4594,Z989,Z989⟩,⟨Z1873,Z5306,Z1873,Z1873⟩,⟨(R u112 Z2474 112),(R Z6524 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z330,Z3862,Z7401,Z330⟩,⟨(R u96 Z1238 96),Z4782,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2021,Z5720,Z2021,Z2021⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6756 u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨(R Z560 u67 67),Z4110,(R Z7692 u89 89),(R Z560 u67 67)⟩,⟨Z1466,Z4962,Z1466,Z1466⟩,⟨(R Z2186 u74 74),(R Z6034 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3101,(R Z6923 u35 35),Z3101,Z3101⟩⟩,⟨⟨(R Z723 u74 74),Z4334,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1642 32),Z5158,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2330,Z6234,Z2330,Z2330⟩,⟨Z3394,Z7077,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3668,(R (R Z7270 u59 59) u74 74),(R Z190 u67 67)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4674,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1922,Z5476,Z1922,Z1922⟩,⟨(R u113 Z2519 113),(R Z6570 u35 35),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z359,Z3880,Z7446,Z359⟩,⟨Z1315,Z4852,Z1315,Z1315⟩,⟨(R u112 Z2061 112),Z5800,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z6784 u35 35),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨(R Z617 u74 74),Z4166,(R (R Z7725 u59 59) u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1520 32),Z5005,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2229,(R Z6066 u35 35),Z2229,Z2229⟩,⟨(R Z3205 u125 125),Z6951,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z763,Z4398,Z763,Z763⟩,⟨(R u96 Z1658 96),Z5203,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),Z6268,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3441,(R (R Z7126 u59 59) u89 89),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3716,(R Z7309 u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨Z1138,Z4733,Z1138,Z1138⟩,⟨Z1955,Z5539,Z1955,Z1955⟩,⟨Z2748,Z6634,Z2748,Z2748⟩⟩,⟨⟨Z405,Z4006,Z7480,Z405⟩,⟨(R u19 Z1362 19),Z4903,(R u19 Z1362 19),(R u19 Z1362 19)⟩,⟨Z2113,Z5862,Z2113,Z2113⟩,⟨(R Z2993 u114 114),(R (R Z6837 u59 59) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z652,Z4214,(R Z7769 u35 35),Z652⟩,⟨(R u96 Z1558 96),Z5066,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),Z6129,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7004 u35 35),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4462,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1759 u114 114),Z5228,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2399,(R Z6316 u35 35),Z2399,Z2399⟩,⟨Z3488,(R Z7173 u74 74),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z7180 u74 74),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4482,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1796,Z5240,Z1796,Z1796⟩,⟨(R u48 Z2405 48),Z6324,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z281,Z3758,Z7317,Z281⟩,⟨(R Z1143 u85 85),Z4738,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1960,Z5586,Z1960,Z1960⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6648 u59 59),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z471,Z4026,(R Z7514 u89 89),Z471⟩,⟨(R (R Z1407 u83 83) u89 89),Z4910,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2128,Z5870,Z2128,Z2128⟩,⟨Z3026,(R Z6849 u35 35),Z3026,Z3026⟩⟩,⟨⟨Z658,Z4226,(R Z7779 u35 35),Z658⟩,⟨(R u32 Z1573 32),Z5071,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),Z6138,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3318,Z7013,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u19 (R u1 Z91 1) 19),Z3559,(R (R Z7206 u35 35) u74 74),(R u19 (R u1 Z91 1) 19)⟩,⟨(R u19 Z941 19),Z4538,(R u19 Z941 19),(R u19 Z941 19)⟩,⟨(R u116 Z1852 116),Z5267,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2437 112),Z6390,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z300,Z3830,(R (R Z7368 u35 35) u59 59),Z300⟩,⟨(R u32 Z1210 32),Z4769,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u119 Z2006 119),Z5676,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2815 119),(R Z6739 u35 35),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4080,Z7543,(R Z538 u9 9)⟩,⟨(R u32 Z1432 32),Z4934,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2162,Z5990,Z2162,Z2162⟩,⟨(R Z3075 u59 59),(R Z6902 u74 74),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z693,Z4286,Z693,Z693⟩,⟨(R u96 Z1605 96),Z5137,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u61 Z2305 61),(R Z6202 u74 74),(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨Z3352,(R Z7057 u89 89),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z179,Z3637,(R Z7252 u74 74),Z179⟩,⟨(R u116 Z1028 116),Z4618,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5362,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6538,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z341,Z3869,Z7408,Z341⟩,⟨(R u96 Z1247 96),Z4805,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z5733,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2862 u52 52) u55 55),Z6765,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z567,Z4124,(R (R Z7700 u35 35) u89 89),Z567⟩,⟨(R u21 Z1483 21),Z4969,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2212 u59 59),Z6041,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u61 (R (R Z3127 u53 53) u57 57) 61),(R Z6930 u59 59),(R u61 (R (R Z3127 u53 53) u57 57) 61),(R u61 (R (R Z3127 u53 53) u57 57) 61)⟩⟩,⟨⟨Z738,Z4354,Z738,Z738⟩,⟨(R u96 Z1647 96),Z5177,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2342 u125 125),(R Z6252 u89 89),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3417,Z7087,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3677,(R (R Z7285 u59 59) u74 74),(R u65 Z227 65)⟩,⟨(R u21 Z1099 21),Z4694,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1931,Z5493,Z1931,Z1931⟩,⟨(R u116 Z2673 116),(R Z6590 u35 35),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z377,Z3886,(R Z7454 u35 35),Z377⟩,⟨Z1329,Z4867,Z1329,Z1329⟩,⟨(R u112 Z2071 112),Z5815,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,(R Z6791 u59 59),Z2965,Z2965⟩⟩,⟨⟨Z634,Z4186,(R Z7738 u35 35),Z634⟩,⟨(R u32 Z1531 32),Z5037,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2235,Z6081,Z2235,Z2235⟩,⟨Z3211,(R (R Z6983 u35 35) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z768,Z4418,Z768,Z768⟩,⟨Z1712,Z5213,Z1712,Z1712⟩,⟨(R u48 Z2364 48),(R Z6286 u59 59),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3452,(R Z7140 u35 35),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,(R (R Z7186 u59 59) u74 74),(R u65 Z30 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4498,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5253,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2409 48),(R Z6344 u59 59),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z288,Z3762,(R Z7345 u89 89),Z288⟩,⟨Z1147,Z4746,Z1147,Z1147⟩,⟨Z1967,Z5602,Z1967,Z1967⟩,⟨Z2768,(R Z6714 u74 74),Z2768,Z2768⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4050,(R (R Z7520 u59 59) u89 89),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1411 u83 83),Z4920,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2134,Z5879,Z2134,Z2134⟩,⟨Z3035,Z6858,Z3035,Z3035⟩⟩,⟨⟨Z665,Z4236,(R (R Z7794 u35 35) u59 59),Z665⟩,⟨(R u32 Z1577 32),Z5097,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),(R Z6170 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3323,(R Z7020 u59 59),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z141,Z3566,(R Z7212 u74 74),Z141⟩,⟨(R u51 (R u19 Z945 19) 51),Z4562,(R u51 (R u19 Z945 19) 51),(R u51 (R u19 Z945 19) 51)⟩,⟨(R u116 Z1858 116),Z5287,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2462 48),(R (R Z6498 u35 35) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z310,Z3847,(R Z7375 u59 59),Z310⟩,⟨(R u32 Z1218 32),Z4774,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2013 119),Z5697,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2823 119),Z6745,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z544,Z4090,(R Z7550 u59 59),Z544⟩,⟨(R u96 Z1446 96),Z4952,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2168,Z5998,Z2168,Z2168⟩,⟨Z3081,(R (R Z6908 u35 35) u74 74),Z3081,Z3081⟩⟩,⟨⟨Z705,Z4306,Z705,Z705⟩,⟨Z1624,Z5141,Z1624,Z1624⟩,⟨(R u61 Z2311 61),(R Z6216 u74 74),(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3376,Z7061,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z183,Z3654,(R (R Z7258 u35 35) u74 74),Z183⟩,⟨(R u116 Z1034 116),Z4642,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1905,Z5422,Z1905,Z1905⟩,⟨(R u112 Z2483 112),Z6552,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3873,(R Z7436 u89 89),(R Z348 u67 67)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4817,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z5744,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z6771,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z591,Z4138,(R Z7707 u89 89),Z591⟩,⟨(R (R Z1513 u85 85) u89 89),Z4980,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2219,Z6046,Z2219,Z2219⟩,⟨(R u61 Z3163 61),Z6938,(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨Z745,Z4370,Z745,Z745⟩,⟨(R u96 Z1651 96),Z5184,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2346 u125 125),(R Z6257 u35 35),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3427,(R Z7093 u59 59),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3697,Z7297,(R Z244 u85 85)⟩,⟨(R u21 Z1103 21),Z4710,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1945,Z5505,Z1945,Z1945⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6601,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z385,Z3982,Z7461,Z385⟩,⟨(R (R Z1354 u74 74) u89 89),Z4875,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2079,Z5845,Z2079,Z2079⟩,⟨Z2978,Z6803,Z2978,Z2978⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4196,Z7745,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1535 32),Z5056,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2240,Z6106,Z2240,Z2240⟩,⟨(R u119 Z3257 119),(R Z6989 u89 89),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z773,Z4434,Z773,Z773⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5217,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),(R Z6306 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3458,Z7147,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3525,(R (R Z7193 u35 35) u74 74),(R u65 Z62 65)⟩,⟨Z921,Z4512,Z921,Z921⟩,⟨(R (R Z1839 u35 35) u52 52),Z5259,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u112 Z2429 112),(R Z6365 u35 35),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z292,Z3813,(R (R Z7351 u59 59) u89 89),Z292⟩,⟨(R u21 (R u19 Z1160 19) 21),Z4754,(R u21 (R u19 Z1160 19) 21),(R u21 (R u19 Z1160 19) 21)⟩,⟨Z1971,Z5635,Z1971,Z1971⟩,⟨Z2775,Z6723,Z2775,Z2775⟩⟩,⟨⟨Z518,Z4058,Z7528,Z518⟩,⟨(R u32 Z1418 32),Z4924,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2141,Z5954,Z2141,Z2141⟩,⟨Z3044,(R Z6867 u59 59),Z3044,Z3044⟩⟩,⟨⟨Z669,Z4254,Z7809,Z669⟩,⟨(R u32 Z1581 32),Z5106,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2285 112),(R Z6177 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3328,(R Z7038 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3616,(R (R Z7240 u74 74) u89 89),Z159⟩,⟨(R u51 (R u19 Z955 19) 51),Z4578,(R u51 (R u19 Z955 19) 51),(R u51 (R u19 Z955 19) 51)⟩,⟨(R u116 Z1864 116),Z5303,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2471 48),(R Z6514 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z326 u5 5),Z3859,(R Z7390 u59 59),(R Z326 u5 5)⟩,⟨(R u96 Z1232 96),Z4778,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z5707,Z2018,Z2018⟩,⟨(R u119 Z2833 119),(R Z6750 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z551,Z4102,(R (R Z7688 u35 35) u89 89),Z551⟩,⟨(R u96 Z1456 96),Z4958,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,Z6018,Z2183,Z2183⟩,⟨(R u116 Z3093 116),Z6917,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z719 u74 74),Z4322,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1637 32),Z5145,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u61 Z2315 61),(R Z6224 u74 74),(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3388,(R Z7073 u35 35),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z187,Z3661,(R Z7265 u74 74),Z187⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4658,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1918,Z5455,Z1918,Z1918⟩,⟨(R u113 Z2515 113),(R Z6562 u59 59),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z353,Z3877,(R (R Z7442 u59 59) u89 89),Z353⟩,⟨Z1312,Z4838,Z1312,Z1312⟩,⟨(R u48 Z2048 48),Z5752,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2921 113),(R Z6777 u59 59),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u74 74),Z4150,(R Z7715 u89 89),(R Z613 u74 74)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5001,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2226,Z6062,Z2226,Z2226⟩,⟨Z3201,(R Z6948 u89 89),Z3201,Z3201⟩⟩,⟨⟨Z749,Z4386,Z749,Z749⟩,⟨(R u96 Z1655 96),Z5192,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),Z6262,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3436,(R Z7121 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z263,Z3706,Z7302,Z263⟩,⟨Z1133,Z4722,Z1133,Z1133⟩,⟨Z1951,Z5536,Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R Z6622 u59 59),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z401,Z3994,Z7469,Z401⟩,⟨(R (R Z1358 u74 74) u89 89),Z4897,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5852,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R Z6832 u89 89),Z2985,Z2985⟩⟩,⟨⟨Z648,Z4206,Z7760,Z648⟩,⟨(R u96 Z1549 96),Z5062,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),Z6113,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6998,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4450,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1751,Z5224,Z1751,Z1751⟩,⟨(R u112 Z2388 112),Z6310,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3464,(R Z7156 u59 59),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3533,(R Z7199 u74 74),(R u65 Z68 65)⟩,⟨(R Z931 u114 114),Z4526,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1846,Z5263,Z1846,Z1846⟩,⟨(R u112 Z2433 112),Z6373,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z296,Z3826,Z7359,Z296⟩,⟨Z1201,Z4761,Z1201,Z1201⟩,⟨Z1977,Z5658,Z1977,Z1977⟩,⟨(R Z2782 u114 114),Z6732,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z531,Z4068,(R Z7536 u35 35),Z531⟩,⟨(R u32 Z1425 32),Z4929,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2146,Z5966,Z2146,Z2146⟩,⟨(R Z3050 u115 115),(R Z6892 u35 35),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z678,Z4270,(R Z7846 u59 59),Z678⟩,⟨(R u96 Z1601 96),Z5120,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,(R Z6193 u74 74),Z2295,Z2295⟩,⟨Z3337,(R Z7046 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3620,(R (R (R Z7246 u59 59) u74 74) u89 89),(R Z163 u2 2)⟩,⟨(R u19 Z990 19),Z4602,(R u19 Z990 19),(R u19 Z990 19)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5308,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2475 112),(R (R Z6528 u59 59) u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z334,Z3863,(R Z7402 u35 35),Z334⟩,⟨(R u96 Z1241 96),Z4784,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2022 119),Z5723,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6757 u74 74),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z562 u67 67),Z4114,(R Z7694 u89 89),(R Z562 u67 67)⟩,⟨(R u21 Z1477 21),Z4963,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2187 u74 74),(R Z6036 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u61 Z3108 61),Z6924,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z724,Z4338,Z724,Z724⟩,⟨(R u96 Z1643 96),Z5160,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2332,Z6236,Z2332,Z2332⟩,⟨Z3395,Z7079,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3670,(R Z7273 u74 74),(R Z191 u67 67)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4678,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1923,Z5477,Z1923,Z1923⟩,⟨(R u113 Z2520 113),(R Z6572 u35 35),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z366,Z3881,Z7448,Z366⟩,⟨Z1316,Z4853,Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z5809,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,Z6785,Z2946,Z2946⟩⟩,⟨⟨Z618,Z4170,(R (R Z7730 u59 59) u89 89),Z618⟩,⟨(R u32 Z1521 32),Z5007,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2230,Z6070,Z2230,Z2230⟩,⟨(R Z3206 u125 125),Z6952,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z764,Z4402,Z764,Z764⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5206,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2360 48),Z6274,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3445,Z7130,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3719,(R Z7311 u35 35),(R (R Z272 u2 2) u5 5)⟩,⟨Z1139,Z4734,Z1139,Z1139⟩,⟨Z1956,Z5540,Z1956,Z1956⟩,⟨Z2749,Z6636,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z443 65),Z4010,(R Z7481 u59 59),(R u65 Z443 65)⟩,⟨(R u19 Z1371 19),Z4904,(R u19 Z1371 19),(R u19 Z1371 19)⟩,⟨Z2116,Z5864,Z2116,Z2116⟩,⟨(R Z2994 u114 114),(R Z6839 u35 35),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z653,Z4216,(R Z7771 u35 35),Z653⟩,⟨(R u96 Z1559 96),Z5067,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),Z6130,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7006 u35 35),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4466,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1760,Z5230,Z1760,Z1760⟩,⟨Z2401,Z6317,Z2401,Z2401⟩,⟨Z3489,(R Z7174 u74 74),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41897 ok41897)
