import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s25773 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260777) (lf 90117) (lf 90117)) (node (lf 11879702701) (lf 6863008536317934354460) (lf 11879702701) (lf 11879702701)) (node (lf 44535523106831) (lf 10805788698) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788191944845393964) (lf 7305793448880598712356) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9961593105864873598986) (lf 918820090991108124) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622745) (lf 8855401012569777553438) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206611) (lf 1126015366369067090) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445950812216) (lf 7748542346939895201862) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 981884780365135907) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 7896125297933001785398) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 7231817309306648477710) (lf 138003407855819) (lf 138003407855819)) (lf 3162371)) (node (node (lf 31338833174565) (lf 6420178585559972954128) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 9298276037806919712880) (lf 127008023044231) (lf 127008023044231)) (node (lf 2105565) (lf 7305649328194964455450) (lf 2105565) (lf 2105565)) (lf 3457327))) (node (node (node (lf 13356032135) (lf 3277175) (lf 13356032135) (lf 13356032135)) (node (lf 16241868980) (lf 8855419025868775440412) (lf 16241868980) (lf 16241868980)) (node (lf 999913480378695822) (lf 11007172644) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846315731) (lf 127554355527716) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 1116979577059827742) (lf 9731956877) (lf 9731956877)) (node (lf 12819325083) (lf 8043618178033072422952) (lf 12819325083) (lf 12819325083)) (node (lf 6376054855) (lf 17249026170) (lf 6376054855) (lf 6376054855)) (node (lf 13946306041455445885018) (lf 137452242026566) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 999903581619609754) (lf 963882476215304227) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1515697) (lf 7896134307331279798330) (lf 1515697) (lf 1515697)) (node (lf 6241820701) (lf 9002749776382260445198) (lf 6241820701) (lf 6241820701)) (lf 3383707)) (node (node (lf 11879653541) (lf 9150368766067990708240) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 891801246301208588) (lf 13490512069) (lf 13490512069)) (node (lf 1990851) (lf 7305793443383040573466) (lf 1990851) (lf 1990851)) (lf 3547567))) (node (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 16443154597) (lf 8043564129339985739806) (lf 16443154597) (lf 16443154597)) (node (lf 14027432137) (lf 13154656324) (lf 14027432137) (lf 14027432137)) (node (lf 139104664461493) (lf 7748542329347709157414) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838725145) (lf 900814488306475052) (lf 5838725145) (lf 5838725145)) (node (lf 4094009373) (lf 9298140892434703007788) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 7748371178268217606156) (lf 5973401673) (lf 5973401673)) (node (lf 68727732019261) (lf 135253487173706) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10773132750418941878306) (lf 1135020364117164099) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1613893) (lf 8855401035659521736776) (lf 1613893) (lf 1613893)) (node (lf 8523604059) (lf 8560181040999756775438) (lf 8523604059) (lf 8523604059)) (lf 3424537)) (node (node (lf 11068316686594672459788) (lf 5829873772398985314328) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 58829174300683) (lf 1157515273717448718) (lf 58829174300683) (lf 58829174300683)) (node (lf 1908841) (lf 8560199061995336056858) (lf 1908841) (lf 1908841)) (lf 3195211))) (node (node (node (lf 94568470151309) (lf 783705503086960656) (lf 94568470151309) (lf 94568470151309)) (node (lf 1107989974287311014) (lf 8043618172535514284062) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1089990970954113218) (lf 1157562556476244038) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204444672183) (lf 9002902928456405270596) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738740763) (lf 963865983540641827) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 9298086850338686091310) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 891789699281633292) (lf 16711885001) (lf 16711885001)) (lf 14093889002893577273406)) (node (node (lf 1324087979945549858) (lf 1117024657037197379) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1026937276696404162) (lf 9150566958536455831630) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14966972575) (lf 9002956941965119864846) (lf 14966972575) (lf 14966972575)) (lf 3227941)) (node (node (lf 11879702695) (lf 6346391615862070296604) (lf 11879702695) (lf 11879702695)) (node (lf 59928551661581) (lf 17248141326) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150634525732254580904) (lf 1125984577426128922) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3473749)))) (node (node (node (node (lf 548875) (lf 3375473) (lf 548875) (lf 548875)) (node (lf 11879686313) (lf 7822257242551085383708) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720623686) (lf 1107974029354909722) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 111225898279994892218925104) (lf 7453376408669798318116) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113810124955783) (lf 774706000279396382) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622809) (lf 9371927861033094037534) (lf 16711622809) (lf 16711622809)) (node (lf 16443416787) (lf 1157559260223012968) (lf 16443416787) (lf 16443416787)) (node (lf 136905775456441) (lf 9002920943954426413126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832345229) (lf 1144021519950659638) (lf 14832345229) (lf 14832345229)) (node (lf 499761) (lf 9371873831031705026614) (lf 499761) (lf 499761)) (node (lf 9224371956933029675210) (lf 693632415188598798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227907)) (node (node (lf 10920940892388331929636) (lf 7526983229984559317008) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8486466154191170060422) (lf 141302814277665) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1777825) (lf 90170288537626) (lf 1777825) (lf 1777825)) (lf 3408183))) (node (node (node (lf 11342651527) (lf 3473785) (lf 11342651527) (lf 11342651527)) (node (lf 1387141674337476644) (lf 9372026939125384740892) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 7583965263) (lf 1125990077601628196) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 137449960325156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14026940557) (lf 1144001175226703902) (lf 14026940557) (lf 14026940557)) (node (lf 1532059) (lf 9371864816135868874792) (lf 1532059) (lf 1532059)) (node (lf 135804250415303) (lf 6051171644292049518604) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067032763) (lf 8560235117180634153034) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270367) (lf 1117004865827602467) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 9150548933142830039098) (lf 2105521) (lf 2105521)) (node (lf 14832853197) (lf 91268994875406) (lf 14832853197) (lf 14832853197)) (lf 3293455)) (node (node (lf 15637815465) (lf 9150404794865009737744) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 1044923633632083980) (lf 14027399365) (lf 14027399365)) (node (lf 15638241445) (lf 882790196608270362) (lf 15638241445) (lf 15638241445)) (lf 3293509))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 9371729702649489375262) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 1157536168196784198) (lf 14027399313) (lf 14027399313)) (node (lf 9150688575524852891828) (lf 9224317884044176670758) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 152837888065560) (lf 927836086473351212) (lf 152837888065560) (lf 152837888065560)) (node (lf 12685107373) (lf 7600878309163263246382) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 747674511205515276) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 9224416987425234813010) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99517413531813) (lf 1144030862041055299) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412128261) (lf 9298239987019668127816) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376054815) (lf 9076689875064563744782) (lf 6376054815) (lf 6376054815)) (lf 3195163)) (node (node (lf 12684992677) (lf 6862900447727854010392) (lf 12684992677) (lf 12684992677)) (node (lf 99740291233316286277107722) (lf 882794047180668942) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500509225) (lf 945840591391571994) (lf 66527500509225) (lf 66527500509225)) (lf 3342667))) (node (node (node (lf 112161730035853) (lf 963849490866135056) (lf 112161730035853) (lf 112161730035853)) (node (lf 3825655833) (lf 9371783745845017919518) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045651) (lf 111061479817290) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204310323415) (lf 8560199085085080240196) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10404369013426501148682) (lf 1080959575597277230) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228243487) (lf 9371909855430677545006) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905947) (lf 9224263826554996965388) (lf 52232909905947) (lf 52232909905947)) (lf 9445881521099733975230)) (node (node (lf 127005875314855) (lf 1144046255204073539) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027664488512367419458) (lf 9372062995410194464846) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 761937) (lf 9224416950041839468558) (lf 761937) (lf 761937)) (lf 3211559)) (node (node (lf 12819226767) (lf 6862900449926877265948) (lf 12819226767) (lf 12819226767)) (node (lf 121509793849541) (lf 1125988427059118094) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742795) (lf 9076897047244492931098) (lf 7315742795) (lf 7315742795)) (lf 3440993)))) (node (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 16174686377) (lf 9150422815860589019164) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 747687700647411745) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011328954544) (lf 9076689887159191650340) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 927837190414786694) (lf 878304192522305566) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1414164371881811994) (lf 7895990182247599030312) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 134705007206597) (lf 1319020) (lf 134705007206597) (lf 134705007206597)) (node (lf 9445854497302006923448) (lf 945864780647383110) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 4228112411) (lf 1135009369000722467) (lf 4228112411) (lf 4228112411)) (node (lf 1564857) (lf 9371909859828724056118) (lf 1564857) (lf 1564857)) (node (lf 9224362949183415074970) (lf 9224065669270903930894) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3318163)) (node (node (lf 101716168335525) (lf 8855148803294062952464) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 1157503178955145228) (lf 48933166964805) (lf 48933166964805)) (node (lf 876611) (lf 7231871359099246788634) (lf 876611) (lf 876611)) (lf 3391803))) (node (node (node (lf 13490266265) (lf 3187075) (lf 13490266265) (lf 13490266265)) (node (lf 11363716799950966136868) (lf 8855193846986918133790) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448785) (lf 1157559255793827878) (lf 5436448785) (lf 5436448785)) (node (lf 1675407239156768852) (lf 7748515307749944885286) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 14295670937) (lf 918826688060915747) (lf 14295670937) (lf 14295670937)) (node (lf 1548349) (lf 9150548923247225389096) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 8559928838321111941132) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663316666) (lf 9076743951245441122378) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1319071) (lf 1144026463994478659) (lf 1319071) (lf 1319071)) (node (lf 565315) (lf 9150566947541339553850) (lf 565315) (lf 565315)) (node (lf 16980353237) (lf 7453367389375915655182) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 12483674284) (lf 9371864802941729341456) (lf 12483674284) (lf 12483674284)) (node (lf 8560262142083443769540) (lf 1098966829160628236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1099005867796758692) (lf 7453376403172240179226) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3260743))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 42333143965709) (lf 42333143965709)) (node (lf 7986470967) (lf 7896026205547059920926) (lf 7986470967) (lf 7986470967)) (node (lf 1522263958689046594) (lf 108862456561734) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 69827109511255) (lf 1125991174495895590) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1515673) (lf 1080958476085461027) (lf 1515673) (lf 1515673)) (node (lf 12685058205) (lf 7600959373956556062766) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 7305793435686459179020) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975676) (lf 135254024044626) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 98967590600869) (lf 1144031961552699427) (lf 98967590600869) (lf 98967590600869)) (node (lf 11953868503918561476612) (lf 9371900864724097204300) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 14967070935) (lf 909805197302775822) (lf 14967070935) (lf 14967070935)) (lf 3326235)) (node (node (lf 103915460010125) (lf 8043618169236979400728) (lf 103915460010125) (lf 103915460010125)) (node (lf 113263389532354) (lf 1157536164438687758) (lf 113263389532354) (lf 113263389532354)) (node (lf 136904835899561) (lf 9224317877447106904090) (lf 136904835899561) (lf 136904835899561)) (lf 3162451))) (node (node (node (lf 25840603766799) (lf 1134986279256350736) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825541145) (lf 8043699237328807100446) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400632900) (lf 1157559258209747018) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372063017957968363734) (lf 9224281871739832057924) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 981886983952629915) (lf 918833285130780707) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325103) (lf 9371765743541136310324) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 8560235083095773691916) (lf 67626072629275) (lf 67626072629275)) (lf 1056895)) (node (node (lf 127005875298439) (lf 1144050653250650147) (lf 127005875298439) (lf 127005875298439)) (node (lf 1468220762757849154) (lf 9298140915524447191126) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 106390194915959185433296928) (lf 134149948997646) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424553)) (node (node (lf 3288719377) (lf 8043492070646436053020) (lf 3288719377) (lf 3288719377)) (node (lf 121509793800333) (lf 882794047985975322) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930564993069) (lf 7305658340891777351716) (lf 59930564993069) (lf 59930564993069)) (lf 3539297)))) (node (node (node (node (lf 1368199) (lf 3277173) (lf 1368199) (lf 1368199)) (node (lf 16308986039) (lf 8043699236229295472668) (lf 16308986039) (lf 16308986039)) (node (lf 122609439694991) (lf 891802896977936420) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007283) (lf 8560235096289913225252) (lf 2007283) (lf 2007283))) (node (node (lf 26939175854093) (lf 981871586225446942) (lf 26939175854093) (lf 26939175854093)) (node (lf 16845873339) (lf 7379517376979811090472) (lf 16845873339) (lf 16845873339)) (node (lf 1761367) (lf 137449758998636) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 1044943972449714246) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 6375858207) (lf 1080973869248479299) (lf 6375858207) (lf 6375858207)) (node (lf 1548473) (lf 9372080996614564446262) (lf 1548473) (lf 1548473)) (node (lf 8389369947) (lf 7453223274187839537166) (lf 8389369947) (lf 8389369947)) (lf 3449251)) (node (node (lf 128104984289447) (lf 7895963147455695224848) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532535098593321028) (lf 747674506507853836) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1990885) (lf 8560036932408750424090) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 109962438312070) (lf 3309947) (lf 109962438312070) (lf 109962438312070)) (node (lf 12685058213) (lf 7895981169550786134046) (lf 12685058213) (lf 12685058213)) (node (lf 14027448525) (lf 909834887673495620) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 9224254833649393369126) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116560313417880) (lf 1080956277062393896) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107771) (lf 9372062974519473537064) (lf 8389107771) (lf 8389107771)) (node (lf 1108004270019068102) (lf 84671790792716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732084845) (lf 9003056054142271029322) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 303139) (lf 981897981551394894) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9371864833728054919240) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 107761669537806) (lf 16980353181) (lf 16980353181)) (lf 3293463)) (node (node (lf 1417261) (lf 9150512881256066826256) (lf 1417261) (lf 1417261)) (node (lf 50032947060747) (lf 725164211931660302) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577781959) (lf 108861986488346) (lf 16577781959) (lf 16577781959)) (lf 3408201))) (node (node (node (lf 95118293082253) (lf 112163272884259) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577405111) (lf 7379535385880762466334) (lf 16577405111) (lf 16577405111)) (node (lf 133605361377491) (lf 1157559257941311558) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537923154006) (lf 7453376426261984362564) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 32437673631771) (lf 1135001672419401772) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091037) (lf 7896134300734210031662) (lf 16980091037) (lf 16980091037)) (node (lf 14564384921) (lf 9076680866765797359628) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 16509747308) (lf 2089087) (lf 2089087))) (node (node (lf 125356406571173) (lf 1135026961187029027) (lf 125356406571173) (lf 125356406571173)) (node (lf 125908377247941) (lf 8043744299713359953998) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 9224281842053018107918) (lf 14967038159) (lf 14967038159)) (lf 3490077)) (node (node (lf 34637770711055) (lf 8043744270026546003992) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 88520216379406) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 9076843004048964386842) (lf 136904835670185) (lf 136904835670185)) (lf 3293523))) (node (node (node (lf 43432789794827) (lf 981868287690563608) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416639145) (lf 8855364983772758523934) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 17248698450) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372063017957162926262) (lf 13154222148) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 33537051025421) (lf 1135006070465789987) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 8043618185729653817398) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 9396125708) (lf 122610245066955) (lf 122610245066955)) (lf 2105599)) (node (node (lf 1035927981128999046) (lf 5829873768000938803216) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127008023060679) (lf 9298276023513268551766) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105567) (lf 9224470993237368012814) (lf 2105567) (lf 2105567)) (lf 3391789)) (node (node (lf 7583703085) (lf 9371657643955939688476) (lf 7583703085) (lf 7583703085)) (node (lf 990906280989769868) (lf 945844442769276954) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792233005) (lf 91270471270436) (lf 68726792233005) (lf 68726792233005)) (lf 3260771))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (node (lf 11879702697) (lf 7896026204447548293148) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534087) (lf 17248239642) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974385) (lf 7453367401470543560740) (lf 1974385) (lf 1974385))) (node (node (lf 87420906365063) (lf 981870486713819164) (lf 87420906365063) (lf 87420906365063)) (node (lf 16711622837) (lf 8855419026968287068190) (lf 16711622837) (lf 16711622837)) (node (lf 14832804051) (lf 1157562557281550418) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955258445145505848) (lf 8560199086184591867974) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164998020239958028) (lf 1080963973643788342) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516157) (lf 9371864823832450269238) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 7305604285601620901902) (lf 120410684874907) (lf 120410684874907)) (lf 3187075)) (node (node (lf 57727112241189) (lf 6641539514444890226704) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489772093634) (lf 9372063014101892137072) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810593) (lf 7453223280784909303834) (lf 1810593) (lf 1810593)) (lf 3506479))) (node (node (node (lf 10268844167) (lf 3408249) (lf 10268844167) (lf 10268844167)) (node (lf 16241868982) (lf 9150566931048665137180) (lf 16241868982) (lf 16241868982)) (node (lf 1712209) (lf 17248321572) (lf 1712209) (lf 1712209)) (node (lf 2056435) (lf 11006738468) (lf 2056435) (lf 2056435))) (node (node (lf 11879456911) (lf 1116979577060089886) (lf 11879456911) (lf 11879456911)) (node (lf 16845889723) (lf 7600959370658021179432) (lf 16845889723) (lf 16845889723)) (node (lf 7986667591) (lf 1126035157578367094) (lf 7986667591) (lf 7986667591)) (node (lf 13946306041455445884986) (lf 9076897071433748742214) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 8191210140627843104910) (lf 981896874993221667) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 8043708259921224646714) (lf 1515681) (lf 1515681)) (node (lf 8389369933) (lf 9076536752677232869390) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 12416524453) (lf 9297942718657935556624) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 909815644810723340) (lf 14564270279) (lf 14564270279)) (node (lf 133056343867586) (lf 7453367395972985421850) (lf 133056343867586) (lf 133056343867586)) (lf 3178821))) (node (node (node (lf 1812062219) (lf 3473789) (lf 1812062219) (lf 1812062219)) (node (lf 2007221) (lf 8855220868584682405918) (lf 2007221) (lf 2007221)) (node (lf 16174948557) (lf 17248583748) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618513108) (lf 111061815083046) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5838921753) (lf 918828887084204067) (lf 5838921753) (lf 5838921753)) (node (lf 8389107757) (lf 9372026947921477763116) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 90169349013516) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366109) (lf 137452510462026) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10773096719422698307588) (lf 1144027563506122819) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 46734412161093) (lf 9150548940839411433544) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 891790798793261070) (lf 6376087583) (lf 6376087583)) (lf 3473689)) (node (node (lf 11068532865974057410596) (lf 6862891440528599253016) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 58829979607051) (lf 747675606019481614) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642313) (lf 111061009776666) (lf 66528037642313) (lf 66528037642313)) (lf 3244363))) (node (node (node (lf 112160656195725) (lf 783705504496336912) (lf 112160656195725) (lf 112160656195725)) (node (lf 1515577) (lf 8855274911780210950174) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 945866983227408458) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 9076689904751377694788) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10404224882845128286218) (lf 963865983540813870) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228309039) (lf 9371873826633658515502) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 108861046964236) (lf 14564270233) (lf 14564270233)) (lf 14093889002893308837950)) (node (node (lf 1324087980348203042) (lf 1135039055815114787) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1026937276964839618) (lf 9371927887421373104206) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17114587295) (lf 9076743918260092289038) (lf 17114587295) (lf 17114587295)) (lf 3260709)) (node (node (lf 11879702671) (lf 6420178592157042720796) (lf 11879702671) (lf 11879702671)) (node (lf 100344827939109294114897932) (lf 1098966829294845966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 134150754304026) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3318163)))) (node (node (node (node (lf 1161964990027087876) (lf 3408241) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 11879686289) (lf 7896044218846057807900) (lf 11879686289) (lf 11879686289)) (node (lf 100948774286038799349235726) (lf 1125984577425514522) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789224625) (lf 7748524313849688014884) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113811198828687) (lf 783713199668355102) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 9372026940224896368670) (lf 1531963) (lf 1531963)) (node (lf 134704738771141) (lf 1157560359734657128) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812360920) (lf 9076707920249398837318) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8117414157133615939724) (lf 981886979388424227) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 401441) (lf 9371900852629469298742) (lf 401441) (lf 401441)) (node (lf 8191345281055680184474) (lf 84671925010446) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3252619)) (node (node (lf 10920940896786848227366) (lf 7600770206279531741200) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8486466157489704943750) (lf 17247862817) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105553) (lf 9002749782979330211866) (lf 2105553) (lf 2105553)) (lf 3424567))) (node (node (node (lf 13490135175) (lf 3506553) (lf 13490135175) (lf 13490135175)) (node (lf 11363716799950966136868) (lf 6862945487022662680606) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465169) (lf 891803996489564198) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 9224480012531250675748) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252850316) (lf 774711499381112872) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 2056379) (lf 8855364989270316662824) (lf 2056379) (lf 2056379)) (node (lf 122609976631495) (lf 7231763265011608305676) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578660539) (lf 945866979670638666) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 270365) (lf 1135019264605519907) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 9298122885732774887482) (lf 2105505) (lf 2105505)) (node (lf 16980353243) (lf 9002758783581515202574) (lf 16980353243) (lf 16980353243)) (lf 3375377)) (node (node (lf 8560118009301034123428) (lf 9371765723749927010320) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107668906181) (lf 1157552656979132428) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 107762474844186) (lf 16443547845) (lf 16443547845)) (lf 3342661))) (node (node (node (lf 15944059559947) (lf 3383707) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443154597) (lf 6862999530218191224862) (lf 16443154597) (lf 16443154597)) (node (lf 16174948497) (lf 945864784204152902) (lf 16174948497) (lf 16174948497)) (node (lf 9298262528114529304756) (lf 127554489745446) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 152837888065566) (lf 963864884028997667) (lf 152837888065566) (lf 152837888065566)) (node (lf 12685107357) (lf 7896026214343152943150) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 91268860657676) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 14093746258) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 125905692598437) (lf 981902372551442467) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953868503918762827842) (lf 9372026963314640552008) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8523604047) (lf 9224263827654508593166) (lf 8523604047) (lf 8523604047)) (lf 3244315)) (node (node (lf 11611185293) (lf 7895918115857467949080) (lf 11611185293) (lf 11611185293)) (node (lf 99740291233317385788735498) (lf 1157532865903755278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621357445551554600) (lf 115459056353306) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3391821))) (node (node (node (lf 918828892453732493) (lf 981863889644052496) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639465) (lf 7600959365160463040542) (lf 3825639465) (lf 3825639465)) (node (lf 64327135158341) (lf 141300801044554) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310323383) (lf 111063828348996) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 120409073901723) (lf 1135002771930857507) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 9150666020136072118318) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 7748542315054057996300) (lf 67626072694859) (lf 67626072694859)) (lf 1153061709118423230)) (node (node (lf 127004935774343) (lf 1144046259834699888) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027664488512367419458) (lf 9372081009808703979598) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1056857) (lf 9530343438) (lf 1056857) (lf 1056857)) (lf 3260711)) (node (node (lf 855780697969049742) (lf 7526983236581629083676) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 112713566560397) (lf 738678859909857306) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255266891) (lf 9224470999834437779482) (lf 8255266891) (lf 8255266891)) (lf 3473761)))) (node (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 16174686353) (lf 9297996768450533867548) (lf 16174686353) (lf 16174686353)) (node (lf 114912858267791) (lf 747687708901818404) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 7748542328248197529636) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837191354318991) (lf 918821190502735902) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1414197357364871227) (lf 8855220874082240544808) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14832804037) (lf 2105452) (lf 14832804037) (lf 14832804037)) (node (lf 9445854496202495295672) (lf 115462009143366) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 6375596059) (lf 1135009369000796218) (lf 6375596059) (lf 6375596059)) (node (lf 1564849) (lf 9150666024534118629430) (lf 1564849) (lf 1564849)) (node (lf 9224371956382669815962) (lf 6125057700878335901710) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326211)) (node (node (lf 11342766245) (lf 9150296708473952649232) (lf 11342766245) (lf 11342766245)) (node (lf 57729259987013) (lf 725164211797442572) (lf 57729259987013) (lf 57729259987013)) (node (lf 876579) (lf 7305658335394219212826) (lf 876579) (lf 876579)) (lf 3350935))) (node (node (node (lf 92369178460294) (lf 3219847) (lf 92369178460294) (lf 92369178460294)) (node (lf 12416622757) (lf 9150341752166807830558) (lf 12416622757) (lf 12416622757)) (node (lf 7583965257) (lf 891820483057057825) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 882796793678037030) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14295670941) (lf 963862685005709347) (lf 14295670941) (lf 14295670941)) (node (lf 4094124085) (lf 9150666016837537234984) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571270) (lf 6125012663782550487052) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135045111048782010) (lf 9224317903835385970762) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1319069) (lf 1144026468625399884) (lf 1319069) (lf 1319069)) (node (lf 581699) (lf 9298140900131284402234) (lf 581699) (lf 581699)) (node (lf 14832803997) (lf 7748515294555805351950) (lf 14832803997) (lf 14832803997)) (lf 3490065)) (node (node (lf 1425580) (lf 7896134284241535614992) (lf 1425580) (lf 1425580)) (node (lf 1663051) (lf 1157559254048997388) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 7748524308352129875994) (lf 16577798375) (lf 16577798375)) (lf 3293511))) (node (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (node (lf 7986405415) (lf 8043600158137004769310) (lf 7986405415) (lf 7986405415)) (node (lf 1522266157712302146) (lf 141300532609094) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827109511223) (lf 134151559610406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1777817) (lf 1080958476085649452) (lf 1777817) (lf 1777817)) (node (lf 16980091061) (lf 7896107279136445759534) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 7453367388276404027404) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513900345000124) (lf 137453047332946) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1026919682631073957) (lf 1080983764853276707) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111747322053) (lf 9372026965513663807564) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 111060204470286) (lf 14967070927) (lf 14967070927)) (lf 3391773)) (node (node (lf 846773498580074636) (lf 8043699234030272217112) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860459299010) (lf 945844441963970574) (lf 119860459299010) (lf 119860459299010)) (node (lf 136905372803273) (lf 1044919783193903130) (lf 136905372803273) (lf 136905372803273)) (lf 3195219))) (node (node (node (lf 43432789811215) (lf 1134986279256612880) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639529) (lf 9371864810638310735902) (lf 8120639529) (lf 8120639529)) (node (lf 12544200349672429731908) (lf 1126010968322555978) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9372063017957968363702) (lf 8560235113882099269700) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 119859250954395) (lf 963869282075574307) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325087) (lf 8043618184630142189620) (lf 12819325087) (lf 12819325087)) (node (lf 121510733439179) (lf 945832894810177548) (lf 121510733439179) (lf 121510733439179)) (lf 1056893)) (node (node (lf 819750800968704134) (lf 1144052852273938499) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393167559) (lf 9371927891819419615318) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 135249460641806) (lf 1827037) (lf 1827037)) (lf 3457321)) (node (node (lf 7583703087) (lf 8855148809891132719132) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989769924) (lf 891801247240732698) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727060930637) (lf 7453232293481722200100) (lf 68727060930637) (lf 68727060930637)) (lf 3162467)))) (node (node (node (node (lf 1630343) (lf 3309941) (lf 1630343) (lf 1630343)) (node (lf 12483739828) (lf 9371864809538799108124) (lf 12483739828) (lf 12483739828)) (node (lf 999913480378728646) (lf 909817295487451172) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16846348531) (lf 115459727441956) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072140) (lf 981891931754414110) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107355) (lf 8855256902879259574312) (lf 12685107355) (lf 12685107355)) (node (lf 65426781003847) (lf 17248977012) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979451) (lf 13288439878) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 86441664369572614550798350) (lf 1117002666804314179) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1548465) (lf 8043681238323460374586) (lf 1548465) (lf 1548465)) (node (lf 6241869853) (lf 7748371179367729233934) (lf 6241869853) (lf 6241869853)) (lf 3482023)) (node (node (lf 12416524455) (lf 9150341744470226436112) (lf 12416524455) (lf 12416524455)) (node (lf 114912455614661) (lf 747686058225090572) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876163) (lf 747682207786909722) (lf 1876163) (lf 1876163)) (lf 3473729))) (node (node (node (lf 109962438312080) (lf 3375485) (lf 109962438312080) (lf 109962438312080)) (node (lf 1548469) (lf 8043555122140730982430) (lf 1548469) (lf 1548469)) (node (lf 14027448521) (lf 909834885526011972) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 7453376409769309945894) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14228553880) (lf 1116985074618228776) (lf 14228553880) (lf 14228553880)) (node (lf 4094074925) (lf 9371765739143089799212) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568621101254) (lf 6125057699778824273932) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732084829) (lf 9224416983027188301898) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 319523) (lf 1080977167783411747) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 8855365006862502707272) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 9224254820455253835790) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 59926672416805) (lf 8043744265628499492880) (lf 59926672416805) (lf 59926672416805)) (node (lf 58829040082955) (lf 738668406630522894) (lf 58829040082955) (lf 58829040082955)) (node (lf 16577781927) (lf 9002902905366661087258) (lf 16577781927) (lf 16577781927)) (lf 3457353))) (node (node (node (lf 112710479126669) (lf 119859854393379) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292327) (lf 7527109338470707314718) (lf 12819292327) (lf 12819292327)) (node (lf 981902380739748034) (lf 1107994370789785670) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1684412239320891446) (lf 7748524331441874059332) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 50029859676187) (lf 1144008871808360492) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 8043708253324154880046) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 7453376395475658784780) (lf 14564368585) (lf 14564368585)) (node (lf 69827243728991) (lf 16778215532) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1368103) (lf 1135026961187029059) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 9150548944137946316878) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 8560235084195285319694) (lf 17114587351) (lf 17114587351)) (lf 3359007)) (node (node (lf 11142112670088899641358) (lf 8855401009271242670104) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 42336231399437) (lf 9529729038) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 9224416956638909235226) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3342675))) (node (node (node (lf 43433863536651) (lf 878288799225069596) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639129) (lf 9150512888952648220702) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 1157559258746617938) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372058511608756486326) (lf 134153572876356) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 51129237069837) (lf 1135006070465912884) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 8855337975369133785142) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 137448349712396) (lf 122610245066907) (lf 122610245066907)) (lf 2105597)) (node (node (lf 1035927981531652230) (lf 6862891436130552741904) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023109831) (lf 9372062999808240975958) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826977) (lf 9224480000436622770190) (lf 1826977) (lf 1826977)) (lf 3359023)) (node (node (lf 3288670225) (lf 8043537106642709839900) (lf 3288670225) (lf 3288670225)) (node (lf 990904631520952460) (lf 1157540563290570778) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788193594314408012) (lf 9002758795676143108132) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3309923))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (node (lf 11879702673) (lf 8043600157037493141532) (lf 11879702673) (lf 11879702673)) (node (lf 43435743043599) (lf 1098966830100152346) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188794928) (lf 107763145932836) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113809185431687) (lf 981891931620196380) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416524441) (lf 9150566932148176764958) (lf 12416524441) (lf 12416524441)) (node (lf 134704470319301) (lf 141302814310504) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955257345633878072) (lf 909835983628353606) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361549) (lf 1116992771199516707) (lf 10537361549) (lf 10537361549)) (node (lf 516153) (lf 7896134305132256542774) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 7748326143371455447054) (lf 138003407855771) (lf 138003407855771)) (lf 3195139)) (node (node (lf 10920724719606218145828) (lf 6715326490739862650896) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7896134315035445444742) (lf 9372081028500401651824) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777873) (lf 7748371185964799000602) (lf 1777873) (lf 1777873)) (lf 3391797))) (node (node (node (lf 11342585991) (lf 3424633) (lf 11342585991) (lf 11342585991)) (node (lf 1482805) (lf 9298140883638609985564) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1098968479837356068) (lf 5436465229) (lf 5436465229)) (node (lf 1990867) (lf 134151425392676) (lf 1990867) (lf 1990867))) (node (node (lf 114910844559503) (lf 1134993975837745182) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819325083) (lf 7896107275837910876200) (lf 12819325083) (lf 12819325083)) (node (lf 119311441748167) (lf 1157562559697469558) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946297033705294348346) (lf 9224471024023693590598) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 999903581619609742) (lf 1080976068271767587) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105529) (lf 8043735281518988918842) (lf 2105529) (lf 2105529)) (node (lf 8389369885) (lf 9224110705267177717774) (lf 8389369885) (lf 8389369885)) (lf 3211535)) (node (node (lf 128105521160357) (lf 9371729694952907980816) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638012103) (lf 945844441829752844) (lf 15638012103) (lf 15638012103)) (node (lf 16443580645) (lf 7748515301152875118618) (lf 16443580645) (lf 16443580645)) (lf 3227973))) (node (node (node (lf 5033287691) (lf 3506557) (lf 5033287691) (lf 5033287691)) (node (lf 12416622757) (lf 9150368773764572102686) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 1157559257807093828) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513076) (lf 9224281855247157641254) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838921759) (lf 918828887084392492) (lf 5838921759) (lf 5838921759)) (node (lf 8389107741) (lf 9372080991117006307372) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 7231871351402665394188) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 1044950569519480914) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10773132748219717271556) (lf 1135023662652096547) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 42336097181701) (lf 9298122893429356281928) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376054863) (lf 108861181181966) (lf 6376054863) (lf 6376054863)) (lf 3490073)) (node (node (lf 11879686309) (lf 7895909108658213191704) (lf 11879686309) (lf 11879686309)) (node (lf 99740291233317385855918146) (lf 747686058359308302) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642281) (lf 9002920919765170602010) (lf 66528037642281) (lf 66528037642281)) (lf 3260747))) (node (node (node (lf 112161729937549) (lf 918813493921341456) (lf 112161729937549) (lf 112161729937549)) (node (lf 3825655861) (lf 9150422816960100646942) (lf 3825655861) (lf 3825655861)) (node (lf 64327403610195) (lf 1157540566511796298) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421719) (lf 9224263857341322543172) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10404368998033204142090) (lf 981880382318559267) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228309023) (lf 8855401021365870575662) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 9002902897670079692812) (lf 16711884953) (lf 16711884953)) (lf 1153061709118619870)) (node (node (lf 100617059377319) (lf 1135039055815114819) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 9150666037728258162766) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 9224317870850037137422) (lf 778329) (lf 778329)) (lf 3309861)) (node (node (lf 12819226791) (lf 6641539521041959993372) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082885) (lf 1157559254183215118) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 135250265948186) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3441009) (lf 1597575) (lf 1597575)) (node (lf 16174686381) (lf 8043618171436002656284) (lf 16174686381) (lf 16174686381)) (node (lf 12322848423588720590862) (lf 1125988427864424474) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140753663492304) (lf 108862657576996) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 783713206245908614) (lf 783713201077731358) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 67624059232283) (lf 9372080983420424912926) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368581) (lf 1126027460996972648) (lf 14564368581) (lf 14564368581)) (node (lf 9445854497302812360888) (lf 9224281872839343685702) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 981886979388497978) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 8043744286519220420662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224371956933029675162) (lf 9002704740385986658318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260675)) (node (node (lf 10920940896786848227364) (lf 7895918111459421437968) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1646665) (lf 2105377) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 9076536759274302636058) (lf 1712289) (lf 1712289)) (lf 3473719))) (node (node (node (lf 13490266247) (lf 3539321) (lf 13490266247) (lf 13490266247)) (node (lf 1387172460931514421) (lf 7379454321087469649950) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 5436448841) (lf 11141390374) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 7305793449980110340134) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12147990681) (lf 819747495654899752) (lf 12147990681) (lf 12147990681)) (node (lf 16845856923) (lf 9150512894450206359592) (lf 16845856923) (lf 16845856923)) (node (lf 135804653068499) (lf 7305550241306580729868) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052860663513306) (lf 115462277578826) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 270361) (lf 1135019264605519939) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 9371909862027747311674) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853149) (lf 9224119712466432475150) (lf 14832853149) (lf 14832853149)) (lf 3408145)) (node (node (lf 12550791341) (lf 8043618164838932889616) (lf 12550791341) (lf 12550791341)) (node (lf 14564270277) (lf 141296640294924) (lf 14564270277) (lf 14564270277)) (node (lf 16443547813) (lf 9076680874462378754074) (lf 16443547813) (lf 16443547813)) (lf 3162439))) (node (node (node (lf 15944059559941) (lf 3408255) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499191) (lf 8043591150937750011934) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1157540566243360838) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 11140956198) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1253401) (lf 981879282806915107) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 9150404811357684154414) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 9002758782482003574796) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245789) (lf 1126015363751706706) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 125906229469349) (lf 981902379597906006) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953832472922519257092) (lf 9372062992111659581512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6375989279) (lf 7748542316153569624078) (lf 6375989279) (lf 6375989279)) (lf 3277083)) (node (node (lf 12684992653) (lf 8043492068447412797464) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 891801246435426318) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 9002956948562189631514) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3359055))) (node (node (node (lf 1171471) (lf 1080943082922598416) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 8043681222930297585694) (lf 3825639449) (lf 3825639449)) (node (lf 64327403610181) (lf 13557309514) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 9002920942854914785348) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102265185861787) (lf 1135002771931029550) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341855) (lf 9372062977818008420398) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 9076707888363561631756) (lf 50033349713947) (lf 50033349713947)) (lf 1153061708849987774)) (node (node (lf 100617059360903) (lf 1135043453861691427) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468216364308684866) (lf 9372026969911710318676) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 729121) (lf 1098956382189486094) (lf 729121) (lf 729121)) (lf 3309863)) (node (node (lf 1450033) (lf 7822131141761518780444) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 738675009941438490) (lf 121509793849485) (lf 121509793849485)) (node (lf 68726792478797) (lf 9224480007033692536858) (lf 68726792478797) (lf 68726792478797)) (lf 3490145)))) (node (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (node (lf 12550856885) (lf 9371783744745506291740) (lf 12550856885) (lf 12550856885)) (node (lf 122609439695047) (lf 747687706754334756) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846332147) (lf 111061680865316) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837191354310790) (lf 927828389891694622) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1548475) (lf 9150368779262130241576) (lf 1548475) (lf 1548475)) (node (lf 16443416773) (lf 141303619682412) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 9076743949046417866822) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 981894675969933347) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564833) (lf 9372026953419035902006) (lf 1564833) (lf 1564833)) (node (lf 1810525) (lf 7231862345302922264590) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 128104447402149) (lf 9297870661063897497616) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 738678858970333196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 194620672196642) (lf 7453232287984164061210) (lf 194620672196642) (lf 194620672196642)) (lf 3375425))) (node (node (node (lf 109961364504710) (lf 3244411) (lf 109961364504710) (lf 109961364504710)) (node (lf 1515701) (lf 6862963501421172195358) (lf 1515701) (lf 1515701)) (node (lf 5436416017) (lf 891820487016497220) (lf 5436416017) (lf 5436416017)) (node (lf 1675407238955171892) (lf 107763280150566) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 12080873624) (lf 981877083783626787) (lf 12080873624) (lf 12080873624)) (node (lf 4094124077) (lf 9298239969427482083368) (lf 4094124077) (lf 4094124077)) (node (lf 999917878962176198) (lf 7305604284502109274124) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1144052310303523002) (lf 1044946171472969802) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1319065) (lf 963883575726948387) (lf 1319065) (lf 1319065)) (node (lf 614467) (lf 9371927876426256826426) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 8560172033800502018062) (lf 16980353229) (lf 16980353229)) (lf 3211543)) (node (node (lf 1523884) (lf 8043708236831480463376) (lf 1523884) (lf 1523884)) (node (lf 50033081294923) (lf 1107974028415385612) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257863) (lf 8560181047596826542106) (lf 15638257863) (lf 15638257863)) (lf 3342663))) (node (node (node (lf 42334217805837) (lf 107212047671312) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544570728486) (lf 9150404802561591132190) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1522266157846519874) (lf 13288874054) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 66528440148023) (lf 135251071254566) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269787) (lf 1116987273641484332) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 8855337970971087274030) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 7748515293456293724172) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606779068) (lf 1126027458379612264) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 125355869667493) (lf 1080983764853276739) (lf 125355869667493) (lf 125355869667493)) (node (lf 125907840344261) (lf 9372062994310682837068) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 9002920913168100835342) (lf 17114587355) (lf 17114587355)) (lf 3440925)) (node (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 119860593516738) (lf 1157552657113350158) (lf 119860593516738) (lf 119860593516738)) (node (lf 136905372803241) (lf 127553684439066) (lf 136905372803241) (lf 136905372803241)) (lf 3227987))) (node (node (node (lf 43433863553039) (lf 1143993478645571600) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639513) (lf 7896134291938117009438) (lf 8120639513) (lf 8120639513)) (node (lf 12544308438262711230546) (lf 1157552661676752978) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372063017957968232630) (lf 115461874925636) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 119859250970779) (lf 981883680853491747) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325179) (lf 9371864822732938641460) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139091) (lf 115458116829196) (lf 138003542139091) (lf 138003542139091)) (lf 1056889)) (node (node (lf 1035927981531660455) (lf 1144052856904466556) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127007486189767) (lf 9150666042126304673878) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827033) (lf 137448483930126) (lf 1827033) (lf 1827033)) (lf 3506473)) (node (node (lf 3288703017) (lf 9150296715071022415900) (lf 3288703017) (lf 3288703017)) (node (lf 8117504253868195217548) (lf 909815645750247450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930605) (lf 7748380198661611896868) (lf 68727060930605) (lf 68727060930605)) (lf 3195235)))) (node (node (node (node (lf 11208351879) (lf 3211639) (lf 11208351879) (lf 11208351879)) (node (lf 133053390700724) (lf 8043735265026314502172) (lf 133053390700724) (lf 133053390700724)) (node (lf 8191291231262545068174) (lf 945846092506480676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 9076743930354720194596) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090458612408334) (lf 1080950779503992862) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16845873339) (lf 9150404808059149271080) (lf 16845873339) (lf 16845873339)) (node (lf 5839151175) (lf 17248993398) (lf 5839151175) (lf 5839151175)) (node (lf 68727731871803) (lf 134153707094086) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 855771900802187406) (lf 1135017065582231619) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1548449) (lf 8043699252721969889338) (lf 1548449) (lf 1548449)) (node (lf 6241820749) (lf 738668411462385678) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 128105521160359) (lf 7895990169053459496976) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125765) (lf 747674512614801420) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990887) (lf 91269800181786) (lf 1990887) (lf 1990887)) (lf 3506497))) (node (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 16443220149) (lf 7379481342685233922078) (lf 16443220149) (lf 16443220149)) (node (lf 16174948559) (lf 1157552660737228868) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 7748524314949199642662) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14228553884) (lf 1134999473396146216) (lf 14228553884) (lf 14228553884)) (node (lf 4094074909) (lf 8043618180232095678508) (lf 4094074909) (lf 4094074909)) (node (lf 1108007568553951430) (lf 7305649320498383061004) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084797) (lf 13556875338) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1351717) (lf 1080977167783411779) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9150512912042392404040) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 7453376396575170412558) (lf 6376087639) (lf 6376087639)) (lf 3375385)) (node (node (lf 59927477723173) (lf 9372026932528314974224) (lf 59927477723173) (lf 59927477723173)) (node (lf 58829979639883) (lf 738678859104550926) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 9076689881661633511450) (lf 15503777959) (lf 15503777959)) (lf 3490121))) (node (node (node (lf 112711552868493) (lf 711647908310794256) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577454263) (lf 7822257243650597011486) (lf 16577454263) (lf 16577454263)) (node (lf 1089988771796639938) (lf 1157560357452955718) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1684415537855774774) (lf 891820485607211076) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50031738724379) (lf 918829986595848227) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 8855364992568851546158) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 7748524300655548481548) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893577470014) (lf 1126035154961088620) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 30239724216359) (lf 1144034160575987747) (lf 30239724216359) (lf 30239724216359)) (node (lf 954875284611965122) (lf 9298122896727891165262) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038111) (lf 945833994321805326) (lf 14967038111) (lf 14967038111)) (lf 3178789)) (node (node (lf 1360121175547961382) (lf 9372026936926361485336) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 59928551710733) (lf 10805690382) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063144) (lf 10335649818) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391829))) (node (node (node (lf 43433863667727) (lf 783712101566103580) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 8043735266125826129950) (lf 16711622839) (lf 16711622839)) (node (lf 14564368595) (lf 1108000967859552338) (lf 14564368595) (lf 14564368595)) (node (lf 2039929) (lf 135253084520516) (lf 2039929) (lf 2039929))) (node (node (lf 10478020867438799962124) (lf 900819985864613942) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819226783) (lf 9150485880549023481910) (lf 12819226783) (lf 12819226783)) (node (lf 138003676356811) (lf 6051225688587089690638) (lf 138003676356811) (lf 138003676356811)) (lf 2105593)) (node (node (lf 1384489) (lf 8043483056850111528976) (lf 1384489) (lf 1384489)) (node (lf 118211393151111) (lf 9372081014206750490710) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810649) (lf 6125057707475405668378) (lf 1810649) (lf 1810649)) (lf 3408175)) (node (node (lf 7583703081) (lf 8043555121041219354652) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989720716) (lf 1157552657918656538) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13429788193594314407980) (lf 9076545771971115532324) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342691))))) (node (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 16174686383) (lf 9371765730346996776988) (lf 16174686383) (lf 16174686383)) (node (lf 52232104501263) (lf 1157559254988521498) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577380161131920359472) (lf 9076680879959936892964) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 96217938911367) (lf 1134992876326117404) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622825) (lf 9298140884738121613342) (lf 16711622825) (lf 16711622825)) (node (lf 14295916741) (lf 17248878696) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554793) (lf 111063962566726) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12684861595) (lf 1144014369366499382) (lf 12684861595) (lf 12684861595)) (node (lf 516129) (lf 9150512902146787754038) (lf 516129) (lf 516129)) (node (lf 138003407790235) (lf 8559982882616152113166) (lf 138003407790235) (lf 138003407790235)) (lf 3219847)) (node (node (lf 89464347826477860678582308) (lf 6862900443329807499280) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486430125394151096454) (lf 9372081032898448162936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105561) (lf 738675008532152346) (lf 2105561) (lf 2105561)) (lf 3424565))) (node (node (node (lf 13490069639) (lf 3449251) (lf 13490069639) (lf 13490069639)) (node (lf 64325255864357) (lf 9371927859933582409756) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 1157559255659610148) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 135250937036836) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 1134993975838007326) (lf 11879456909) (lf 11879456909)) (node (lf 16845889723) (lf 9371846801737359360040) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415315) (lf 5682236762817187397644) (lf 135804250415315) (lf 135804250415315)) (node (lf 13946306040904549089338) (lf 9224480031222948347974) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1318945) (lf 1080976068271767619) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 8043744288718243676218) (lf 1450145) (lf 1450145)) (node (lf 14832853205) (lf 747675610717143054) (lf 14832853205) (lf 14832853205)) (lf 3244303)) (node (node (lf 15637749925) (lf 7896026197850478526480) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035269) (lf 1157540562351046668) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 8560172040397571784730) (lf 15638241477) (lf 15638241477)) (lf 3260741))) (node (node (node (lf 5033385995) (lf 3539325) (lf 5033385995) (lf 5033385995)) (node (lf 16443187381) (lf 9297942726354516951070) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 909835987185123398) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618382004) (lf 115459861659686) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 152837887868952) (lf 927836086473162787) (lf 152837887868952) (lf 152837887868952)) (node (lf 12685107381) (lf 7600869301964008489006) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 8560036924712169029644) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 127557442535506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10773132750418740527108) (lf 1135023662652096579) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734143692805) (lf 9371909869724328706120) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604055) (lf 9002902898769591320590) (lf 8523604055) (lf 8523604055)) (lf 3522841)) (node (node (lf 11879686285) (lf 8043483061248158040088) (lf 11879686285) (lf 11879686285)) (node (lf 99740291179273090748661770) (lf 747675612126429198) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 8560235090792355086362) (lf 62129453998121) (lf 62129453998121)) (lf 3293515))) (node (node (node (lf 918828892453732493) (lf 927820693310300176) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655849) (lf 9297996769550045495326) (lf 3825655849) (lf 3825655849)) (node (lf 51132995625029) (lf 1157552661139882058) (lf 51132995625029) (lf 51132995625029)) (node (lf 135805995245751) (lf 7748542345840383574084) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10404369013426366930954) (lf 981880382318731310) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8523341879) (lf 9150548926545760272430) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 9076689873965052117004) (lf 1794139) (lf 1794139)) (lf 1153061709118619838)) (node (node (lf 127005338443943) (lf 1144046255204073507) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 9372026966613175435342) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 1044913186124136462) (lf 761945) (lf 761945)) (lf 3326245)) (node (node (lf 11745419407) (lf 6715326497336932417564) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 1107974028549603342) (lf 114912724082829) (lf 114912724082829)) (node (lf 8255283307) (lf 137449289236506) (lf 8255283307) (lf 8255283307)) (lf 3408225)))) (node (node (node (node (lf 1589382) (lf 3457393) (lf 1589382) (lf 1589382)) (node (lf 11879653521) (lf 8855274910680699322396) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300615) (lf 1125984577896005658) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663295664) (lf 9002902910864219226148) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 927828394321764486) (lf 819741997224189982) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 67624193450011) (lf 7379481348182792060968) (lf 67624193450011) (lf 67624193450011)) (node (lf 16443449557) (lf 1157562558757945448) (lf 16443449557) (lf 16443449557)) (node (lf 9445854497302812229816) (lf 8560235114981610897478) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2080595983) (lf 1080966172667043898) (lf 2080595983) (lf 2080595983)) (node (lf 1564861) (lf 8855401025763917086774) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029609626) (lf 9076491716680959082510) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443)) (node (node (lf 97318121824421) (lf 8043492064049366286352) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453701) (lf 725157614727577612) (lf 44535120453701) (lf 44535120453701)) (node (lf 9445732885817342951584) (lf 9224110711864247484442) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359035))) (node (node (node (lf 13490266257) (lf 3162491) (lf 13490266257) (lf 13490266257)) (node (lf 1387172460663054372) (lf 8043537107742221467678) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 7583965261) (lf 17248337958) (lf 7583965261) (lf 7583965261)) (node (lf 68727329169461) (lf 7453367402570055188518) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14295474329) (lf 900812289283219496) (lf 14295474329) (lf 14295474329)) (node (lf 16845856923) (lf 8855401018067335692328) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164807) (lf 7748272099076415275020) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663513274) (lf 9002956974950468698186) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 270353) (lf 1144026463994478627) (lf 270353) (lf 270353)) (node (lf 1597507) (lf 8855419042361449857082) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 7305793436785970806798) (lf 14832804045) (lf 14832804045)) (lf 3440913)) (node (node (lf 12483674284) (lf 7600959357463881646096) (lf 12483674284) (lf 12483674284)) (node (lf 15638012101) (lf 10805673996) (lf 15638012101) (lf 15638012101)) (node (lf 15369543845) (lf 9224254827052323602458) (lf 15369543845) (lf 15369543845)) (lf 3211591))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 6863008537417445982238) (lf 65424767508519) (lf 65424767508519)) (node (lf 12470404365078758056002) (lf 1157552660871446598) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 2023543) (lf 1098969576329019430) (lf 2023543) (lf 2023543))) (node (node (lf 1261056277933719577) (lf 981891932693938220) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685058221) (lf 9371765740242601426990) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 9224119711366920847372) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606975708) (lf 134154512400466) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 125906229502117) (lf 1117010363385823267) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868501719538221060) (lf 9372081006510169096264) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8523603999) (lf 8560199055398266290190) (lf 8523603999) (lf 8523603999)) (lf 3293467)) (node (node (lf 97318390243469) (lf 9371765728147973521432) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982156300482) (lf 909815644944941070) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 128108608430249) (lf 9076743924857162055706) (lf 128108608430249) (lf 128108608430249)) (lf 3490127))) (node (node (node (lf 25839664226315) (lf 1080943082922860560) (lf 25839664226315) (lf 25839664226315)) (node (lf 8120639541) (lf 7896125284738862252062) (lf 8120639541) (lf 8120639541)) (node (lf 64327672045637) (lf 17248632906) (lf 64327672045637) (lf 64327672045637)) (node (lf 135805189939383) (lf 9076707919149887209540) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119857371906203) (lf 1144009971319988270) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819325111) (lf 9372080992216517935150) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 9224281840953506480140) (lf 67626072694811) (lf 67626072694811)) (lf 2105473)) (node (node (lf 127005875364007) (lf 1135043453861691459) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762355195970) (lf 9150566962934502342742) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 663585) (lf 1125977980356362254) (lf 663585) (lf 663585)) (lf 3326247)) (node (node (lf 3288719401) (lf 7895918118056491204636) (lf 3288719401) (lf 3288719401)) (node (lf 114912724033677) (lf 747686059164614682) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478765) (lf 7231871364596804927524) (lf 68726792478765) (lf 68726792478765)) (lf 3514795)))) (node (node (node (node (lf 1171591) (lf 3178869) (lf 1171591) (lf 1171591)) (node (lf 16308986037) (lf 8043681221830785957916) (lf 16308986037) (lf 16308986037)) (node (lf 113813078204559) (lf 882795697723179044) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 9224281854147646013476) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 963857187447529502) (lf 1187857) (lf 1187857)) (node (lf 12685107355) (lf 8855247895680004816936) (lf 12685107355) (lf 12685107355)) (node (lf 9003002018649834406084) (lf 135250735710316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827377979499) (lf 9224317901636362715206) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 4228112399) (lf 981894683016511560) (lf 4228112399) (lf 4228112399)) (node (lf 2105535) (lf 9372062982216054931510) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 7305649321597894688782) (lf 6241869909) (lf 6241869909)) (lf 3416479)) (node (node (lf 11879653543) (lf 9371657637358869921808) (lf 11879653543) (lf 11879653543)) (node (lf 12101532530700077023300) (lf 1157515273583230988) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1892581) (lf 7748380193164053757978) (lf 1892581) (lf 1892581)) (lf 3408193))) (node (node (node (lf 109962438246534) (lf 3277179) (lf 109962438246534) (lf 109962438246534)) (node (lf 16443187381) (lf 7527046288075924013086) (lf 16443187381) (lf 16443187381)) (node (lf 7583965201) (lf 909834881834975265) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576213) (lf 9002893904764476096550) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14228357272) (lf 981891932425502760) (lf 14228357272) (lf 14228357272)) (node (lf 4094124061) (lf 9372026945722454507560) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101266) (lf 7748326142271943819276) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2072701) (lf 127556905664586) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 981897974504865827) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 9372026955618059157562) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 882783599538503694) (lf 14832738461) (lf 14832738461)) (lf 3277079)) (node (node (lf 1523886) (lf 8855364976076177129488) (lf 1523886) (lf 1523886)) (node (lf 58829979623499) (lf 1125988426924900364) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257831) (lf 891797395863027738) (lf 15638257831) (lf 15638257831)) (lf 3375433))) (node (node (node (lf 81000834017453136196747268) (lf 107212852977692) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416639143) (lf 9371765731446508404766) (lf 12416639143) (lf 12416639143)) (node (lf 120410953392339) (lf 17248600134) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 137450094542886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 17044376608779) (lf 1135001672419213347) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091053) (lf 9150485876150976970798) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 107761535320076) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609204125884) (lf 137454523727976) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 125356406538405) (lf 1117012562409111587) (lf 125356406538405) (lf 125356406538405)) (node (lf 125908377215173) (lf 9372081008709192351820) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070879) (lf 9076707889463073259534) (lf 14967070879) (lf 14967070879)) (lf 3473693)) (node (node (lf 26941189316623) (lf 7896134288639582126104) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 78072573599758) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 9003056027753991962650) (lf 132506789159081) (lf 132506789159081)) (lf 3277139))) (node (node (node (lf 25840603750411) (lf 783709902542848024) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416639157) (lf 8043708244528061857822) (lf 12416639157) (lf 12416639157)) (node (lf 12544308438262711230532) (lf 14094180434) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9150697582724241866934) (lf 9224317900536851087428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 981891933230809140) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9372026952319524274228) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139083) (lf 9224317869750525509644) (lf 138003542139083) (lf 138003542139083)) (lf 1056881)) (node (node (lf 1035923583082487942) (lf 7895891089861657165840) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113812943986823) (lf 9372026971011221946454) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827025) (lf 9076897040647423164430) (lf 1827025) (lf 1827025)) (lf 3522857)) (node (node (lf 3288702993) (lf 9297870667660967264284) (lf 3288702993) (lf 3288702993)) (node (lf 936861435992506508) (lf 1157536165243994138) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722466349) (lf 747687705345048612) (lf 62129722466349) (lf 62129722466349)) (lf 3228003)))) (node (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 16241836212) (lf 8043744272225569259548) (lf 16241836212) (lf 16241836212)) (node (lf 999913480378728590) (lf 90170758889508) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 2023667) (lf 9224317882944665042980) (lf 2023667) (lf 2023667))) (node (node (lf 10035389090458612408332) (lf 1080950779504255006) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 1564859) (lf 9371765736944066543656) (lf 1564859) (lf 1564859)) (node (lf 7986667603) (lf 16778535034) (lf 7986667603) (lf 7986667603)) (node (lf 69827243499579) (lf 135253218738246) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999887088878043278) (lf 1144024264971190339) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 2105533) (lf 9371864826031473524794) (lf 2105533) (lf 2105533)) (node (lf 8389369941) (lf 90169483231246) (lf 8389369941) (lf 8389369941)) (lf 3547567)) (node (node (lf 15637749927) (lf 8043564121643404345360) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147973) (lf 882794047046451212) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 9224119719063502241818) (lf 1892547) (lf 1892547)) (lf 3522881))) (node (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 1482917) (lf 7895990176750040891422) (lf 1482917) (lf 1482917)) (node (lf 14027448465) (lf 141300398391364) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461525) (lf 108862791794726) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3691241497) (lf 1144006672785104936) (lf 3691241497) (lf 3691241497)) (node (lf 8389107765) (lf 9371864818334892130348) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 7453223273088327909388) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019293) (lf 134153975529546) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29140078370853) (lf 1135020364117164067) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8043744296414825070664) (lf 1728707) (lf 1728707)) (node (lf 6376087631) (lf 7748524301755060109326) (lf 6376087631) (lf 6376087631)) (lf 3408153)) (node (node (lf 59926403915789) (lf 9372080975723843518480) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033081278475) (lf 738668412871671822) (lf 50033081278475) (lf 50033081278475)) (node (lf 1108013067185733798) (lf 9224263834251578359834) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3539273))) (node (node (node (lf 112711552966797) (lf 774698303698001936) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577388711) (lf 7896044219945569435678) (lf 16577388711) (lf 16577388711)) (node (lf 1089990970819895490) (lf 1126008769299300422) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204444672215) (lf 108864805060676) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50029859659787) (lf 927837185984806947) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341791) (lf 9150512897748741242926) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 8560181039900245147660) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 137455463252086) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1324083581899038754) (lf 1144034160575987779) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1026932878649893058) (lf 9371909873022863589454) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 17114587343) (lf 115458251046926) (lf 17114587343) (lf 17114587343)) (lf 3195173)) (node (node (lf 1360121175547961358) (lf 9372080980121890029592) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 59929625468997) (lf 9530515470) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855486620552901755048) (lf 1107970178648211482) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424597))) (node (node (node (lf 9961593097067841052682) (lf 878304192388087836) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416622761) (lf 8043744273325080887326) (lf 12416622761) (lf 12416622761)) (node (lf 121510330785989) (lf 1157560358258262098) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440393833) (lf 137452107808836) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164998020239958042) (lf 963870381587218467) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325167) (lf 9371846809433940754486) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 6125012664882062114830) (lf 122610245001371) (lf 122610245001371)) (lf 2105585)) (node (node (lf 26940786663461) (lf 6346391609265000529936) (lf 26940786663461) (lf 26940786663461)) (node (lf 127007486173319) (lf 9372026973210245202010) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810641) (lf 7231862351899992031258) (lf 1810641) (lf 1810641)) (lf 3440943)) (node (node (lf 7583703057) (lf 8043591149838238384156) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 88521021685786) (lf 1695823) (lf 1695823)) (node (lf 13429734148749316948012) (lf 9224119724561060380708) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p25773 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a61fc6ff0dfa1bec2d286430b3a176a52bc5f3068630fa080c6fb0df22c6416285250dfe2c5421b81ff025e1bf458b86ef065604023f4c6fb0df22c6416285250dfe2c5421b81ff025e1bf458b86ef065618a426481018d0a208c41287170e321d4c39787e90202026c2b880d5022a01b47eb8a56920f1be437f8b150dfa2c5c48385c5153e00b47f14c53813e1cbc588c7190e82033a08cc6fb0df22c64377857906560c5c29282c50ae20404186811901aa3caa483c6f90dfe2c5437d8b190b16160448385f50be62aec5818c5316223ffc1fe804900ba017c4d58a07025e07fc29282c516121cb438b87530205314e37c86fd20062c5a588c6f90dfa2c5c58584c90df62c6431486ef0d0a20a438d8773104a1c6439786ff162a241c2f98b030bea2aec2c5858106520c7c8008b0907fa074c1aa83af027a32240c6864d02922a7a584c04900ba26ac0978ffc920f1be437e8b170dfe2c5437d8b190dde32141d283af20022c244068719104a400c4838b0b0c52132434249078df21bf458b9003190a0e941d786ff162a4004584880d0e321dc461f8c53071a241c2318b11098613444e78031153e063400a836f069e401677e87aca00709cc13a8a9f0062273a588cc85074a0ebc37c86ff162a4004584880d0e32209437e8b170dde2c443414b098df21bfc58a86ef0b1616042bc8609085e10a421b8b03161226ac1fe80a1084140060fe81ff153e00bc4d54b118c9e1be42c38579190a0e9462984bb09462c427ffc6f90dfe2c5437d8b1906a62c0c2f983af19093ff621b809e9ff7006c0074c6589e231927fcc2bf0d953fde16285250d0a1b2c7fac8231fe720fc41e4ff18162273a7f7c4750fba208a7f6c34b002a1eac3b381469fd71d947f4c7e30f511d1e38f87469fcf05240d54fe58b2a1e8c41887f29fc7242400742ad8c460ab41114fe1866a01141e34c31984e1bfc37c8329064a06ac6188183156d3f7e2d68f078c323c1a3ebc00b0fae201c3864fdd9e36058a7edc76f1e8b3d141b7438b86760e2a7dccfb902053f662bc84209faf0c5c2bc81229f630b540da4fab8ae23ec423b47e58ae21b7c7d587e49f9f04cc2968fce9fab1e1411842cb82660b2c177832c9f7f0bdc0b28fbe9f873f0c2854fd38b5e055a7e8c19103d53f3e2a9858e8cf30ce421d85531f9219e42c783cd09b60d8a308c6ff088e18427e6c5790af60cb27e5c6ff0c213f26293852906c53f1e1e6841c9f8b1e5c1864679887619e42c74fc388b61174310850e9f830ce41b04fad9f5a0c3233cc39d083919d633a859d0cf13efe1308fbd8c3e08827ddc71f0fe13ee62b88753107e1f9a7dbc83f0ef13e9e16d8fa69f6b157c2104fb3826614dc02f810a9f631f9c3eec83f0fb91fb638e87ed0ae13ebe2b887e50e4221247b74fad8f2a3eae42588488e931d247d4c8330e69385e70f84ed1c2d3e9e15982651f430c347d082289f4b20fc3c24fa3861a3e863c2883f0f2d3e7e27086909f0300847c04f9d903e1d2a7cdc5a706c13e660f281b69f2f17643494b97972e2e541964f9585de06da7c9c353092d3e4608182310eaa3e3e41387869f1b186c2d14f8b8c2a168a7c4c5b70b453e1e167820906590476098811c9f0b14d436b4f838042003a7b3c3391ecd3e062de817a9eff08fc05a4f7d880a396a7bdc13105e6047279ccf390ed11f563e187d49ef30b147b64f77867a0f527bac84b0f1d3dce15581b687070cec1c14f718de2152c3714f6f8de21b8a7b6c6f30a4a0c3408187971ed720fc3a94f698dee181c186880f10221e6a7b3c48708bd3d9641f880a906b207c41a4f6386720e7c1c14f61839601827afc1b900c13d762d685a29eb7187c2d14f599012212c3e648039062200a7abc24b02b13d5678d815e9ea71fd42ca4f518ed61cde40387369e9f13bc79f4f4d8b160cac194805d01553d2e3f187b28e131c240054f49802e023a7a3cf0d0e952dd637f86fd16e91c46005870f8e221c3a38ac7150edd3d1638a87b49e870cdc79e4f41821e03a404087490e4b20cc3924f378666101479b4b138dfe1bf42e385c916253cfe19b8f3e96eb171c2e48b749e7f126c79ec37108aa3cee3d78f3990661f4a79bc5e90e151f0e40f87c29e6b00fc799c3511e631e8c38187018e02002a797c1cb02b13cb600a81469e57048452b47678e2a1d9a794c6230b453c9e37d86f90b3a3c5a792c33d07d60d8a229c33708a53c8e77e87d09def002c77b81468fb31f8c3ec47f98ff21652790c3370c5e3c7e2ca84530ff31fe478ec8070fad1c1e2ca87f50e0e06dc3b481d502c53c6e2ca876910661fd278cc6fb0df2188478bc2ab0d5d3c560c181609e271fe42ca475d90621d72788c3350bd23c0a775ceeb0f853c3e1e4800b0f863c3640f87089e17028400b80909e1316cc64e4aed8cae2bb25b4c65516d13c1e37e86fb1e0b0904322470b8e160f2a3e3c7e30f8d3c0e38583c89e03007c007470b8e161f0a77fcef10f813bf641887a29df70cd42ca4ef98486191277bc75d10621c0277ac017001d3bce3fa8ef190661eba777cc0318de13b463c470b8e162b863fb8594958f1bf437d8ac715be18ac5704eed896a19c2775c81f0fed3ba6419876898930ccc19a8c489dcf060c6114ee58276058a771c5bb0ce5113e19b844e9dc310cc0fe85c70c0d) (q (ReplayFast.packedGroup 6 0x2d54377857906560c5c1168b51099218a43428c07104a1c64397809b021e048453947bf8df21bfc499800f00d61cb437e80630f0b009401385e2845b1cb42e086fd0df22d5437d8b570dde02bc05989d515ea134431582bf045a1a143c2883f10451e3e37e86f916aa09d401489d48e3f0ebc1af460980d6012439686fd0df61c7c64a85a5029f186477c406b8e5a17040a786f912661bec5ab86ff16a61bbc2c0857906560ca418f831703a62afc0fc85f505862e2c3df89b100d610dc50d86090216202440980d5001e1c8438e878f0e66005c04e8125055229cc58f811705211efe37c83291266162c1958ef501551e5e0f381768e5b1bf437c8b550dfe2d4c3cb8aa90b8a24cc2bc832b062e003c39680d5002e1efa396c14f0e5a1be4499831f0652074c00786fd16aa1bfc5a98797155217142bc832b062e2ff408282a900c603b404181248f7f04845ea810f14e51e5e0a786f906520c940d580191266003a396c6f912661bf45aa86fb16ae1bfc5a98abf0bea32142e185c516722aa4016800e829f1be437e8b550df62d5c37f8b530e5a2aa42e2814f157e05542fa85a919090da61b487799de616520a7c1cb029d1dde2ce86448e7f3d943bc472d829e1be437e8b550df62d5c396862b0c522bd45a88149016601a2396c14f009204f437e86f916aa1bec5ab872d13621cfc50d80690a4a0b140a48af504de04ac7c8473f829e1be437d8b570dfe2d4c02c87be8e5b1be437d8b570dfe2d4c3968149157e17d41258c948e5b1be457a86fd0df22d5413786fb16ae0afc37f8b53086e07fc097814f009204f4377857906560c5c11887850e2e1cb43cb809b061a01b408b812514e5053e09e86fd0df22d5437f8b53029e170c2e28b39155200bc4d88777025e1fa40a48af50dfa1be45aa826f0df62d5c15f86ff16a6171455485c3167208c43c287170e7e00c44ea84d1019d1fa63bb86f90dfe2d4c37d8b570f7f2afc2fa8c950b5a3d5a3bbc6f90dfa2d5437f8b53029e170c59c85c5155200bc4d886fb16ae18ac3148af516a2052455f806b0eed053e37c814f047e2bd2360c5a90dfe1bf42db81950bb9053e37c86fb16ae1bf45aa826f057e18ac112814f0b5204f4377822b0f0a1c5c4118685099a2ce40ab85cf0dfa053c2d486ff034e17720a7c6fd0df22d5437d8b570dfe2d4c64285f5157e1b042d6814f191218ac57a46c18df21bec5ab8c850d82322435c8c8f0f47188c37d86f91e2d1b0637d86fd0d823c12381c7f30b291b0631386f90df62d5c6428bab027a24c437e8b550c2a185c647824b0d822bd408c849508c609bc63a86ef187a004c1a882310f461e1438187170fa2208c22884c30d091eee2ca8eeb078d1dde0598a1a8e3f1bf437c8b550df62d5c315862915ea2d4405980b1143627540958525058a040c26882750c9b033c3a9883f0e7d179638d880e80d703dc0dc85f5009e01ac5d645e38bca165c2f1443390221eea08cc64d0b32191a080c6ff0dfa1bec37c86ef16322c5458b890715fe10cc26685c30202273c096827502322aec0fc85f50e3e182208cc6f90dfe2c5437e8b17120e2bfc2e186fb16320ca418f87e90c562bc408c8b030be632143df877703a51efe37f86fd029e05242f247778df21bfc58a86fb163217cc37e8b17120e2bfc2e18c850202273c13a84cd08661bbc19483170eee18240f981fd03fe2b3c54f89ab033e02840f54777825a1c7e588880c82331be437e8b170202273c13a812d120e2bfc26686ff162a10cc38f804900be017450389ab03fe2c2439687310e2e1c6c3a9879b0fd6046238fc6f90dfa2c5c37d8b190fd218ac5788101139e09d437f8b15120e2bfc2e184cd0866162c2c08329063e0ff40e98341027a05241cc8a9f0f7e07f40c6871f0eed1fa637c86fd162e04044e7827510161bfc58a890715fe170c26684330df62c64377858b0b02325434285f310522c0c38d87bb07323cac1a083fc82031fa437c86ff162a1bf458b890715fe170c26686fb16321bbc194831f1616242405880af15e2281c15f826f0d0a040441181d30e2e04f47ea49098fd21be437e8b170df6242458c4b0b90161fa437c86ff162a1bf458b86fb16322aec2fa8c95121318ac585480b8fd21be437f8b150dfa2c5c4838aff0b8610cc37d8b190dde189c48485a50bb616743228fe3157607e42fa82c30c12202c38b883d0d9614940598a069fc724242d286fd0df61bfc48385db0b3a19142f286270fd21be4194831f0292074c7f88f2b80921be437f8b150dfa2c5c4838aff0b86133421986ef04ea1a144128719020204b43978a0700b226ac0ff809e8203012437c86ff162a1bf458b890715fe170c26686fb16321bbc7fb81010be626ac02e8b029213189c3f486f90dfe2c5437e8b17120e2bfc2e184cd0df62c642c58581190a17d42f98abb160624241fe804900ba017c4d58a07020209d413789cf161702c45784909892a1fa637c86ff162a1bf458b890715fe170c37d8b1912122c2c31487e914af0d847cd85ab19111fa637d86f916321bf458b8b0b0c521bfc58a890715fe170c484858b0b02295c58183fd00923cac61f87e919293cae2c0858b0df21bec58c86ff162a241c57f8a5716060ff402486fd162e170c4848c850fd317d455d805d00be26ac50387e904e609d454f89cf0052) (ReplayFast.packedGroup 6 0x1be42c585810af20cac18b80d502422a2c06c80db166e2dfc285840b13ba1fa40a784871766311463883f507b601aa125c0850df61be437f8b85058a149437e8b830dde16042bc832b062e18a4264824b01aa048454580db16fe143c2858695089a1b1c420871908e9092e37c86fd0dfe2e0c26486fb170a18a404282c50a4a04ac02d86ef0b16160407f87550eb21c6438e87df108a11dc365834107ea01ac0a783e11765022609582750c99021637c86fd0dfe2e0c0448b6d09921bec5c28629010a03541628525025603dc4b586ef01fe003c05b8753005200ac38b8ab70e5e208c13986848113021437f86f901122dfc28185870b02092c37f86f912d6161c2bc832b062e003c00b801b024a12d45458b77018227743f4849512110226273808501ee1bfc37c896b0af20cac18b8f7701de0494044800e810b1bfc37c857906560c5c0908a8b010a2dfc06d84c313ba1be437e86ff170609d426886fb170a0b14292812b0c9b193407f44c38df21bfc18b85790656048454580db0ccd021637c86ff010a130c4ee86678fd2053c60344c3810a1be437f83170af20cac0908a8b0df62e1437e8b830b0e160406080bf16ee040439084c316da115c28684b70cce1aba261c6fd0df6118c26147218df21bfc37e8b83010a1bec5c2840b16da130e3148c070486046223ac7df08e9021637c86ff12d60214007440b8df21bfc18b85790656048454586fb170a1bf45c186ef0b0e16042688275018202fc5bb810108ae12dc286864f0d2a102c315821515ed102e16285250d8e3fd4340424b829e125a042c6f90dfe0c5c2bc832b02422a2c087805b12d6092c205806b07a202144de8051002e2e42205c3b30dfe1be41e6840b16cd092e08780f7002e130c3f4824b17c9130e07b8f7e88171be437f83170af20cac0908a8b01b22cdc06b8113021e24c441d883d0e421c5c3e687e7002e1bec37c86ff170a1494095805b12d2259c37e8b830dde162c195832901562e445e089bd002210ac005857108161c4c26184cd1e8924c637c86ff062e15e419581211516016c37d8b850dfa2e0c2c5858106520c7c4d581d307fa2b0c49889b115ee18ac61381bf176524c616285250dde16042bc86270b5610c449849b18df21bfc4b58215020202fc4ee80b10fd200ac00c8f9b1862295a4d5c6fb0df21bfc5c282c50a4a1bf45c186ef0fe61b2c57b82150fd2040405f89dc86c316bc1b0422d87f208b403542318c5609bc11849338a4a040e095810290172ddc3b9c65502011d0637e86f90b76097c30f86728ad320443b9452383960552218c6fd0df6121430b86428613209c3a041178f320c3202dc05b022b1be437f893280b71be437e86ff1706045c4ee827509a2012437d8b85063e016c18482c5058628a456181051f66016403589bd0862177202dc6f90dfa1bfc5c1811713ba09d426880490df62e1408a85690a4a148c514806b00be016c56189bd03ee17760968c52822b005c08a454996da02cc57b41158df21bf437f8b83022e2774268812d00921bbc2c585870b0215e41958317024a2a2c08a85dd01822ddc00d841d096a2d9c0a7854908ae121c5bf83f300d60ed44058c6b17a23ee41168073145201644de4549822e1bec37c86ff170a1bf45c18b6d016e18a408285488bbb1be437f8579062e0cac0928a8b022e27742ee80c116ed177637c86ff0af21bf45c1811713ba09d426886ef0b0e006c25a84bb089a193c2ee862709121a047f78b6c8bbb006c2c585dd1fb23dda2eec6f90dfe15e418b832b024a2a2c37d8b850dfa2e0c2c384b508ae140c5b686290a93301c0878be4822b1be437f8579062e0cac0928a8b0df62e1437e8b830b16161c2a1854d0a922dfc5b38b7706fa12d420e84570a062db42ee8629180e04545f2493392d6003a3f4c6fb0df21bfc5c286fd170618a43158b6d01622bda08bc0490dfe1be437d8b8512d61bf45c1800f005200ac3f48023002e2adc2f1872f151626f41398b8917aa07ec08b810f1ef22ff40828a289263143434a86c69213316437f86f90b0e15e463d84b5093a2dda483c2750d022096067882b0e8b1fbc3a2481d8a4a15c2407c01d001d2036162810290171bfc37c842f084a2d9a3f9c62b1ff11dde38e812d0e8a033a397c6ff0df21cbc2e187768e5f1bfc37c872f169502162c5832b06520214055471b8e361cc23f4c57906560c5c00b81248f7f0064007472d906620720a7c72d0b36053a386c70d00151e3e2d686448e5b1774007422d8dfe1bec37c822d0e5a2e120a7c6fd0df6053a3bbc5c9156d1cbe2e28aa6815f1bf437d80af015a04622eec019003617742cb85990dfa1bec37c85870af20c9418b8243043e046413084891dd917762ee86190dfa1bec32280b30c851cb62fb8ac48497092c2d680b50052055a2eec5dd048602f22eec6fd0df2161c2bc8325062e12241218019003612d42ee85970b3219c4304c261043d08b637f86f90459177637e86fb0c321912116c5f30bf22b0a035c6ff0dfa1bec37c89330e5a01ac11685a5001e18242f185dd0b3a191432180270166018a304c02500c600b42d286ff0dfa1bec61f85db01661dda116c6f912661bf45aa800f045a09cc3c78aa8845b1bfc37c8b530df62d5c30485f5157e01ac3df8059136210dc0ff812f020a012439685c10dfa))) (q (q (ReplayFast.packedGroup 6 0xde44b5c96b190d267628183d492eb2b2437e86f915c6194c56f4609805e193c192831704c2193c2c3857909761952017cc2f036e0aa437e86ff005e178c2da85790c9e06cc2c3813b0976315c199869d00da202c793838d0af2162c21081b90b3e16742c08325062e118422e850f08c60f441eb835318861dcc6118fed044a18223b9c58b0b020dfe0e583fc805f30bc4ce864f064a0c5c13081b310160cac34e806d036e0aa47eb8c8706fe3c9c2cf859d0dfa16042bc89a908c200bc28783d11e9a25d4328877293530de41298908805f0cac34e806d036e0aa47eb880b1e4e167c2ce85810af2118401783d10a1d0dfe2cf837f001d267632785be9043201c410499b82723cb241bc807106d25d64ba815d14aa01c44d44975946601c44cd480b9016167c7fd402f8d3a01b40d9802f1e9a20ec53a80711365259e4de8b5e907701d403e898c901725d42ce880b1e4e15e44ba85bb0b161a7403684210b020aa42868f7713ba15e42c0850d0b0e12cc37e86f91076259c3978b6116c6194464e483b907632824b5c6fd12d5210637f86fd1081259e6308a27194900be37f86fd15b22b945738a3f00e6321c4ce89670b8600bc56949758af2161c25a869d0af2162c03684210b023c9c18b832903d606dc154850d1eee25d44ef8c5693bb277462b4975865601b47eb8c031dde043c53f496b92d625d454a85c3151d27e6154822290771bec37c85810af22d7c5ae89f90d3614341548b20904b1bf4412883a9453269c0388a50944f126c6414a1b8af2162c03684211942315c637883d080a27e241ec4a318ad209637e883d16ea20924eec40518dd21266278c8f17fa3d3c63a436d86660db241dc83d16861714552480b836e05bc11147f39dea2f82397c72f18ca2fea397c4ef09d62fda371cc79193a30bc2c38579064a0c5c13084b713b91aee39786ff0dfa1bbc17586e31092213c425881110761e040ef81f303de202c54b8ab30d721aec3f94a158f5e20cc3fa8a079926179c2ca49f98df61be45ae8b5f0d322d62411c6fb0df22d1c59f86991689008e37d86f91046008c59686991655277e24e8c7893bb094c24f8b0c93ab05f42f149cf97fa319c2f5804709e20f2a411c6fb0df2208c593469d8d3a2f824b5c6ff0dfa25aa4dfc33302763f72387c59500161c3c3fd49ab894632724cfc99f135631724cfc4a3133d26f658289b18ca62d6a4d5c49f189920f637f883c90171bfc37e86fb1015267e24e8c7e907b2abc5ba8b408e5f1bf437c805b0e5e20f42e38b4c92cf1bfc37e896692eb17142e38ad692d72bac54985c915a91ea63d4834c92cf2b9c54885c515c924c6199837100161ebc41987048ff31fe422a49098dfe1bf44848b1315f6171457e49098dfe1bf454d8a9d0b862a62483cf1b02c121065558aad0b862a8a41ec6fd0df21cbc55c46558dfa1be432a47538dfe1bf456f8add0b862b4232ac7530caa194c3288aca8cab1be437e87530202195457448258b862ac2411cb710d362dca40ec7fd0b29202e5c08ab50b922d2234ec59f1de9008e34f869d00451fa613082228fbf2af434d8ac08f9b300c2788ca08f0f1fdc77d478582763d523adc75b131e01f44cf475b80e601d45204727821e02040058f0d0e4d1d660958271019d18de31b863f0b451d5e10580aa8eab15543764753959a2bb4573473381a202ea398c2d90da91cae21c8fc68e431104294858e8e3f1bdc3034449889202aa38ec6fb050618ec34747198c3e1182364c2c50d911c5e2d3871e8d9715cc2bb83f88ccf13542ac843b0b1d19361908311015d153609586f3103915260058f4701c508b630b833f0912117a011c023002e1bec37c822c89873f6c0b0447787f20d7223ac1e7036d10c631285a284631874118437784e60632013c3eb00c5008e37d86f9045a1bec37c86fd170e016c195858b0af20c5c0138b4f0b86006c0928a8d06ee2f5421889df004626fc039842116d510c609486fb0df21bf45c384cd00b6170c37785870af209d40608b7d0976193c412868286ef1bec37c8579062e006400d858b06520c0c4df842103d610c2013c377004d10c637d86f916d62bbc03a8be0804f1bec37c8b6b004e26fc1958579062e0494546807317c1102e3f7873286ef162c2bc837708410c0e37f86fd0f09092e0ff8437013508c637e86f90b6619c2116c975001d046e30985a50b66168a07ec12f00e6153404d872b0e62212c408875b0eae046c18180fc829f0cec1d0835e822b16ac21840ff874200e2058c5ab0b4501ae0358a27142a03844fc406b80d629a406d8b34815f16f40f540898676105c1ea408586a60ff2035c0dd01b22a2202dc6ff0df225ac7fd86f90dfe25ac00786f90dfa1bfc5c1806b1452021402d80af13ba04b437784d1120e193c2c38579064a0c5c00c82610976202a02dc0850b02016c18f832b0df21bfc0358a290216162c2bc8329062e045400b801b01562f944848125137a2a2c0398b67083a0aa428180f4810b1be437f806b14521bec5c286fd170618a4315854880d71bec37c86ff170a0b1429286fd1706092c5b6806b010a27742688088810b01ac04286fb0df21bfc5c282c50a4a04ac02d86fd17061bbc2c5858106520c7c3f480b115ee03fc3aa87590e321c743c3884504621b2c09e81d3045901ae042805b0dfe) (ReplayFast.packedGroup 6 0x48202dc1e7003a0252011c02300b61d04617416b855206da08ac4eb1e79008e01181148203040437e86f912cd008e011816b0b0e15e425d802f067e18942d1845d1356118c643805b185e0ccc2c58579101e10841e883d706b2310c1c9834b200a0dba0b5c0230c4a0cfc34a85870af205ac11184bb08ba26ac643805b185e00bc2d181b703b20594412416b8c4a0cfc2c385810af20aa428787f682bb079c00e817a8047161c2bc84b30666016c37f86fb0b1630bc6438c9d133e057433f8c9b0c323f7c6118139004616ac2e78c930762310c2ca8393002a1fec5a28b410fc617cc3d44023805e008c0b1c33d0b45057634a86fd0df61be42c0857916f22dec34d869916522dbc0a6c2a90a19008e63c8695005e16042bc850918de008c50d84eb17c225340a5c1e7003a168c10c817a80b7016c08ac7a31941016e62b816b0b36056c194831700b6181c0db405b990e1bf40b58599005e1be408a8673042a0aa42c386710af212d424c824d0c9e0ccc0ae813b0df6300c0a585cf029a115c3238c9b0b2a1fd441987af0e6a1da421883710196058c0b0805b0a96043c0be86ba829b0ccc2cd85991eee0f4c22f83ff07ae0d64231837106ae310a0a5c5990dfa1be40178671093219cc12683330276162c2c3838d0762130c2d78ee6822b04540b5859b0b32056c2c38579064a0c5c25d826108ba087c0ec814d190e15e42c384bb1356209208ac16b0b32056c19283170cde161c2bc84b302ba1a540b5859b0b0214347bb83d307fe045434e899f06660dc441187b50e2a052a34ec8491915052e0ad813b06520c945ba882502be06ac0ea814b0365057662b816b0b321bf437c802f0d3a19cc126872f189204ec0ae82a90e0d05762c3816b0b321bf437c802f0d3a19c42bc84b5093231242c5841b0d2a166c2c0850f08be07640ae89dd0fe51a760b5859902b61a74377472f8bd631ba0aec59902b604ec1b887af0f6620cc3f187c10eda273c0ae817d029a0584394c24d043d1bbe0ad816b0b32166c2c086950af2143c2c384bb08c215e42c086950a1e1cbc371416b82d600bc37e86f90b0e15e430f8671096a0cfc2d1443182761ebc3b4836f0b8e05820b5c16b067e00bc218469d864a0c5c337416b82b6162c2c3816b06720ec42d08325062e1e8c3378c570b0215e419e85090b16106c2c384b319421cbc48b893906ce25320b5c15b02d606dc18b83290c0f3bd40f5416b82d6315a2e7c5e7192505ae2bc85810f460aa4286802f0b4618640b585cf10661ebc30383d507fe267c1b846078af21604286858709661bf4650872f193a321c41e8c9b0cfe2dba2e7c5790b021e8c286858b0fa6173c1ea8ef51fb1173e0b58ca10e5e327463c883d08a9075e01786fd0df2161c2bc81d68a9b0c9418b85990fd102ce05980f2899b1f8c394435787261eb477e834a84df128c1b8414d86520c940a681aa83b3162c2c383570761075e30f8eec82d70ccc19b8c4c822b162c2c38355076100be017859f022a05ac00741158b3e3fec2bc858b0d3a01b42108317065207ac2cf832b063e3c9c0d981b705523f5c0eb81d913ba0f447a68fb304de3c2434e806d062e0ca40f581b30b3e15e42c5842103b227741e881d7036e0aa4793802f064a06ac08a877284df1a740368317065207ac617813b005e05f40af876f0f261ff437d86f90c9e16fc2e085cf04de01cc4d288631346328434b859484df1bf413786ff0df61be437789811492290c5238a3d13c610dc0ff854b099a153430385e50fd509be5228073134107660eb869d00da0c5c19481eb036615e42c5842103b23c2434e806d062e0ca40f5802f0b3e165c19281ab1e0e0524563800f191200b43a941d983ae1a740368317065207ac3a541d786561a740368317065207ac0db82a91fae06cc2bc858b084200bc2cf85970dfe1bf437d86f9064a0c7c40589dd185e01d403e83d103b2075c5c68c571e9a3ecc200899512f226444cb8993058a09bc78481ab1e0e052464d862b130509be32786530b7e26142e082151ed209bc4c1480b86561a740368317065207ac0db82a91fae06cc2bc858b084200bc2cf86ff0dfa0c944058c9d0b6606ac0e580ab001e21040168c87121201c44d785c3136d242653c85c314d5202e18b83250c9e0984405484194f601c44dc480b8d3a01b418b832903d606cc2cf85790b1610847938581036e0aa4327880b0a1e0f447a6832b1fae161c25d81010dfa1be451489b116bd202e405859f0b3a161c2bc87f789761182080c6fd0df21fdc5b481008fef194432b8b068e9715e42c5869d00da108419283170c9e09844ba402f805e167c3df402f8d3a01b4194831703d600ba337c2a90fd1182633f865a82bb1bfc420815d0b92171459d415d8dfe1bf45b285c7167900be017815d0b7232720aec80b1e32057401781b705523c244b5858b0b0e0ec408ac80b022a1a74195806d1fae1bec6508c031936324c08786b9148d0576617802f1e12202c0db82a90d3a3c6409d828b0b3e05742df8c571942300c337833300861c6408784e701d21d2c40f87f7140d0576195869d00da06dc1548fd70dfe1bf437c85bf1806321c33a8499021e1824484815d146628c42e18a2c8c13315c199880b1e32328409d838d142a0dba017c02f0c1226a43278325062e09824d4c5b50caa)) (q (ReplayFast.packedGroup 6 0x290e0c1815e947f064c0aa4841802a210251ec3351e0528ce1268225043d28c677e834e8f9f1f3c1b847ef8fde3dda4f1c17d13c528b641b86a694530cec7fd444f88d6113a513c01b0711286e7f986fa942b13ac22a4a07821602d24f1c01502851d7e3af8ee902c1277e2f2884e93bb064c4e747778eee0c324e7c01902ed26f613e86909373022c09249b782160b4405d49b38a4e143a4d8c2070c1d26be2d5848b073a3f024d5cbc91796163a3d4c1d50f5126a63638ff31f8926961ec83510792268e23184e708bd26861298160933f12644cbc46308b9265619f800e93270b3c100832c93232e9c5d2832c930b2fec5fc832c930711ac31a49818cfe18ca4bac3dd07b233124b5c20d0c1d1dae410876a832b16dc0ca4805893e20124b3c49b06dd253621e8386832b06540bb46e19f5a1b8249cc7c30791245e22286e292130ebc369486387b20d42425c6b50d5a0b34360484984fa1a3a420c34d1fd6050a3c0c4050f020db241fc1d51dc920f62428fc08907120c22f48338b5612141b14791871a1e42418c4870da51bfe1cc84330dfd209e26a84ba904b1acc360830f0d75208e1298094903f200c3814819890a117240bc62108c12046798834c901f10147a583708f0f00843de43c7878e1f0c3c3480d8886183a405c43d0c1d201e30a85a50b451e8627687a0900b094c06547ff87423f023fec39b070d1fee2da839f070d1fd62da87f48fef094c77247f5873e0e223f9c7d908a21c441a3836e8ef31de41b747f187ae118c1b147bb866a0f643dd47ef89ce11523f5c3390b4e168a3f4c38d08c63f0232dc39306dd196632d86590de20b9c3cd86e08fcf166c007478b8f1616523f1c405078e3bfc1b847cf9e7611423e6c0c90e6e1c323e5c5af02b11f0627280ba849309240ac47bd8676003a3d9c3f106c51ebe17c81248f231e441c347a9849a05ea3d1c4ed070e0e241ff84990f430f2c3ea87688f3f00440a140b186721854058479d8e5a196a3cdc7ed10a11e6635b86030bf51e5608280688f2716bc1b1479187fe0f1a3c5c7d908a11e061e3838d07ae0d7a3bdc7d507911dce2288f2306a11dc630a8f5c8edf0e8400d80348ed313b422a4759880a0dc223bc33908ed03f621580fc8eaf09e47df475582563db23a9c4cb0eb11b2637986c88ea304ac406474f84fe3e1a37ec6fd1f2d0d2e198834a86a30cc41a846858dea1a12341c6f50d051b7e37886de8dc31bc437046dd8de21b721a7c331069d0d36198834c8d031bd434046c58de61b120a1c13902850dae199836a86df0ccc1b741478272051a0a2c1390289050609c8140813f04bc04f409b825e026a067c12d019d1b1e37986c6878f0cd41e343c9866a0f221e2c33507890f2e19a83ca8c0b1bdc302474d8fde1f3a3a5c7ef0f79002e3c9800a8e831e4c3a8473b8f261cea39cc7e30e9d1cd63f187388e6320443c0472f904e1e2a395c83f0f951c9e41f87908e47201c40c4719900e1d3238bc81f10091c4e40f87228e0f20c440b470590621ffa2cac7fb0b2915c63f885708dff1fac2b846fb8fce15c2186c79d06191be63cd830c80171c4c00546ef8e0a002a228c33708a1115619b84548ddb0ce4007409d825e02720b0c13b02c1057e09d815e86e30ccc1b846eb8aa61caa374c6f90ea91b9e37e8f9e8dcb1bec39846e3826e1d5a224c13708911b5e19f8718849704bc12546d586723f22369c3391f351b4637d8f8486bf0ce41af40ab826e02aa085c13302150f4619e83d0824b04c4092412182620482307c6ff0c1d183637f860c86bb0ce41ae436386720d8a22ec33f08b9116e19f845a8d9f1bdc770435b86720d6a1c4c33b07110e1619d8384870f0cec1c3445f867e117a230c33f08c10f3e19e83ce87a70cf41e946c18df61b5a349c6fd0d251aee37c86ec8d231bf4348468f8dfa1a3a346c6fd0d191a2e37e868a823f04c408f41238262048a34ec6f90dd519be37c86e88cab1be437346478df21b92303c6fb0da9162e37d86d28b0f1bec36845818df61b3a2bcc3390e2d0f5616a8fb28317062c195c30d0f320ca64138770862f0c342b88fbb0f3d08c608280f2822b1e541864101861a1e843cf409582763c5202fc33309360452011c7a302021d04011402f82da003a011c023005e0254080861d067e0cac2d185a70dfa1be433982310b1616042bc8329062e3bd421081eb07a20f540d981b707fa115c02f8215017915360218726865704043a08095067e0ca418b8ef503d606dc15485810af2143c1958317024a162c20d8c6f17c2300c3e689dd021e29da261c047064b0f647884303808a3cda080c095067e1efc62b8095067e008c017832b0b16161c2bc8329064a0c5c31285a30a9a0aa400784bb04c2048400b842103d60c0c64e8be11356040441d8654829b0ccc0a6443190961dea18fc33f1de9075e1f581d2812b1e8c04a414d8276130a04ac1d70046053436085790b160254210832b0b020ca418f831708620cf41e883d50a1a0aa40da81d300be049407644318b0215e428485870966327450d8be0829b025418b832903d615e42c584210b0210c419e83d5029a06da04ac0950b9f0cf477a40958b1615e420d843108ea016c1958579062e0252218c5810af214246508c7918de13ac37140238046315a1abc28b03b306e40da40958552) (ReplayFast.packedGroup 6 0x1fac24b80b697832f045f1804315d630125e0c583170e16242bd858d09ce2ecc4d5804315d62fc25d9c0011695262e35c881a80df04dc098807700f601bc4c54bad871a05f42f04bab826e04c47a44ba7826e04d40194b97826e04c45c8c01f082e023a5c6c9a70096280a5c5c01b0b1204dc2c6813507622dfc01d4b8798ee2e1c5c5804317b92e2e552850318012e1e2e78aa4970b04dc0998060954b2a945c38bcf00862e125c3caa5008a2f72552caa5026e04cc0318b870082011c5c4caeb17252a9600b858d0b062a925c3cba3007e2e165758bf48c8b1a1c3224b838c3a168a5c0c6b9103d2dfe1918327003206aa5bec2c50d8d2dee30c821e946328c43d64b7988c602e2357c22501710a6631182990d5d2dde13f827702f109260e4824896eb13bc22a4b73852e0cb25b8c3a5148d25de4c680bf12ed2dbe2028930897b07fc21b871e897312f42ba84b896db09d434047f39e961fca5b5c56302492da63128b691ef6088a5b4c62505f22c0c091855708c12d9e277845296cb05ec0bc821f04460bc4101827f047a0cb25b1c4db09a60e220e8c5bd00421444287855309560e2a0e7c1cf03a20cb25b0c45116bf3c8c1a7422f9f4608ba4a6c41707a11846308894d1f952d76100832c96b716ec7c64b5989ae1a2a5abc49d08a12d561e9843f0aa6108246fc10501d9231e22189b0832b064c00c85a90b6e06540ab8a3f02f20bdc13b80228073006401c828104f6231c0ab4449839606d201cc033089200e2445c3010ac6048a433c52b0c0d0916122815090c300640b9485d90c22254445885c90c3237c430807d10cd237e038888b11bd2d4e0da81b7039207140f2832c90db072c4364b51887a18325a7cb430d3921b60d981b5157621b2492c53512492d361c9834c969711ac42b4b498d361a7c4ac4b478ae60ff25a2c5550d5619ba5a1c2ff05ea06da5a0c2f71f292cfe35a86150d812cf62d78b2c924b2b14492860696770f4459cc5af0f260f4c1af84db0aa6149c21d858e966f0f447bb838707161c862a88720911701d4039888a96572aec0f5486d8396148c4368b2b02b1286e50d86c6965b06d40d9815502b22ca41638b2c96570b1c5954b35836a06cc596c2f11657080c1964b2982b209fc0aa4ad3848a068c0ab486d8396148c13f815890bf217c43885f510d925c60108ad2929f064c4a749638a5e163a4a7c155059e055a49fc021071524ee0e481b4924b0b340da48c78b2e05e21fdc8c7127617d449f43f787f615fc1fb48d191a2249446185f51255234646885f70be6235a468c8d10bf2258a482c6730cf6135c3494657920a253c32b8970964300640cd8172962713ac5894b1f8aa61564230416982d206cc58e8af104160cb258ec1b7059206ca58cc55f0d390a6e14d8107820e03b2195c32b03092c5e0cf89ce962b112c109860e8e4313543904b1387961f5422a4b11853a06d2585c3e9073a163a583c5bd00422c1a584c1b305de09e457b4b0782ee09e40db82ef15f72bec0db4b0385f215740924aff8aae049257ec2f302492bee0d98af784120b241964af584f20cb2578cf9502e52bbe0e281b295cb00745724aed86e61072573c137026a00645734aeb826204cc15480ec8007000c56c4ae7832600ca1fac13702622b92001c85500060ce4573400388c61624191813702660c742c68583064e0c5409a81390006164c1fa8855182e2e5c03180b500c20f5c12181b906a2125c61286d1183e0fcc3d286250e2e180435c8c290a022ba615586b287eb0fd442a8ae690af2b8c1a84855826a04cc7bf43f5809204dc099858d0b060cf442a885707ea014442c4ae7827204ec3df8c1295cb079c0464865809e2192571cf2308a52b7e24e8f4295bb04dc099806295b304cc09a80b695af085407649d7826e04c409a89d712ee01cc4e54ad58c4a1172569c5bd070d111e223860c95a3157408f4acf81960dc4566c73b0f692b2e2698ac98ab2163a075c2f30aae03ac0904ac78bd613c41e5470b866a1c2a0fcc5f503f126a626b86908adb159c2b5856d0d360b844d446fd850e1bf20fcc1f90c092b1616b8606958713943494ac18756178255fc50107a52aee0d982f10369264e294852f08bd008e01189928e43008c39046678046199a33cc0230cf12ae60118fce8e9f008c3a742cb80460b2a2c7c0230b1d0cb6011832c86d7126c1b54ab787ae0ffc1e84ab5867a3fea559c33d1f052ac619e800e955f2a8c5434aad81b6284a555c03d0e21277e4ef8f70903718d422987d91035277e4ef871e955306e40d947e58a9e0bb43f2477388d61dca483c90706a127164f780bf1389286650c8a7101b22c7251dc50501dd28d64f08a3b01ba28d21dcc3b90e1d2a9e15781b4954b1bb41f9490782723f923dec13b120d008e55287bd00452a9600d802295472ccc06c8a24953f18642d14a9d89da114a54dc04707952a6600a834c8fcf006c3f34a978eba051a54ac28b09ce1a92549c1d503652a4608280bc8e93043c02180e90e92032a547c2a901e91fe624f87f8951b1d744cd4a8b80863d02544c50307a529ee1fe810501dd29e61be800e94e7074c0da4a6b87d60f42534c48908b9295e2f483c686d319441b44a5580420e22528c6210b45292630d84b6807300640c98038948f006c1c3481f903e1802522c01506a1)))) (q (q (ReplayFast.packedGroup 6 0x147c51286c102ce18ec31c80b88c5307ec3bb41678b060c74099851f144a181c36086150c4e04c44f882df026e25f444286970b1a0c9c511827509a218a47e58a2103fe10dc36286dd056a0acc4fe89ff0c82168c0b389fb0b8a1a1441482410e36074c024809e82cf0c8c19381490356059c0db46dd826604dc4be81ff09a209d437a86270af6049c18a8101105a1b82362c1330a3e28942c1831d0d872cfc30346298266160c18e86070d82185444286b50bb315ec18a811b0d75147e098813313e20b7c09b897d0d2e163415c851f144609d426885d90d86170431486b70d62134413a86f30af6049c18a8101105a1b12361c6b704ea13442ec86b10de604cc09b897d0af6049c2c68327062a3f2c51081ff020220b436186c58dba1a0a361c8470d6e1ac41b486c30d8a19fc64b884d8c361aca361c133064e16347e58a21105a04dc4be843709a21bcc09889f1024e1b0c08985708d8713442bd83150d861b865b686dd8c9e1aea2ecc6f3026604dc4be813113e20da42bd81270b1a0c9c18a8c990bb219bc035854f0dba17047e58a2103fe1b8236ec131026627c42a786f3026e25f4093866d144207fc21b8101062e20b436186848cdb1634193860e8bb31bcc099813712fa049c2c6864f0bb21704341882d020218a60fb81ff13fa25ac51045d98c9e0da464c86f3026604dc4be85890262049c2c68583064e3f2c6468a2103fe170c2f98101142e2864429882d0dba1a04314806b0c4e28741a984970c3e088c33686d68a3f0ae437986b7026204cc4f882df026e25f434b83690b120c8c093858d064e270c358806b0bb23f2c34886931442193c31381ff0dba21344298ff302021b1c136851f13fe18f450e45d986d204cc09889f1026e04d44e389c90bb200ca4e4c137026a00d24e3c017021e2fa24e1c6b70b1215ec1918315138619bc34786150d65270e098813313e21a5c33080bf14090da62bd83150d2a1a741b4490d826e04c44c381ff14c52056098813314ca036c50847df826204cc556479b826204cc09a89c301b6272234fc0d90a4a2a1a34bc131026604d44e680d9138d0da62c1831d0d2a181c09b813102661634035869f180a26b41b481f703fe1f7c4b58b2e86d304cc5068583063a1a543038b330a4a0b140988a610a9e0bb409a89d1026e26b437881270b1a0c9c3cd830d0202214c4168f6f0c9e20545978fcb0b820da459885d3163610d4267831686d304cc5068583063a1a543038b330a4a1a5c0988a610a9e04d44e88137135a24343788003024e19442688b270fda1a1421a842b0d722c6c1b48b2306e6314240ac1270202205409a89d1026e26b42c48323086e12f418b85c109a21a44598479b826229842a782ed026a274409b89ad0de21624191812704e209a413a826d15422be45988af30baa2cbc21b8aaf0d222ec43278663164a3dbc59384bf0f352abe2e085d90e3e2c6c40984cf0fd917562c683270baa3f2a34fc13102661a7c34d8aae980b04c40998699155b2ab45334c03826e04cc18e832700c6074a5fecbf517260f745ff4bfb84ee09825fbcb630b1d2f9610081d2852f0a5c1104be1852a06d25eacf9d01c91de619983930ef12f46008801507c518a626486290d012f2e296810a978315740904bb1850618f434944918086002a245c48b0922163a5c6c7db08a92e2e09d800a8f43011c3d04b89871210ec1c545ef8bde18d25c3c3d316bf10e47bb4b398742289a587c7c907952bd6154823f043608842cc816b036a055c10082f703922bd256cc2a903692b2e2b1866e933b0cf44ce4aa583d2078c1964a81844209dc11149db879a2ce240bc4390c42264c31088171596117a1b0c33906c1241e19889068fd716cc3f549ab8a6a1602420c3371e3d1e7e2da839f0b4e177a004c0091549113e0df879e8013113c00483ff170e139c56f444f889e00241e6894d15ba2e32227c009079a2b745d0803f15d62fca07ec0fd007a010c5c940fd971e00fc5dc400997562f7400481370266009c5c4406f88c62b62004cb8d07a20f5c03785890af604dc099858d0b0604d47b0800913562ef422780fd108205f45c58032889f04dc0998f5e80133244021813702663d8403783d107ae001c0048001089e1c0c77e8c41069a03f61c680fc889f179c6008507193d03f609b8135171600d206bc46b16be113a037c33d170e11342c4857b0012139c5e5806f176201245e084b717a22f542db85b5093e11543e98ef11f523ba406b826f160a094c61540d78b1a0c9c307849f13b604dc0998c2d0fee094c40281f3134e280c06b80fc93b704c409a8b0f150202fc4ed4bd5867a01bc54fc5a5153d2f462d28323062a098430c8f88978b07ac7b94bc197562f9c0218aeb18112ec65d58b8d971a2e2601e804317112e365c7803f17a101be09b8131171a0754037809317b92e365c38bcb17820f441eb844d0b1215ec27384b7171a16d45cb838317aa0e7c5d88bb3173d2e362738b8717962f045e28b8c97ab00fc01e8bd195d62ee25e2c137026a00640cf8032971b04dc09a8b8d1756127422a87d31de23ba41b7838d007605f40af8b9b007a2f125c6c3150646098422685890af612cc09b81331742316c615849f04a62e325e0c3d107ae04dc099802717562f025e5c33d170e11342c481330b0604d408d85b30c3e) (q (ReplayFast.packedGroup 6 0xf42093c6ab0aaa1a72089c7070c69040609b813114ee26d40388ada81f71874257846081f31864121822081e3069c0aa40e18b4a1a1c2ed40dd83b2027e2f38b80810b04dc09983d717fa019c7b08c0280d704c409980f1180204c409980f9010a038406e8135138215ec18a806b013e1aec334866b13de030c4f3406b86d20c742c1806b0d8204042c1831d0d821b82035c0fb026603e404280e1026e04c406e89790cda27cc21b81ff0dee04d44e08369024e189c08989f70a320ae436388450fda132c26284d113da27bc4fa863d06ee2794035826d0ad9044e09980f9010a038409880dd10f60c742c186070c2a044c32085a2822703e404280e101ba04cc098887b026a18dc05c40fb81f2021407081330262037443d81350af60c742c183150a7a15044f7806b0d761a7433286690b461acc360863f0c8202e2042c1370262163419380fb130e021421b860f14c50216042809f86d20c742c186c30201021607c879b010a20542688275013e04c409980fb13d2146c09381130ae21d1c067411381f2021440a8131026603ec4f4851b0f3614f42748a5f09a204c4448857b063a160c18a86bb0d3a193c33486650d66168c36086270c7e2db47f78a5c810b027c09880fb01f204cc0c68085022614f42a08a5f06ee01aa04fc13101f62244099831d0b1a160c19386f70de21bcc531806b14ce3f2c2ec86c0810b04c407d813313d203e43cd85890646132c26284cf14ba297c52c837700d6059c4868085013e1a443498bb10cc618e45258a4f0fbe0afc13682e70ea9027e0b3890d0262298c0c68137130e170404f840b10261c7a042c131026e261c09989e90b1a160c0248051010a296a0b3c58d064e059a0c6c131026e261c2c68327086e10d45318a5902cf174c7e5411381f204c409980fb13d2146c3cd81270fda1bec2b888450eea3dac3a3811314c617545158271019d044e07c8131026603ec4f4851b026e261c3cd83690b120c8c18e85830c0607fc0b386270d821a4c34787df0b8216cc36485f30bea296c51a818d14ba044c098813313d20b14182804912650c1618e858d0b060c9c0e983fd0b5205241a985de831b04c409989e9063a0c9c3178751149601240e9813d029228ac138818c82cf04c409989e9063a160c5be8a670d8218ec089ca4b04da033a07dc0fb0b060c7436180fb06d204063588c9e81f704cc07c80db0b1a0c9c07d860f141d03ee07c80db0af604cc18a86bb0d3a193c30d8101102a044c07d86690cd6282c0628a00822703e43cd84d104ea04dc09980db12f610dc37b8543024e0c742c187ed10561a0431386c10d65040609980db0f36198405f8a0081f704cc43f831d0b06146428b8a13141218dc36040f9820216341938305026a04044e881671662134413a83090266283409b89ad0262298409381ff086e044c07d80f90bb9044e098811114c103ee089843703fe0c5c18680fb0816043c12541678612040409a89d10266283409b89ad026229841b485890646049c18e85830a8e059c138826904da2a8457c8af30baa1984597806b086e153c25e86c10d1e1bf4551864f1636149426787e4897b04d44e88133141a04c453081270c4e18f431d8b25154614842658a1a861304042c683270dee0c163078b2e82cf04042b2854702ce04d44e88133141a04dc4d6813114c20da42c48323024e0c742c18327061a3f1408b840b0e8a0c247f98329163612f45508753164a0c143608693154617042e985250d920634597813d086e17d404f8abd0092074a25ec1010aca151c0b38137135a0da42ea84bd086e2cba2b2c13114c204cc17682e500d6198457c454782660404506813114c20c742c182bd058a2bcc2f28aa2897b04d44e88133141a04c45308589024e0c347e28ff306122c6c37e8305164a14842658113062d0c263a284cf019d0c163138639154614943634167826e26b40fd81ff15421754597410186d204dc098812702661a5c0b380d9056e263c18285650ad6159c26584c5099e134453e8a7f14da2a14184837700d612f42a3810103f607fc51785d71505151e2c4813104e209b45178a4d0c7a1bf225ec589064604c442988470dbe193c34786270c721b721bbc57b062a197c35d4309826204cc16d82e114a6198403543058262059c06c8137131e0adc34b812702660c1451781fb04e20c24035866d15061bdc21b84bd05b6294c3308a850b8a177413881fb026204cc18e83270092013c51a80cf03a61d0c09e856906ed12f6138862886131a5c1388137026203644c782b7024e1bc41708628860b04c40b380d9026e263c34b8369024e04cc18e85830d8a0c24182826904ea09b45298a85149a175454184370cc201ac25e864f0cc629fc2a386df10a21fb434f85e58c761b0225ec13101b204dc4c782b70b120c8c38e869110921a7c54385c10c4e1b1c42185e5097919862bd83150cc21aea184c16701b204c444d813306120b7416d82e11482294c035871b0dc315ec18a86e08e3705942bd8323063a160c19383150c0e1b042ec81ab0d7619ac3b846e18d76213434e430982ce036409b8131131e1634193830903fe183c54146dd8d8e2a1a184c12702ce036436282b7022e0c2406786968baf163419385d71f951b1609886f70dea2a0c2ea8a848a3f04cc09a8b7882cf04cc18e8583026a) (ReplayFast.packedGroup 6 0xb6c1db8d451ae234a406e866b1a3e060400a813b044a0cc4381875d028e06e40dec2ab0369060600a846f08da04ec2cc846308be139c22e8499044a0cc436487031e2620742ca875d106e1c547a58147028a0dbc0dc817f03020e3c1b886c9036a06cc14581d51dca06f46ba428f8d721a920ddc1470c02062e38b876081bb1664231845d08be139c24c82250662140406e80150316351c6a581391a861b1435c87031e261d7441b814706ae1a920c5c59908c6117424c845f09ce140406e801502721664231845f0a0211742a88499044a0d0419885b1031634ac5f18d6d1af2179c381881d0b2a1d7438a8f4b028e0dc40dc83ff07a206cc35881d5094e1fdc6bb418b88c611b4237818b085a166422f85011ae9062e112859908ba117c27385510a0614042e0818b002a04e424c83310e063c4c40e85950eba20dc38a8f4b028e05141b8836f037207d40c0838d071e0ffc1e881b503660a2c0ea8ee5037606f635386a50d721bc42a582e70d7a2f5c18b41bb836a0b1c5f486b1046a135c3cb418b802a04e41988bc3178e349c67f8d2d0bce1ae43818f130eba1c1c41b8147028a18cc35281bd037609cc147818a81bb344c6908d171a4a347409d83310bce1ae47898595106e3d2c352836f05160d0c06e43b785b6032468f822509810b6e33280c907760b6c3bb86e1044a0f7c1db43bb8192347c1dd8d5e87bf00542f885ed0bdd0eee09c82250d2e1b0c6a38d43002a0f7c2f743b985ee008a1dbcd5107720eec1db42db9a360b6c68b47df81520192084c10900d11f5e3da836e8d630f9c35847cd8b32165c3e6458b8d52162a3e6c4a516c611722c5c2cd0b1503263d380c88f773ddc5c38ac88f4f166c3df4763803205e2260cd6b1ae218d42f884c11aa51d5617e81248e5304d409980b48d8314ac2c045d18ba219ca351c6d90d451a06571834e88a71a04229451f89da0f221efc3d707a6139c229881b0fa217e454b43bb893a350a113c25f043d033614386928193089c1ef8665077619ac694851f002a04e4231859908ba12bc39480bb019a1664231833102723c4c22e84990e6e032234fc3310272207400a87808193094c064451f8a3e19ae3d38d528a3f04e423183310b32354c6a2845d1522165422f84991a163d2c3e384e706de011c1a183c8877719941ef85991a26346409d83bb1a390f7e28f84631a3e19941ef859b0b32117405e800f09561294084837d0eaa163a1efc3df094219aa341c43f00c919ae198813908c6147c2cc8d4508ba165422f80bb09323d2c27984f909b20dc42c783ff0ea919966b8846b1abd089e1138d1f1aa618d46b542278cd6347c11384c19ad6179c6ba85010d81089e113859917ba1d8a113c22707be12866ba842d8bce35aa1efc5990d3e14047bb8b871f69089e00a813906622f7c5ed8d711a8a3c4c2ca86290e463d2c7f4866507ae0d3c2608367157e10b41c98d751ad609bc25085f107be1ae43f682270c6220ac34147638c520f5c1e983d109e613e4207858f094a1d8a335c66b1a3e1ddc6a983b90f4f17a46b547a389ee0f4a335cd1f0fce19aa360c6c10b320f4c3688ae88cd7351400a866b1abd1e6e293852f07a51e5e0d98abb03d6081c59a85e2878b0f641e2477583061dd23c5c7810fb61da2394c463066235dc6ab846b1ac6117405d80bd093203340828d0f008e1ca43e64781808e002a3bbcd4d0c6a35723bac25302c21dac304477189f212ea3b1c47d08b91d561f383d083bf10c40ef475386e21d461ff87ee8e8b0aac26243b7802a04e41988451076e1f4477e8a448e8706e4549471f82721a5a38ec3ff0a791c6e2808abf102e3dda332cf4b1fd2199237ec5270b1d0ee600a8139066218a41dc884082bf3ce40af46e59e721142370cd550c6a35b236fc01b074a0e2236ec4ed008e3c3a330c2a9044118d62f483d90c5117be1a887ab0f4e1d9c39185ef028d17c600a813906623c4c40e86290e461d9c31a85f9028d0eee1ec846308be02f427381051e22011c67e43b7876e0eec33045ed802a17c42f6814713061c8c3b142db9a26346409d8d1d066217a41ec85951fd20d441a5800105b60d9c3f946c98d9217ac2f38d508d9335642f48d6e8d8f13ac2f588408d8b352c2f38d428d87005433546c1839a2c42358c3ed0b1d1aae3908f768d3f140455f83ed10951a5e42086290d03139c1eb83d28cdb03dc0dc80688cd7127422887d30fa23bc477e866586a22adc1b846618fae114a32fc0450f0105a609b81688c830cdc3c5463f8662204231ec0470f4518e61778b728c6f01145b742db8bd21eea0c6c2db031900e60c980388c53005448345e587362c2a2efc0450fc5176630b88188baf0ccc5c545d583ca2bc22e9cb071f0115b62d38ac08ad70784577426f866609ba070c5b301c1159e00e87968acb16ac24a8fc08a9f18942304547808e2b1a07fc01b01fd049e17a81268a870be45e045418b7a24fa29ec5b516e10c061808aca8a4b0c045b545218b7a29520cacae70329146e1448ac28a270bd45a245118a6a2b12274c6250445132e2d7835e898b189411044bd8a721b921bbc4e7093211821b4c43f01550c36298860686130e4c54c4305852a2a92162c5130ae6144213ac4a306dd09c630c864884db14ac2c541d9825a09b47e2418d8566099437c41678876))) (q (q (ReplayFast.packedGroup 6 0x22d404e811d1131027653088cd11ca04e409d812905d207743be809d1f6e01240e081bd05860b044ac8189897a220a04ec9530dee233409c877d08623edc04e8883058204540e081c304d609cc02a85f511ea255c49189590c761b4204ec8cd0272042c29b853912b2234416181c281371d34472831b03da04ec04d88b5041208444668a6112a6103444c807105d2076c3c1840b0496012402780531106248c29b810a81371d34189809d023a04942928a6112ba071c04d409d864205f43a688e503da04e409d889900e20ba40ed87830efe102c19482b51a2602740c48185139e10d42e082730b7624543738956856b1d34472813b03da226403882e903b610c409781c5119a15ac5e382b5120202fc1338879109e045215ac8cd0e9a239409d81ed113201c417481db086205f40978097178e0ad410a88f5057609ac08a42b5919a1d34472889905d22a3c48582b510d622d409781390276299447a823f0a750cae09c813b065529960f6813904d63e82427c2bb058223d405688828e9b2994101820103c2103444c842b027204ec29dc9f5021e344a215c23f02a11036189811c81370c6c09d85730a7615842ae89370a9e252c532810b1106026c47281e1040223340278cca813710ac0f68139027601d417581dd0f061cc4205874d109e026c2068f71009e126c46681c51a3529960018af502d6298e09c813b03c237e2530c2a9035d297e10980aa94bb185c22e85ab1495296e30b845e8d170bdc103832c89c313843454a5985061a4252ac3d308be11842978a5389a61eea528c52709a615442c74a4b94963f023e0c7c10c91293e02083db07911f5627585eb0d41147e3b487d50a3d293639083e90cce3dda525c3630e42117a4b1cfc106be134c4b14a4587d60d7a520c4ef120d28fe0ea816a88a706e456c417188d6114a0b4c17102d1175600c85d4946b0ccc3884781866a1e02518c33d1e5126d600c89b480730c8401c46458b4a1912343c5a50d0d28be19f8a509457187411346df8b6a1b7a01bc0a1002e00da4d2c5e91349289646f8ce681eb139c07a4a2386763c02510c59b1de91af62dd86bc8f2f00743cb4a1d956e0d324c1c02113051d8e2db819f0ec50fd600e85b707e91f4e7d487d308a9114e3ed87ab08a5286e11280bc94330cf43df4891803e2242322c6130c89285e24d894e87eb0fd40f384750ace06cc153819d15ed0c261c987651e963fa4184494f802a2d822eac94f15ce064c51f81c50ba9284e2df85a2909b0e4c518884c941713ac5054a1187c23332506c443141917562ea832c939b1cec38a89cc941f1784506c2110c1d282e57188629413126c22843479e961f642f8834716ad2066198801310311a1e30986870c850a3e2f3828e940b187c2d98162869313b4023833110820d2451e4a0189de13b474647438e2a1d0a4ffc4ef1d1927f628683d293f73ba43ae874281bf037c38849f78bd6379a4fac13b027235f24f9c4ed1535037e24f87350fb2037a4f8c3db19910d261a4870e93db011c0218d4c93d3043c07449e79d7a17ac76d49e59b8a011468649dd88d621022ffc4ef0bfd062e2768e448287062c0a1474383061d0a402c55b0d39037e06f880493a3010c08789c90e19241e021810f120e1c32372c7f7093e1b924e6c8050fee01dc00549c98e6e032a4dacae71369271e30986870c911aae5cb84170d5625324e1c5e71d85206e009881a93831a1c33849b5929e27740c98a3f02f2055c10082f7135b2ddc196498f96ee008a4c5c2f50d75261e43681cb1709260e1fa81e70ba525f63258643050626a23f9c13b0fe525ee198813b1e65206e198881a927f004c6604939802a24e23c8c3d90bd21e42366c6cd0d591e467f487c70f222a62300c60106a124e609c893386621c3a486c3311e65130e27684c2920f1c6407443439eee0d0c1e9445388a60d42448c417172e2cda442cf7710fe0f4206fc0df08a921fe1e689710e4215023bdc5e90ef5147e023851e8ef70f643bd487b808e10143f18b0e90af09f4349485385e604821dfc49d06661c3c2ca8f4b0fb21a9c1df84548fc312743b4443388661f823d0c4050f4121462358640909b0e4c2f8477b808e13b43bd884788d62a72408c3331021211600a8013197d205608788149087010c65b482d8ac20482414c46b16ad206e1f08f34903300fc005420d841a3f2a40bc5011eed205625180ca8edb1db477245078a0e3dda408cfe516991d7e3af81448fe7010c38747ef87261ed43d5830986da2adc18447e58bce39fa3b2c1830eca1db43a1c1430e86290a3f1c33309211f3e0508060848b068c12240cf844a0512063c0c7019609a406747a58f6a1f6c3a9479787ea165c0f3815d0ace2c2423a46819c46179c71445ff88d61a020c5c18b0bfd1e2e24683ad875a0d723bbc49d06661e2a370c4ed1e851b162f38eca8d87179c74d46bd84be0572353c49d06e11a5e24e87ce8cd70bf409046659eee0f4427383d710ad180649c87a48be312741b745ef853e0cb22f6c1cd17c113062b9857d096911be0e381b488db0cb47e68589096903263f380c887bf041405b43bb8d62163c20783d0876f166414f822305ee06da1abcf7707a21544294850c8687105435840c98f4e032218bc2c709d10b6e12f8174830313ac4c540dd859e0b1c0da40c98192) (ReplayFast.packedGroup 6 0xaac09788e5022a0bac174809c822b026c13c88b5025e23940f7827b10f204b413e89570dea098c10a88f505560264036813b03b605942188959022a12f415e8882825f026c13c82150222030e0d2809903ce06dc04c81e7003a026c12b825b0d7a000c09c82a9052a0cb471380c30a86023410781690acd030e09c854f1296127c70d409b8132000c480812f031a070404d86bd1f0202ac0db81b3053e2bdc25c82851296030c43c409b813606920e0c625043d069609d81391bf1063604d8099030f04e409d81e71bf104be11a812f0132000c06e8aa482e70a7c0db412f81360264097827f000606dc14f8afa825f240447282e300da04e409d88b503de099c0ed877f06521cbc0c38255015608d4121864f0b8204e409d868d1bf619fc4ab40ab803a05ca04dc23f013502760e088988137240404c806d000604bc10d829f013a026c43c818d0efe02ac4728aa5035a0a140c240ab800604ec0ed80ab03da0cb20c6c09b10f2240410d809d055623d4132813b0e5e095432781a5051206344ab88990ca60706180895c834b240410d88f504ca3e3c14f812f000604e419681c50349026e480821b013a0a7c47a8265025e02640368003027604b404d8aa5065a23940f681c503b623340c284310576084408a86f712a5026e480821b013a23d4132809900da04e404d878d0f121cc47d280ab11ca06b40d2c1dd119902ae190813b03b607bc0f981f1116a254c43581a508963f2a04ec2ab053e0b9c172895d1132158c34e409b853e0aa40c68899018604842ae894a813302ac04c809b047204ba04dc0ab047e026410d809b00060a7c19680ab013202740d68233022e05620c2c153022f166410f40998156027404d800305ee0524196823304f202644858111835a054204cc09b013a0bdc00180ab02920cb413e89570dea044444c823304f621e447a809905660b7c0ec81170e4e0a420a4c295127504be14a821a822f2264094809d05ee02ac04c809b00060cb4131823304fa09e447a895702ca256408b82ab035a054c2d68586822f2264547890b0892036444185390215044617b800315ea0472055c139027602ac689811103822c0c12f854f1296348c24f8d1a822302ac09c8a8f19fa22645df813b1a262eec0978099013a026c001811102920cb41318257120202fc43c828905020a144ab88f5116a045c15982bb121606b44664117827204ec37c8fc5022e15a47d2872f030e08ac33f825482cb04e415f862b045d05260558139151e33f444c82951216036444182d517c102ae097809b000602ac0c28257065a037404d812f000602ac0c28257065a0a5404e8165116a097c04c88f504d6052414a890b056204e4547889902520b7c0e68fc50e4e092c14988830d2a0b6432a8b4912b907360878bec830b04bc04c809d0136000c09c89010382226417281cd052a06b419688cd04c606343c687890ad23e940c288f503bb0aec114418584c604e409d827f030907360e08899151e04bc04d890b000604e4111821b0c3e188c32a895d046a0cb416882d311062d2406c8d8e838304bc04d800303ba086c11a823b065902ae097809b000602ac44c81c1039a0cb40fb82a9056907de48081390276088c10d861f0c460a0c6fe830112ae194c4ae41cd852a07040da829512160c64480813902763054608812f0132027400180231f4e23d20e0c12f0136000c09c813b1606153c4a58df503820cb414a81499f6205220e0c1390276096424f8dfc829303cc08e40ab821a2a3c055412f813a04e409d82fd03ca2a3c29d88988157043c4fa4099813a026c09c813b015621ac0ff8953025e026417e81e51132344c039880b126d0266055886b03f622d404e81f7119a06b409781490136000c09c813b0e9e0cb40e6821b02ca344c04c8cba829309fc0e0412f813a02ac43581fb116a026c09783111fa104be055886b03ee23340fd88b50292072404e81ad121607fc4a9809b000604ec196868b16a60bf417f821d113226c4405895d0c4615fc49b860700e62d2469640ab8156254c0fe812f1169070613c821a825f216c012800e813b239404e81f303e2254c055886a813b23940e0809b000604e409d809d10d60b0444c807103b61dfc194872f025e0a5414f832d04c606344808279030b061445a418d84c604ec12a80c5017e193c4a588790512255c329895d0313156c4c5412f91ca04ec0e0809d10d60b0444c807103b61df43938431025e026c7b980031216092c441818d097a256437982b9022a098c0c4832c831b0b540d7418991ca0704160889902760274435807103b61df4393890b0496220c3988431025e3dcc0c48901121612f44ac86f30572063408a88f504d202b443c4189921623940e0809d10d60b0444c8071151e3dcc09d82fb04b6257467f8d2d01b206245a442c183ba06da15ac311023907761548f7a83830bac16e82e912ba242c44c82a911150276472813b013a0772055c09b0896183a04ecf730862202404d81b3013a02ac02e8059039a248c4418b1512a60704139c2a901e5070621888090efa1c9c00186f7085e18142f989590b0e181c2b9811f113207042f7890b0497036415b8290838304ac1318237022a0af447a409d8afe108c222844b1246254c30285f3158a256204dc31303da0c6c3a6809b10d6084c105820f14c2)) (q (ReplayFast.packedGroup 6 0xa7c14a800301d20cb40e282ab013209b4075cb3502a503a606c82ab052a026443381750466000c04c80d905520aac02d811102ca026c0038295004a2f2c0ce813b01d203ac0e081ad04f2054c0f68e4e82cb06744ed89b30f2503ae1198263027603a431281c30382144c13c827d01d605943c78e4f142238da0b2c92b110223c446e892f116224a444986f302560bb40f7816481d3143429380bc813705d40c680d8800f036415582950132189c13682a9004a2f2c02d8111033a001c0e8809b11a210f407486b903b621640e68ef514bd076e04c80d905520aac02d8111033a05d4001813b07ba0f847228b3b1c7103a6443892b00aa235a04dc00703a205d404c80d905520aac02d8111033a0a54313826d004a2f2c14f8003038a0cb411980e913660b143c981c1013609f447c89450c5a25b2074c17501b20a7c14a8003038a0cb400381d101320aa4155805b02220674313826d004a2f2c19e8b3b013603a477a8368813708cc09d809b07c223c43158929051202d2074c88712560144438400782ea026406c82a90556044414a862704da00945e5829f0516000c003813b0b262e645ce8cb3199e332414786b9107220bc4438739100603a40f681b9035a07142fe88eb065a0ba40f98263046623e415e86f90e62076c036807106d221c20f6c09901b20aa4155805b0222067446881b300d310f44d840258132036415482ab00b604440ce8175039601a4032852d0a1e2ac411f802502a1074609d8e4c839b230c4328880833b14a41e6850e822305d402d80d905560a7c14a82a90132000c0c2819d065a08cc0e082790222036414f829500060674196809905520aac02d818502ea08cc0e0827b0366072c5e580b4833b074406c829f0552016c0e6812302ea15ac0e281ed01320aac14a828b027606720e8caef02e907360ba81c503c606ca0e1c23304b207020cec203040e08140ce815304da070c0e683fb10be01cc69441cd821e349a0e1c13b1b39054e12085ad02a5067609c80070276164c44a8889113a395c6ce842901d21ce441c86a50bea0b0c0fc873f038506160e682c482eb04ec09c8df901b20264075818501b20a7c14a800302ea079c572819d04ae05a4196820f0acd06760c2817515ca079c06c829f052a000c055820f16420cb20c2c0d9024e02620bac05b01b20aac14f829505520a2c04c8003027205d40ea81ad03c20cb412b81850c9a00840bc8b77033a070430882c50a1a221443f852b07fe23446c38a8b1a39061606c829f052a000c0ba81e1065a095c02d82ab055202640c2850d046a07020c2c2570afa15fc293852908420f44162862508ba070425d82831dc505d600185d303a2061402d80d9053e0a5400184b50976189412f8a2b0b7619cc0ba82830e9e2cd20e8c05b01b20aac1548099027215f42c2850f08420f440d98d1f03ee21720c2c05b000604e40fe8185031e10fc21d852103ea069609c889711c221a40388d1e834704e40fa418f8ba610820c2c1fd027215040fd405b81b20aac14f82950552026400181390ae6154c2aa85570aa2061427c818f034607040d2805b03a207f412b832d03c207ee0fd81f59c4e128c70641a581b202642a985550aae15440c284f9031e06920d1c0d90132154c2aa85570aa2061427c818f053e000c10a81a3035a1d3c43081a4834708d406c80990aa615542ab8551030a13e40c7829f052a000c1968a630365063e11f829f052a000c09d81c10346054413c832d0406083c049885d031e34a20d1c29f052a000c09d81c503960cb40c686cb04b209f472a8ccb1c9a390c1ee892f1252194449041858132154c06c82ab05520b141e881f5030a08cc0d18210830b036415582a901320b142a983d103ea08a414f829500060cb40e28b35047e0612114c29f052a000c10a821104f22bdc59a42118aee15cc0ab85af06fe05420c6c29f052a000c2b5832d04ae0a7c001818d0b32085c5968157035a064457d418d80060a5414f821f046606320fac0990aa215540d281f503fb187c12f85bb0cf507d60d281391c3604e471380990aae15442a9805b03ea127c0fdc139112e24d4470807d1a3d07d604c85510aae155406c829f052a000c0d681e1065a098c12b849f112e254446588ff02521bc417686530cae0a0c14388f311660aec0fa832a83ef017437141dd81ba13120c3c4e917f6131206cc0d9036e07740d24115804606f206cc1b703ca078400180d9065a095c08a40d983b2037406c412f8272362206cc1b703ca026412f86e901b20a64083c2d717c1036626281b704be0934097818703ba04e41108619020e03646928d8f1c3e38ac087849f0fa6032a06cc13901b2389435c8e2281b304e40da82d505ae221c452891101b236220f8c23304ae086a0eec23f043608842cc875702ad061e0db81e7030e0694001893b04662a920c3c21b03ce1d5c110859902ae0692097c1b70132000c2ab82fd025e061c57a812083b3037410d41cd8a1a14a41e8412f836e0bf457f8098822b08d410d4059841601640e940c381da027617c8222813738e435c8e32813302740db80990186027449d809b00062a94119827902ae1664110409d8186026c04c8003052a0a7c097809d022a06362b5832c825f0a7c14a800304b22a94577832c825b02344168090822b026c14f8261013b) (ReplayFast.packedGroup 6 0x6e41eb800903fa00541988137026a07cc125838d0eba278c01d400380062aaa0a5c00302950c960018324862f000c428430380062732180c0031031037e00180de85db000c49942eb80061b1a174c00306910b9e00184c285cb000c40d42e38006277216fc0030ff10b7600189d085b7000c43d42d980060efa16bc00309210b0e00188108583000c77b42bf80061f8a15ec0031e650aee0018a348573000c36e42b580061e02159c0030eed0ac60018778813f000c04f42998006207a148c0030e1d0a16001863684e3000c420426d80061c2a135c00314ad099e001864084cb000c51e426380060f1a12ac0030ddd092e00187008483000c384423380061c32117c003103908ae0018f128453000c381422780062b8210ec0030b2908660018f528427000c388400b8006002a108c0030a99083e0018930840f000c2a4420380060c0a100c0031e4107f61a0858d0b060dfc61041fb8006241a0fcc34103ef16342c183f283eb000c52041f3800618fa0f8c003121907be273828b00d507b60468093003e106a0edc48d0926163a0c8c61f043d045e0c88233022e055a0ecc559096d074624a85ab04e1027631282f30139073611f81c08387097c18b8a2a837b16ec16d41a58b76097c0bc41a38d2226a426e845c833b1c8c400417982f2080c0bd418f8b0e219c0b28606831b136426f845c8317187c11341758876199c1b983b10b561b52078c5a901e105ce0b98db113fe3a020b9c1731d2e13c46d9417389da13ac6df416f840600ca0b6c2ef04c105a627680e482ab07140d0815481670854059809882cb120452d4109970a163c358810882970cdc388413b8c32167c0068b64827309dc0de83b91ee504be12c8235043d048e2d0821f044209e416541158b4a122452d861708ba271c2a887c10975044605a80bb0a66042a05ec619044100be02189e8800f001c01784ed09de39c2017ce7709e2399a003cdaf1b4a13ac6d14003800600bc31182ab0222001c7b98a811549001e088802f000e139c15586230d6a000c05e8115043a0bec0da8b5d036d04560178f73017a00bc00384e70556188c35a800305fe045205ec0bd005e0c441908bc4817b044401786230556000c05e81e503c20cb412b8222822300bc311800709ce0aac08386b2817b3dcc017409b8136363c6c284eb1b05026e70b84f109de384a017c02f017a026c003813900b738a46c484f11c2900be02d80bd000e139c7bb8149005e079c20c8b1d036604440908ae48223000c105832d0173095c590402f800e139c7bb805b029200bc58c85bd0b7616dc2ce80b9170e02f404d84210aea158408880b900b6001c2738f77005e16f45c384210ac216ec04d825702de05a40d181a48223087c52c812e805f016c0918111005d048e19e84750f2e052a088c05b0292001c2738b191eed00be02d81490006001c2738f77170e048c09d802f065a095c05c81fd017a04842a7809b084200840bc8287022100be02d833d052a07640178b1c827707840c74123800e139c05c805b02920f4c7bb80bd0136000c2b985750ac2157c20c8123052a04ec19681e115f6273a09dc1fd09ce153c12b812f05060a2410f86190176125c05a83eb021504be273854f022304e4088412380b6052400181b7036a2ac40b6821b046a008a074cbf7084102e600384e71eee156405e805b029204ec2ce80b904320574091861f0cde000c1e980e9013604e425b84d70223059409784ef1c3a044468d4165827238ac6c78d250223043c08840b980b6052400384e71eee156409d861f0b3a000c1e980e9004a2e1c05e81b7036a11d41ea8421096e008426c898f0171052614f8f988277000c00384e707a603a47bb855900b605940a4828304ee04ec58c8ee3096d052602d81650292000c00384e707a603a47bb8559065a07842e981b7042a04ec25a41658292000c00384e707a603a410f825704be12e419681e10ba5052614a80dd044104ee26b8003000e139c1e980e91eee016c10f822301ba0a7c58c8ee30972174c2de802103c226b2088c88f1142194c45440e98c4a03a202dc0bd0136001c2738003027204ec4fa8dff09e213bc6f9805b1be903a604c899314a502f600384e700062a3c05e80e902220be40b5802315b103a611a80bd8552001c27380f3151e026c00181390276131410d82f902d606d410082d5065a095c6ff8df509d637cc7bb85611371026e0018af5013608cc0a480bd04f2054205ec149013603a405e8233000e139c001813b038203641e98b3d170e0ff408b886c8293026c074823302923f4c05e82850632072c503414981360c6407480bd0396042c119800709ce04ec0a483d301b2070413d80b48293072c1bf8b5f07ed03a60c681f0817b026c119800709ce03a41e9879b0a6e02f2088c00709ce2a3c1548003043605ac0da82fd0045026e001809b038a072419680eb853e05cc17b823f0435026e0a4809a81d3001c273813b01b2189424140d981b239246cb84f11c81036606c84ef09d6365206cc18b1b3d026e0018b3508550266312845e80b7189452a40258f36294a003c0030276026406c82a9052a0a7c155805b02ea04440ce80251796026c003816501d20cb40e281c301d633347278e3707c2234410981cc81d705d406c829f052a000c074832d038a03aa0e1c17501b2))))) (q (q (q (ReplayFast.packedGroup 6 0x160c287806b051600b40628213001620e43e4810117ea30345fc8bff010a17a427583c88203014c2d5802d0c822fa45ec8be30c0e0a3a062c1fd005a03143208047179d03165fa8045177101b62158052809b0ce43df40358af6160c215850a805b00b45c280c500da01340298133026e009c56e85890af616342c1813508560424285806b035a07b43b7841d096a040439480b7092a0f5401a82ab042e1fac0b983bf06d107b610a872882bf16e425b410980a610ac15740c5805a014c0998137004e15ec2c18bdd170a0dd405781ad0abd02be2bd8137026216340f6404d826604dc7b0802d805a014c2c4857b026e04c409981350212057c008842b0ede153460e844b096a005c057849d0e522ef4062810f009a2b5c5f5415f8212014c2c4857b064604dc098831d064e0c5409a842b0ede15344848019075e264422584b5002e118c5cd803b093a2e3c0be869716ae20ec0af410980a604dc09a83af034e00ea026c1370266280c02689a6818b04dc0988133026a03144e2804d12ed00b642a802c815f16242bd8365093a12d4057402d80a616242bd8323026e04c418e8327062a04d40848011175210ac3b78035132212d4225838d093a17c43d687b10e0a1cdc016898d0196272c13481f302fa060c0198019173507ce2e585cd086e07fc26885dc805b04d40298137021200443b7844b062a0c8c18e8327085626445d48035071a17c43da8715093a16242bd84b5005a01c63768052805b04dc0168019002e2e6c5c78183148601c44cc410980a604dc099813508561dbc60e844b006a0e342f887b11e3a02dc2318b56815f04dc0988133131a01344f74035826e04d401d8b7f0069014e0578053188207cc2c4857b0b1a160c08483fc83df189424482430c95012e24e813702660f342178a1f009626ea057c1f700a5019e2f3821c80a702bc0298add173d014e31b80af05ca014c1ba8bc880a70b94155806b015e0af45f8810f00a606e461c8047078e0b942bd85830a161d141128add173e1824125875d10aa051c60b4053815e04dc099806700a62e7a071c2330e32038a057c0af00262b742b440af85ca07bc2bd858d07a20dd405784208693127410741ef8ac607bc1dc82bd85ca04c409982bc83df0b94098813303de0af651d82ae83df158c5fa83db057a0024020834917e9014e029861081c7043c07181ef0481158e2b1803f0c1e0f6c15e460f8ac600fc32882bd866201bc15e4053826e04c4099805313d6013c4c44053826e04c4099805500a625e2172cc4105ca158e2b18bae8c0f2f3c2788be88ad3005430743b98ac62e4a172c63715d60b94020803f17e90b962bd85830c6e2bac2878c4100260cc43038137026215a457282e517ea30345f783db0bd60ee42758bf90132118c4bd42e58c6e2bac62081310af6160c2878013066204d432982e50c7e193464084ed0ca919362f5864c85cb310431b8aeb0af6160c2878653002631cc32b8c630132118c1728c688caf04c409a84ef0cab10bc53880c113a5194e1ed865187c231a22b4c57b0b06143c00983310ca20f6c5fa8bcf021e1904103862508c2015424c82dd10aa093460d821f044a15a2328c01306620c8c18e8327062a19443298bf5181a26142f584eb0771194e32986418caa318c3208c808cab07ec0fa84ed18e5194e5e78be917a617ac15c46518af6160c287863f8132118c31f464d89e20ee2320c4f103f518fe00981f08c6f2bac31b463b8af6160c4fe46378b9e3004620860707a6139c198801303f62f72315c49f085d184609b8131026628dc4f0805112fd182600886088c1f21545ca460990aa305a303c28b10aa2b7418e832714e509060878bd5048118161ff820e81cb043c07245fd80d615ec09881330b0603b428645ef8bd62c4a1dcc3b90791158e2b18adc8b2b090c3a2455f80d6157c287459387ae1e4a2b4c0110581158e0f98b848abf04c409980ec8a9304dc099831d064e009c0e943d58b12160c7c940af86ea0c9c18a8f73015e0cec3f38f28874b0dd4193831517890dd609b8135002e2eac1d2854906ea00d21d2c3a5002e04dc0988ae5064604cc2c68583064e0f545178a29174e13740d58abf1ec216bc1fe43d5874a005c09b813115ca1624191858d064e04d41ea8ba709ba06ac01a83b10b5e28c21eacb9705560f522a6c137026a0ebc01a43a5874a15262a48ef4874b04dc00b8135074a00d22a4c33d001a13722a1c6230a770aac1114539855613a2292c4a31811037e19b80de8a27084c3b644dd8af604dc098858d0836023a261c49d0f49125e2f489e68927060c0a04491855601aa246c0430295120602184ef085d112e5d08011183111262318ad4885f0cdc217443f9e3a08aa21acef1043110c600a8144885f0fec22a43f386660fca215c133026a121c05b440d85160a3a205c39f0da50fee00587da87e7002c3eb43d58af604c4099858300d603b428543c786620cd461c43bf893a128c63e43b98f8609021b4c57b0b1a1074098836913ae2c1405f8a7486ff1824410822a86d331542028c6c869304c409980ee86570db400587b4820304dc098875b02010ca6202836c855f15ec09881330b0603bc07682af0a1107f619b833518c507e61998335188d075e18e832703ad07ce0fc833d03e63ddc2bd858d001e3bd400d842083e7) (q (ReplayFast.packedGroup 6 0x103c042406f8b3201ba0bdc6770ce60bd4402417982f205ec5bb82f08c03169c09d45fd895611fc07145e58a0208b22efc5ab027517762cb859d0c9115061c985410cb5174e20883d08ac3169c14941d9871207641c3408b8ac2022c3aa45cd8c4a04ea2e5c5ab107916e60c681fc82d33f04095c59908b904a6095812902d10af62f582bc8b07006c59c8583070d163e1218b7a85fb11ac17540ed85e20bf4076434387260d0a135c3d904d5045e12b8116865b1014022832d06c516367a587c70cbd0c1631182aa834b08d4182418b8c3e04bc00c818b0b76097c0d2822305e205ea2c4c38b1712154c2938b6301c514f62a9843901c50a4e2ac829289fb169c36f8909029e14f4269852f0ab20b9407144518b6627021fdc3fb08a107de0fb835309fa0f4a2c3c5e7045620dc14742ab85560c76110831d0445160e2ac85488af7187422f845d09e6129c0714563890e3d9c2cc83d30ac63f022b4c5611339158e1a9821508b5157e19c8565017600ac007431d84ee0c740db454d8bd613c4132419d8cfe26040ce85cc8a930d7c7e0843903b503ce0df81ba81df03bc57e80f28a8312644cb834e8a4b17a41ec82c28a171b147694431830610c21b6cf4b1fd228741b6426b880a09aa037c06f08c113964db80b689c7136405b44dd9efa34ca20ec5530dd60d741b1843b0b321074268c45d09e60402267c54f004a026225bc2211502008a156c623055a04e4330449184f20312151c2a30d6a0bec111441f8aa6107a083c1070b0d122e23f83630b32120a236c35b0b32117a225c2ef026510d616482a7018910ae30b8a6887ab0eac36943c9808a09b21e3c44101c50a2627282890d1d0efe30e84ad08c10eee6f282531b390bc616382f101890ee631786a4874f11e407143a587a203f41e94375866610d44b3436988f2138c0c685991f8109462428250869728b41154343886a0db2196c3d704c50c9e19a82908277121c09d432393f21984154816b046a0c760da82f700450c562de85411712154c0714305855206dc0118ad8835f3b947a880ca8337071c0f081ae832f065c0cd80c485cb10e41d3835e857b13ac13642b787260d2a09dc2b708b90026004813a856f002452542af8012263a149c00912c5076e00481da804b0024012426980121eea128c00914b905d600481748273002409c42178012294210ac009149903a600480e8841f00241a141ff80121c6a0fec0090d6107e600483ba83ef002424541f380120c120f6c00915e9073e00481ce83af002431c418580122a920afc0090e4104de0048afa826b002459a413380122bda098c0090bc9049e0048b36821300242e940238012008a080c0090ccd03f6004867881c700242c740c580120cb205fcbb308d61802037c0090b2e0e2c2a98b8908ba1f3437e402d80120214037802c810b0f941e840718012007c1c2806f94a23dda036c49b0bbd01ae198805386a2014677e8228809f057c1c3404b8666014201ac4051fc100265758008805b16d47b14009805a16242bd858300da021425d80350012143c2a7804b18b62fcc62381731896011c315404b980215ec2c180350012143c0368589010a12ec035854f077e04c409a804b13b229fc05f81ed1619012e004808503f215ec2c180350a1e01b42c484bb00d6153c145802d0c82181c00b84dc8013014c215806d00a604cc09b802700122ed40428c5b181200d465185890af612ec01685830a1a31f431d8f7709de012a004c009009e02140718052809f30040428053026604dc0138009174200fc0168213010a00d40048c5f00ce3142004cc01005a128c004820f07fe014c01a857b1eee10ac0c2400980a604cc09b8027006a01b42c4857b010a12ec004803f0212153c5d2403580da02140168053026e04cc01a802700e2013c5f9852500de181440b406f806a01b4027808517e614941998053026604dc0138071005a2fe4028c00b0f49013e1ba8053026604dc01a802700e201b42c4857b010a12ec062804f00a201bc071c3370856312a037c06d0b1215ec04284bb006a014c0998137004e01c4062804f00a200b416b87db0856312c24f806f08a101460878695005a0ccc25180e304aa083c1f982dd1f520ffc1288f7709ce07ec15b8131026a272c26780c70e7a3dd4149404f818a043c0298133026e00d4013807100da16242bd8085097600b40988c5b176a0ccc071842b077e2634028804f14de28e442a81d6818b014c0998137006a009c038806d010a00b45e68be70666128c005820f07fe205c3d28bd2806b124401a8052810b04d402981370edd01b6029842b00d901c61ba80fc80db01b40388085074a014c30f87eb0672162419185bb04be2d6c05885af0a921a4c339812703690216248806c80e301b42bd85830a161242036c053067201c47ad806d0bfa16e40428c00815f10d435340858af6160c2868053026e04cc0428047007e0404057802702122e82057c28b018a02bc5d181ad1709042624e8053026e04cc0138f77176e0ffc2778f428203014c191813702660c74193831518c6009c4c84085805a315419982331e3a31dc24e8b75193d01c6029842b00a601c409981350c760d6405b407180da07f42bd85830a1e01ac02985a700e2162419185ab0d26165c30f831d064e0c54042801f08da07b433b40858af6) (ReplayFast.packedGroup 6 0x11fe23f868c87373a242c0839a88db0ccc19a8e831d163a141988e5900e23a345ac8e890d7219fc4b786c10b0214c429a846c87371ae41bcc67f12dd02c623f87b280e302c419b833500e23ab20c4c18912c2246c2e388ba8313062445785c3117106262e485c5123102c63108483016105d61cd8fc0816305d425584af016218840c48457094a038c03881f705ff0e6c00d87ff06ba165c21c87fc80e305d405882ff00e2188425584af0a0206264258189104901c60ba82ff0e1201c42588085095202c41bc84b3066e3b44767867f1d8d01c604288910d5601c42cb87fe896305d417f870906f20cdc04284b101c615642ae85071146357c0878dca89630cdc0ba8709010a02c417f8379096612a4768849909aa134c1b083371d9e3b1c70d87751c8e008437644a9896212a2259c5b5073e169c3374379810a135c071855104d10bfe2b9857d05fe188452442ff82ea13dc17f86ad066e1acc38183310f460fa473a42ff89ee14d41e942fb86660cdc74942158752038a0bac0f3066e0ccc0ff8e9281e70ccc19a8e86816312cc10a8333066a0cc472c80f3016219a40ba80f2842b12cc1978379100e12cc1bc8335066208540588e68842b03cc10a84af0ab61aec07984b3042a0de425786d9065e126417d82ff1f023e2c3138335066216ac2d68e6f1c5e060c3724379866a0cc41bc85651cd5177619a83371d5912ce2f28215842a16ac384421581e60cbc30a85a30cd205d62ad865e81e703cc30a85df02ea07de19a83311cd505d62f280f3866a0cc419b83330cae396c74085ab03ee0cd419983370cae3a041988e5b0bba08542ee86150cae0cd419983371d020cc472d80b119ba03cc19787010966046c1e88615020205d436645dd8cae0ccc19b83310aca396a079c33106660cdc72d85ab1d2200142c884d509ae134c1ad86430bba0d841eb86b7044a03cc70546578cae0cc419b89af1ce9195e32b85590aa20cd419b8f771d591c2619883371ce9195e19883370cae1c2473a860f87d2183a32bc6570e130cc436880b106f2159232bc3d10cae0f4a382c3d107a6103c1a644f5866239ea241c4f509051c0e25781888e0315442ac83ce8dfb122c07146f986660cd419884871cb11bde13387e906e90c9e2f483268a271f2428946f58c3a04ea150c5bb01f612bc150845c8de3088c163821e8ddf005449f46e99eee0d3627c834c8dcf196c7bb46e584a626843b5865c87fb038c1fe8551079d1b8e23586e48be317c43f48b568dbb126c3ac46d59cf2335c0df8e04892f125c4e189e68da30cdc19a8e6689a3068c182850c83d31664368841b03d2134422f46d18b322c7a0f4c79b09b6038a011c1e303d2008c17881b48913011c0228ca6814703140c280a2834307140d040a3802e028c096411989120462363c1e1052a0312150c02105411ad60b08225049a0702358c5eb045d1aa623e8ad487f711ac24f83fa8d4f11ac50b469d8bd624e2331c335008a084a195c045080a0caa31bc27504a62b3440a458b821e2b3a08cc59908be1694110858b02310f1612183c48baf126c1dbc2f50fb22dd214bc23b052d09f600f899480bf101402f406f895e01ba11ec28b0639068e2cc83b704790466312845d0382046413e86630345144e3d589a487df0fbc1ae44d9893e1dca0bcc179043d06be26c865a832f111432d404f8b0a15dc0278636819709fc178405d80ba245a03ec27904fe070203dc197139d01e614f812f018901de1998077035e032c567873700f608ca03bc33300ee1ed41b8807d00f2144a03bc7150bae01dc772462384ae0312169c62304461acc11082d304ee031220cc41901c51a5e1ce84a507111a562f38ed68c7b0e8431e468d87e20d721c3c44716a20e1a2d6ce030b5a39b2345c011195519e63b3874285e70bcc046443f89d610fa2f0c5e1141a176a337ca0f0bb50d3627980e281c30f64431834d08c60e34070456f849a06420bcc17904450c2e2ac8aec860f15bc185830713bd0a862938b630541091e12387328b070e4c15b899f06dd03b618980ec86570ccc195424180860902247c48f0f811536023854c84d701141354071882e01c20fac33703e915861048fe685cb0b942b0455f8742160a094c04702510a8e31182a2878b12542af43158bd20f12150c0210629030e15080c28c27140c2b144518c261142172c5a705c9125e1d9849683a3090c0e846398b4a271a225c2790895162e16686388a7b14a429e452b8a56162a335c5b7162d0ae619a82b887f70cdc1fd4667808e3672102c205165510fe21f845489c7134c27144a98952038a32fcb430d75196e294855101c50b7e19b82de8caf154c27b840f01c50386343879901c1181e27d80e28a7328ac12f85bb0c0d12de2a884bb0afa143a09cc53902721d1211ec2a902d612dc0da4237846e08f406246558486122405d4653888625aa0e7c0c5039e06860d081508ca3187c191464d8552086a325c017014204b2324c04107b6098a0bbc0210b7a05da320c10500c104c620a840f03b6152409883628c7f13ac101409186660a42047c08f0cd6024231dc6f11f5d18e635488668c6f15dc2c284b48c23010413244138826007c1cd83848c1f0f9407141f794d62914792843b03ed182619b8228815f0cdc057460782f213a2302c48514b50bd6199821c810b))) (q (q (ReplayFast.packedGroup 6 0x3bc0448441042e0cc419981351cbd02261988333026a022407782151cbd085e1d186e883f31c2409ac0ef011204d40fc8353042b006c1c2420988f20d320fcc135011203bc1d081d38706165c7e04135811203bc17d899d07d20f941f58165090e0d341b484e481df022419b8333079a03bc09a8e9302cb121c22d413586f203be0778415079a10e40448135079a03bc044847d08b504d6071811f8a5e116a077c337066239d4047c01b0dd902261048135042a02240478415079a105c0388331066e39fc73a8d39094a038c29a853702ca03bc73d8dab023e1ae4099c10f114d023e0448337066208541048e75094a1b9a044c331011204cc1048071084610e4220844303a614440478e7e83a700c419a83331156234c46488c10a9607e2047c1d3042a10e42208423066e0cc40448209006239d42578e7d0db6023c107c335066622f44a0891d03f310247ac86ce811f082419b8331042a10e422089711c6a39d42578e7d04a6022424c869b0d323ddc22284390aee140c6d58749011e34e20e9c445088610e42bb833706620854044813304122594469893d10de1a6c34c890f12aa06b447480751cea34e4281808e82a711041d84089811201c42ad8b4e811304cc46d80890ca625a2044c0710266236c2888973026a08241988337066602247328e5b0d72398411680710266236c2888973026a082419883330112399435f86b9066e396c01888bf079a057c22b8943123e252421485c7098e0e542198470811300c445f8089079a057c4a1891f0b8e10a41988333072e1d2c40986ce811301c409988db0a2225cc01888bf06620cdc199808912be017428c8875086e3ddc1b9891f004a171c4a48397098e074a09ac331041239e2099c209066239e419b8331041239d41988215037206cc4638209041e01c449281b5094a04cc429813502a636bc69d810f113e17d44534153842a12940dc81b50412083c0998853026a01c449281f9009206e40da820f0266214c19880311b561b5469c8153021e13d435c88a683f3082410a820f066207e425281fd19ad07e61048215041e06e40d98337066200c466a83e707da07e44d884d509ae06242f18e72842b0de4104c3e507d20014080815f1eed06ee002815f03760fa40808f76837700140d78355066a0cdc1998e810dea0ccc19a835302be0cdc7408071042a18144d58208835f00140a1c35306aa1ffa002c031066a0cdc00284d306b214bc0718293035e050c1f581bb0bfa25c42548ea91c823ac4129860d031226f448188fd0b8e22b20ddc335066e0ccc74085cb095a11b20d7c4fd000a0cd419b833302860fac37c8e808287001429783590526085c7bb83f8800b1b4c00281431f82165c523414382860cd419b83331d023f042cc85ab08be11b4253865a828700141f583e902863ddc28181af09c9050e36980050dce135c01883370c1a0624763400586c200c419b83330ab20b940dd860f09ae0014705837b06fa12cc1c381891c3100162ac860f09ae0f1c1f583d700620fbc1cd8337066600142c88cdd1d1e06fc0c48603041a050c46085c911a90fbe26b8031066e0ccc2b6837b1d250f1e018833706663a441bd837d09660e1c0c48ec48377159419a82e506660cdc740837b1d5601c475983611c2615640188eaf0d7206ec071858109ae15b445e891d12de172475441bb87ae0cd419b80050b2214dc1f88ceb037e286c0dd42e58ab20b941e3899285cb156407184a5094e0fbc1728fc10b5611b21f7c559079a117c1e3c5990a9100c603e80308703165c2ce813a86af17cc4694197810a0d341e74031832e00c41ab808507020f1c7bb82170ffd0f1e0cb8357006204c41c0c357032e00c42cb838107370df43764357806212e4260819700e2187c32883570ab212d428683d307d60c7414a810b09c501f6312807d0639023e00f808e84d3202c40683d0832f0cc419b81971ce9083e2b985770aea15442ac820f07f9065e1bc84a500620cbc3828269079a0e042cb81968703006c093426980620cbc53c8f76832f11642d18381001d04d60448197172104ce25287050956140c04482690a6e03ba03ec07d052a0a7c099813486f30cc41998e5e83a71ee43ee8472819b169c2e640b1865e003a018c1f70bba121c2ee8031016203320cecebb1d6a1ae475c40cd87420bfc3ff835d08ee16644c94031819a02c42ee817d00e20cd41998e8b03a62424741821506f23a24236838d006208240ce84bd0d5d0de62d588331f821b2c4134215866a0ccc74280711d1a1adc35c8e890b56185c4be4209866a0ccc7448e8b075e13841bc41d3890e1772066c5dd090e0cd419980b10bba12bc66d8e8500e23a34253861d1212085474480cd0d721bd42d7845f1c121b040df896f128e2364316820903a60b3c47d42158b561bd2058c39b066a0ccc2ee84af00e212b425383311cb2121c19a83331d0a3a341988e59078e3a2435c861d02fa00142c88909019a02c42cb85af08be382427386c1128e25bc31681450ec220d435086d90ce609343af8e3b003214e2058c0b1042a3f021e3c5ab090a20cc05883c71f810e6e2ee81f707de0e6a1bcc3791d050e6e19983351d163a140388e8d0bba11fc26a83af09763a0c2b98551045a13841cd447f8bba172c2ee883108d90fbe25284ab074211fc071848707dd) (ReplayFast.packedGroup 6 0x1ac438a8a291b6605840be8dc907b200d454c8d05071a00dc65b86490c2206fc1b382990d3219720fbc3051b8636244fb8a29000a08743e382291dfa08647788015067e370c312817703ee082677a84a30eb234220bbc33f1b6e05dc02289a483f336fc6f083d91dea00d468841f78c6a118c0f4c099035f12dc56a41ad9b02361c0dd81ac833b00141828dc3033a06bc6c281d39b8e37440c186b10e2a26820d7cdc31b1228a44fb81ae83770f6401a41af800a08743e3822f0ece0cfc0e08225086236d46e98ef507b200d4683419d800a0c146e1819d1ba217ac3588219043a1c5477887c7145236cc6e483d9006a34146d984b90946094c13787f716020ffc0ea8f0b07ed06766e189f7033a00141178767038208944cd81b9035d06c62f48de0835f001410c8ee915261fda0cec0051b8636146c785eb043a1f1c0ce8d811b0e0f6401a8d85035b0c7c67e419d800a370c6c785eb043a1f1c6c383d904fa33f438e8fe082d3139c0b44197907e06c20c4c3db0c22268c31441779dea340a0bac5251b9105a624c854e82cb3bd4683415f830604d20a7c49b0ded02f611b80bc819f001409a822f049a1d9c0678b7a8287090c2c780f9017603440b64135800a1ef2080c63902021912099c2430c71014e00283e100a504ae19f87be824316bc2e641159de23ba41b78bad02c103ce121811481d309342c740db8c3a0a82060c00509360dfa04ec0c503320982044c393065501de129807680e700143c240698c3a117c01286d6803f097c30f853a800b001400f81f6800b007c19a8333000a3a1a018c67110ae19ea002c031000a02c2018c5dd003f007c1998337156a3a4a00fc0050062253455f800507a6007c034808900620014382812b08f614ac0da40698112001401883d30e0a06dc23d852a803f007c0348031000a01cc544808911da0274207841501b6238c2a78b69069a223426f80c110ed036e00f8331095e115c1bd837d15a2191c47380e9111a23bc299869910fa036c6d74069813a01a409080f3025706b407741218062001403983311cf1022600283d1011200c4207834d074600c4044840f069a129422e84a50b3a289a083c61d0af613e422f4101859a0c32018c031000a0cc419983d107a613cc72f85ab090a1764080835a806300141e983d1006210f41a680690366083409085a7075608241ad40318062041c00283d309e60f440958075026903ce00280f3026617d42fc8926826700140994135800a0cc41998e651cba398435c80f3026724b42fb8964825700141e984f307a2048403ac075090e04041ae41218062041c00f83310666399472e8e610d7223b40d689130c4a08f208fc35d06c610ec0f440ff88221062079c00511b20d5c46240b1890e0e841ae4075890e04ac1b1407380ea01ca00fc3350662007c735801f06620cdc1998e5f1cea022404e840f069a1294354409d800a0f42037c4db09aa2b52018c005157d007e018801f000a0cdc1998e93013a0ccc00283371d2601bc1d4834d079e0ccc00283371d260d34245810102c90276243835c810b0e941af407189e6122a037c479075900c6079801f803e00140a785971671007e038806f010a007c0028031029e0e8407f85ab0a360622044c00507a5021619b8ec680df0e84002814f003e006c2d58597000a01d40398071066a0e24037803116b2062475b407588f20e741ae4073810a065c1a684150df9007e038801f010a183200fc07303aa01d4038801f0826183203ac07303aa007c00d8074803f0cd40388eb7000a126401884af088e18340bb801f1d82132c7218ebf0eea385203ac38107162e2420f816480e70cd419b8ead000a0f445a88071800a15e2027c5af130d00160448335066e0014756401f8b5612140ba4005800a02c4027801f0242047c2208353073a181c22d401f800a013c09982ff035e013a002c04f01120cd4199801f0c0a3a240398071006204d47428e8d0d72189404c899306a61604002895b1282108c221853f041e2592039c04f02ca007e0448335003e0ccc69e80b1009e14a437584fb0a0a3a340a18e8902be02742228e850d821ae44a0887300ea01cc4768755114d057e19a80890666050c74480b10a0a3a34027803102be115c74286c1000a1ae4221891d12ca22f42e389091d05050e31285df009d04ce243804e8163013c058813306a62b52099c0b10243013c24381688163022419a801f066602c469e804f00e204d47428e8d024200142bf8577088a143c30285811d121ae4439894100e62b444534121809e110409040b1809e050c00f8089009e02c456884af006201c419a80050afe110c3cf85cb16b216040c48d4f1b8206740994135809e007c044843906160012058c32f0112013c0588165090e14a42a98fc28163013c058848703a502c61d0804f866a0cc40448e6a803f0cd419880890666013c72c801f0161013e04481bb026a013c21c841b0ab2154c0b241bb8376013c21c801f073e00143fa41bb809e10e40dd81350112121c21c845b08ba154c29e859d0836007c34b413581121772027c089063e0cd419b83331d02007c0448335066e0cc436883331d020e8419880890da20cd419b83331d021fec1c2804f0375047e294811e82430ebc0dd409d8a9e2b5427d83a68127024c04e812081df189418e408983f2)) (q (ReplayFast.packedGroup 6 0x5d46d9409b804237242f489830135046609580308113374c6db80891a1102c60588d0681c3090c08c40358062370c0708123028236946d98dd10bd60bd43e380351b9105066d5812301c236240a08de4806b0f6401a819f0ace342a0a0cdc313ee0cfc0f4846302820bd431a8f4b0411050631a8db682471e1c01840e98f3a0842070c1391b95032668180b1808a0b5a047c18904263fa43e380b1011e2692058cdb70582342204dcd05008a1e44109408f808a0322018c0311b3900de0088002806300c404d8037067202c46e1808f01d227dc10882191dd21d7477a80e11b12060c521816103aa0934091819081c336d46ed8dd30c7e341a047c08f006d033e2f48ddc80e73bc41084031813600dc0588dc30c3e362401880cf00e6371c6e6818301d237444fb821d026a372441b824d0d7204bc111890505161a8a039c09b0162187c01b8dc3027227dc0708183043201cc09a875d03aa09340e08123844a2aa40a040fb9dea342a070cdb504223bc42438f6708ba1264256836f0a1e0e344c9835c819f0ce42d58f5a806302c401b809b02fa372c30f84af01f62b5423c80310aaa04e44d940cb802e1bb204dc0370b4e0ce47ad80b080a3187c0bd8222806f032c1828037089a02c46e180511afe001c6d78da70bd6087478e82111dd2187c04a8a15049a126433d86d904de0a2c11140518162032c01b83051b86033c04d80510bd6048c149409b889a370c6c7809b03ee362a067c0cb01620c146e18d89002a03842f58213048606447de825904ba033c33181831a0e0a5405140e19bb6060c00a81b1019d032e18280371b86032c6d785eb01c2368410987d9029903862f582130fb2085a065c305006e02c46e180cb01c201440918dc309d617ac00a82e30521048e6e1833b09d617ac00a8123008a0b8c7808d0c824717ac0d740e19bce17ac10982150fb220d41758a1508c6126434384510d6e1b643ea4051802a37840288dea819711346e18d8f013617ac6c38325042a084c00087171fd2074201bcdab1b8600dc0658d851b8e372400a8525145236ca065c0371b860c144fb80b11b12032c1508db9019b0f6400a833f042614943e3803502c9032e6e189f7054205a201bcdc3060a02c40668d85145236cc6e88dc913ee0f6400a821304323fa43e38803153200d4070838d1a0a373404f81b9037e32dc77a8037014206d40d981a90196048c03040cd860a02c416e80cd1b8627dc30e816907b2005419f85c10c9e084c10c821d0c6a3d2c7f487c7100620dc23181f902ee2a644d280e108ba117c1c78391093212b427383710a1e100c28a82fb04fa1ae435085fb060e0b8431d42fb9dea27920b4c33f1b6e084c7a587c71dea342402284050eb205a41e542e59dfa086216ecdc313ee03340d6c2150f8606b216bc00b0a2507e64fb81f88583011415d42a1895e153c56a801b0b110a6610889fb04310a4e10e82191e3a1d741498183086204d4112856e8527375c4148db485230b646dd4005800a0d0a13ec0050b0d09be002834a80cf00140334241800a0902001c005000507ee00281fa84ab0014181424f800a0b72125c0050fe5091e00282d6846f0014160409f800a027a119c005053108be0028254845700141254229800a08ca113c005045d0876002822a843300141144215800a089a109c005043908460028218841b0014109400b800a002a103c0050421074e00282068193032424441d18bd201440708d8a80a300142f4846b00a2218a0d7c005052103a630d82aa819b12bc36f40b19b3a00146e18305019a37b42f580e904563c740588dcf03a236f40a6c49d1429033618280cd1b1203a46e1814d035e28a40e9820d0bd60eec09a420d800a17ac1158f1d030608dc6da41d39bd636fc6ed849b0ee907461d0801b042906be30c85ab092a0744121848f048e1a420a6c0e90b4e03341828dc313ee13f40a6819d85d6118c484414d829e36fa066c0051b1203a418280cd1b86074c058c0b10c4a121c0d78f668163189405884871ece264c56a84ab0a1d033600285a71b8606742f5814d019a373411582290e46200c6e486b9075e24242bc846307ae18c42fd867d0c06176a0a6c14d1b9506762d385cd1ba105f62d5855e829b185c300411594660512074cdab060a370c0be80e91b1a04546de8ded1bbe00142f5821d0f8e08ac78e86091dfa13ac1ec831515320d9c50a4115802a37b400285eb043a198c0ce40e9860a05f42268dc301d2367c06c820f1b26288c67f8045064a366a074c005041a0c140be8dc31452045407486b1041e1c544118db481d3376c6df81830726126c353814d01d237aa08ac0051b8604542f5822b1e3a08f624f8a14841f00142f5820e846f126c50a41159b8636fc4fb80050936303c60585c104320dd4778872d07220e3c1b884031bc218d423584671bd619643f685a50cfa20ac08a824f0d09085610a8388842f1b7c10ac49914290836002830502fa11346e18d8f013617ac1068d81041f126c21f420d9b0e0c940228a2319f907de2f582e282fb0c146e1817d1bda36346e781f71b7a377c00283d91b9e17ac10e87c7006a0c7c68741f79bda370c2f586251bbe001400a8229043a3bf43e389a5008a06765118d0e82fb36741828dc3033a09340fb8d851ba200142f5821d0f8e08a477e82190e5a) (ReplayFast.packedGroup 6 0xb9468f8097076604d4202815d0026330c0598d8900b60812059c625055227e433080b311be13ec3d7415d8112189419182e51a3e025c09a83b3054d025e714808906ca385426780ef09ce0a2c0ae809701e60bd2101c0890c4a0d941728d1f0b9a3d9c0d18e2309ce08ac1018e1485cb0c7c04442a79b12016c16d415d82560222099c3e70ba502fe281899d15122e1c21085730ad2184c53d40898112386c0ae80bf060a0a9c17240bf860a388c1818e271c36057470a8e2909d60a9c04483d91416149405f84631c4204cc71243039c36057470a820f1c51057670d8365067a0ecc1828e2902ba389c30f8651063a362414584ef0f7e025c08d82f59c4609f4712415d9c36057418282f482770f4c7bb8b87168e1082044ce1b1c0a022470a849d0196347c20280450bde38a42a182ad049a162c6c440899c3638141b283b30112347c24e83031bf2025c2d380fd140a1e94713873b0e2a04ec1868d8886070c14181809b1c4d0bd634082f48113386c1828e291c0a0ecc1b28089012e169c5028e2702ba019c711430d82d62b640ea8be51dca037417d430b82d62f9456c43078c320c8a0f5c30f063607ac58e430382ba1a0410941ad87260844778836f133e06b217fc35106e20f5c1ff83ce804b009423042e5868e084a12ec5b7153d064624e87a08107190404188de80a3064412e8050813716ec04d409785ca025a17dc24d0c9902ee312818d08fa08d405d42e5860a1a0212ec2250cfa18ca128c2130fb212743a880ae8457121c2b18071083a13e453583d109ca0da43074153869a041e23e81068183084c7a58fe90b05025e06080971c1a0c147148d89093a0eda060cdf9012e388470686511c4e0c8c30c8e2504a6030204bc09704ba386a04bce15012e3832051c29f0145047e1f58487023e29aa04bce1b1bf22ac4182809704a238a47128e230d72087441b80ef152a133a04bc0171c42381468f8d890726010c31b80971c4e004c661815300fa059e312822a82a701bc1d8815302cd08ae07784cf00f2029c0e384f9007616e4032409784560fcc77e849908920d3a031c09700c50b76023814a85af0b0c49c42d5808224e2091c123003d0b4e0c281b6859b3acc2f38eaa858717ac76941e9802607a2160c015002632ea155c97513e108e64e48228822f045c11c42a7826a3852151ce4d0bce395a0f8c01303e10a861ed854c8473096c11c429d9bda377c13e8de88527140c2674291908a334c0088e02840f093c3d4820681931654064426f9bde0044662416582ca0054345426b80223362132c1cb022106b6172834e826b17ac71440e981d206b409a42398ad6031411c8295098909763128322830f189415489f91682061a070c24d049d032607080c880a7004c029409d84f2027203cc29500f108b615182d281db0c4407641e583ca1b1a10bc7a70ba901c61f48070841309fc2b041ef81c207ba02cc2d500b104be30f812e840b011c13641f9805602da0fbc2710fe209920f8c00b0f920f6c52789a303e107a61ed8b4a83a300f466d41c3893a0a120dec015002233520ddc3c307823cfa0d8c6011d2503d608680f4835b19f44ea41a98516139c0fd419f843a3c743f04199880a2b7a00dc01b0c7905f62be81d882f716341094177838e03120bac047035d05a600981ae82cb34540098ca882bb1f647a5849b0ea5053e1eb866c8283060c227413b84a62052098c205036500b62d3840b026200b207ec3eb14d60f4c2d380fd06bd04e6546821881b7036c6f24137819e372a091cd9d0b7a36e208cc01101f708343b240cd819a007a06dc5bb1b39033e00f8dc31b12033c2ce859701b5033e06780150b3e084c33180fa816302c46ea40db827636aa058c01f016236242d98de50b6a36e46e18dcb019e126c06d8dab0b2e053a06dc59f002a0a1407d40cd8b3a0aaa058c01f027216742cb813b1b8602c44fb859f04261f1c6d58ef51a1606ec6ee40c983de08b407c82cd10cd02c62da8db88137097c30f819104460144141829f0d8e04dc0de408f86ee09b2018c68f10920a0c10f401f8062013400f4089803a1bb2036c06d08a901ee40782f4803f36ac03d801f00621af46e180150136033c176407b80f60d9400f80311b861af4058407b9b12007c0188dc30f0e1af468180451b6e17a449c406d9e3a087200fc031003e0224036807b1b5a370c6d485e904263d2c36e8d0102ba079c2b38475089606ca03dcdc300f637941078de680f700540188dc300f6377c2928dd907ea343c022832680f7033c00a849b04263d2c3ec86dd08aa01ec6ea83f51a1501ee1c982c3076a0daa036c089003e00c46e18d7f1b1a01b41078d8e80db361c2f483d900da33f423a81e7054e0a7403d4089824636e201ac3db0c21007e0188035011236946c2801f1b86374435e8d05008a1a72044cdab011200d46e1808f1b1203244fb80cd1bb9032630e8dc3054236fc2f580150432084c77e87c702ed02c66c38d8104d633f2047c089006a023c018409b808a342a047c25f038613a4028829f0d12031436381990379022601a8dab011e370c018809b002a187419f8b5b0f2e036c06480890a4a02c2064c0c91b6d023e6e180310136036c19f861d16b60fd42d280cf002a023a04dcd8701b617a40d640358062370c01a81191b4a36146e380150136)))) (q (q (ReplayFast.packedGroup 6 0xb4a016c24902aa2b4c0624027876a0ada00dc30506723bd400d848701322b542a885cd034628a4026850f0a5a14a405b835d00561bb200dc111078a006c2e7801b004e00b401b800b0a16089c3b3812919ea00441098299010a000c6ad408599e233cc2f3829880bf08e4166402d8036169c04283d700be15d42b980fd005a00dc005815b075e026c0f5850b0616042c10980a90bc216740d88ed301b635846ae809f195d036e11c82bb002233d2054c2890d1e0a0c05a4037878a00da013c3eb14d60f4c558855301b615fc054850d020a009a06dc5530f16076c55c81f906b9017e2d3805f010900de00d800b02b6173c51481eb024e0c2c09a80fb01b613bc0928251006d036e06d811881f7379c07d812a826b2424231813502822d9c3ec81250425050606d8db8826b379c09584a10586004419a8ea0825709446a58ce90022092a093c3eb14d60f4c0428553084215fc2684125824a1b0a07dc4a10586010c00880fb0d2a3b52092c2c3002200fc02540378426089c10a82710ece1c5441a80370cf2290c00881d5024e339201bccdf006e350208ccdb51a0632d41358118812f008c0d9401b878a006c7568ec3092e087478e8a291d0e047c18a812a8037006c04b83391dea3b4c6af804514523a4c202812504da165c0d184f1003d006e0058135145213ac2f583391dea067410e8f1d047a285424e8d451d3e011430f812f03ee165c0d1801b003d04d619c8ef51aea28a47508405092e02ba095c1a31b8504a67648ecd028233da093c1b3036e06e414583b90925006e00d84eb0bd60d042a682eb0426089c10e826d07ae147421287390fb21c5441b878b02522dd43498499097e151433b8671049a1b643ea86f31f561ae404a8e98803717ac00d41259d5a05ec6af4123843e05b4110411f8422087478e8ef10be104462d7824903da08fc7e98f2f022200a43764109836e071415280c481eb0d0415540cd819a379a079ca29023d038e160826e81c328a407940798c3e01e200bc01703ad00e601c800881af37d400ec01d001102f626780ef09ce1032039c0730651026e30f87ea81171014136405f87ca0fa40ed83d501c50136309822a8033133c0d480ee80130024005c05b04b9002609580091abe002c022830500120b5c026400b8012002c75640098032022c004804d0016005404d8d730c3e097c11182b300bd026e16c81bb0c560ef41a4408b8316002404587871a91022e0058009060a1b2424f80190012002c026815b05be0c5c27684eb011635e200cc0090016354a004c04d002a00240e1818b0031017e154805e8033006402680150016002424d809b017a0aa406b866b03c2057424b80af062e0c3a06bc49b002a0a1475b820501f23afa05ec49b00be1204101409b855a150c070805e801300240c587871d3d00660058ec0801301340058019002a127c3c38305013606bc18b80451d12003c004849f02b6093412d8257049e048c15480bd01ea066c02281d081370cc4750408b860e048a005c00b1abe002c026808b01ae0c1404d8ed081af035c0a4802102d613fc0f087550536031412b81a50c99035e25180151b96091c12787ef049a1d8c763408b80162acc749400b860a002c02680d7013635cc24d81090116342a084cd75085a175a06bc3050016013400a849d0096010c186808b802a05240b58ad9004207840dc84e709fe115409287d105361d74062814704ae0894326402182d62a3c0458f768017062c0058d45009a005418280d71af600842de81350212049c6878619082a13bc6bb8b4b02e217fa06bc04d060a00842de8015093e35d409a8109024e342c30c841509de35c45a580d702e30f5c1c6817d03c9002e0268305002a05e45598ea703b236f40b582a906461864751846b02e21994005808b007a28920ecc24703ea05c414580f91d4505e600a820702f2076401e8db919c60aa411841d987f636e41838e9c82f3005410381d902f20c0a0ecc0210b7a127c00a846b09b2253c1eb838d0a4225c40ec85590afa079609a89fc82f31864084c5bd004205e412b810903ca0c72181c1351bc5081e24f8043049e10bc1fd824d09de081c2c78ea4840f16f4010820707fe049a026c04d1cea013469c804d06220c0c50c83330002127473584050bde0c92188c33314320134156805f093a0c4473543038666013450c849d06050cd6161803d00950cce3c3804d1cbd0cc62f58e86865f07540dc8a6086571eac3da8540864f05ec2cc808e864b005473f4315893a2dd2188c4050dc10b7616e821280971274025408f880a0114047807a85870b0c67c430f880a3afa04fc1bf013d054e0a98068861b379c06dc2e504a1017e0ad80cd003e370c06780db1b96342c02f8de686070a1473542f5880a151a172c5e71bb90b36682803f195d009630b802514b508c60db823111be13fc3aa42c38bce33ea157c3db1cb90a9e00a801119a109ae01e8043196909765148e0c847300f4421420b802a09aa102c46b109902e641a828e812f0b0c16640898112382a00ec1e7003a025c23a81b3163a0a7c096820b01720312101cde705663b0a0aec25d02ba00220ebc0a10065057612d8257017b075c05e40f5893e08e407a862a826b00842de810902922b6409381e1055e022c326829b0c45025e0f3816a80b70c141018e050112) (q (ReplayFast.packedGroup 6 0x32019ce3f080a390a00bc05b1be1003600680cf00c6005c01980590142023409680238b42008c0f9822080b30cf42cf801f001601645a0833b067e0c1419e8173058a0ce408e889b021e34bc00c833b067a043c34f8d3c80b3093402c806183aa035a02cc1b7163a06cc17781768067005c2d082230de2087c006829f018a029c0e38061036602b40b74017846a0c84031833d0b3e033c00f833f001a168419d821f0442093413d8279002e00cc0058305058a01640d981d50116036406b8a0081b323dc45b813f119d035e00c89be81170cfc19e89ed00320c1419f833906760cf405a8015000e34cc733808b1cb501fe00c817480cb006449c4063867a167c067801f00ca035c005801d003234a4021828b067e0ce419d833d021e03647188e3d1c82005420282b503a608bc3e480f70e4a3f8403f83d700c5036600c833d06760ce4145804302560064276819103f6005471640d780ca033c06b831306360c840c2864a81af168406b821f002f036413d8279002d036617782cb018a0b243e740d78142003416380d705e20bcc06240d7850209fc00b4065867a167c067801f067e00742d08223044209dc07080d700ca34a4050808d08de031416782d10f9d019619f801d067238c400a833d1c820cec71e8019080a011c2d08221044a0cfc00e833d057e0b6c11b87c909ce03640dc8fe1045a0f5c053806481c300642d08221044a088c19e859f019e007c00e8339067603ac02384ed01f60404716801501c234a412082b9029e08da070c27701420384046c00d0119040600c833d0b3e033c00f819f01d503ee00c801d067a167c067801f01d60ce41748dee81f3006417440eb867a167c067801f0b420884111801d1be6007419c833d1c5e005419d8e3b04ee0934006849d049e34a405080e1011b0bdc17c808c81c3008c32540cf8b420c8a00ec59b0b3e26d400e40b98032084205bc0190431025600c821280cf16cc2d280f9048628c4080400980321c7a000c3051aea02541d98001001234a401680b9019e35ac05b8d710a9a13c41eb827d0af20a2c03384c4817335ac00080091a5202dc6b886250cc2006c03340959aa6006404a80b71ae2189418e84cf042a0a2c27380b91ad500260ca8008816f0384000c001016e006c69440b780120484000c0011a5200240e680011a52045c0044001819228a46b880fb049a049408c8d41016e000407540b7803228a41088ee901f6093408981191a8202dc08a8212824b02dc05a4115824a02cc08a4119803200b40af800a822700b4089800a816f0064016800b002a057c69a400180320004016800b0c4a08540af80b7106a02f46b340fb9ae2056c0e080fb044a019c00c802d001608643ae8119086234da08cc02d001628a46a08d35002a024208ac019005a002c10c875d0c4a059408a8d35196206246a740fb80320704016800b02b61894000858f1ae2019c10c875d022a359a075c02d019e011c016800b1a9e046469840b7860a28a46a583051a7602dc6b44035803200d2033c22500ce025204cc019027102561828d7480cf00645148d29005a002c35c806701d6086411382151e96118c3838715106a026456a863309ce1264264827d0d420a2c17084e9049a03ec697836f02c23b9404a8371084e0e640bf81df0f6d03ee00c80eb08c60264273827d051613a41268219044e1c543ae802d0016266c0dc81968123006404840d180320ac205bc019035902d600c81ae8007000c66840ab852a077204bcee500ef089417d403980360a4200cc039003200743d38986807300e400cc019012d00ee068803a807300740c987a7042e055c01c827703ce02aa037c04b0699016602c80b48097189403e806f031a00ea010c4a300ed0066016800b02f2012c2f380fb016e012c010815d02e20c1425080190d8902de0b883050942012c2f38179001602dc07dc015003639e205bc0210096010c1148f1d0bce0c545148e9a80970c140258a291d41012e010830502e235d40bc80fb02ba012c00c850a80970c1401081711aea010c0bc80fb00960572010c1790042179c0b8815d060a056405b865102d63b2c76c81d514521fdc74d8715098505e600e8097860a0a8a010c01d060a0a8c0ae817100420c1405b8158804305c40ae80fb060a12842858de70ca2008404b84e704aa127c5c640fb80160c1400a801b01f505c62e7815c82db06cc0f981b482bb0c1424b415985ca379a0aac33f0b662e0a08cc6250231025e04b8edc82a30c147324149800634fa0a2c0150015050609a82e71ca104d62f582e8825724e4717410787ce041c0fe834d077d04a665a80031a05049e304875d022904967f48f4b0a06153c04c849908c60bfa08cc01503060cac3b387150d6a051208ac183022a057a089c0951a69025e2f38ede806f055404b81c9006d025e04b8158822316644c3410b87ba0aba084cb41092103f611381af060201046e140eb8d72179c0898218817f0f9c3ef40b7945202fa04dc405079100b60ad802d0b3207b411f8221043e068404d80b6805b03ac01640fb8fca39e206dc4051cbd02de14f807904c1021651080848153004c106409f9e5e072c2f6859902a22aec10f8279039d02161248ad30109026e18c80d104ca0912042c185021206ca039c04103e1013620281af04c60d140394037886a) (ReplayFast.packedGroup 6 0x33c77a401d8b9e3bd406585a10b3e0164016801d1cde381c191820b0272007a00ec0590b4200746768039064603f200ec5a10b3e00b407c8323003d005e24d8f4b0fb2259c1b88a0908aa131c213853f0a2e1bfa006c00d054d00062268005005a005c1d98001011a0ad409b80b70eba02e4774802b0c3a013400e89f9044a09340a3832f1dc900ae2268005005a005c1d9802b008e04dc0ad818680633bd4656402b800202d200ec6250cc100060268015002e0ecc002802d14520cfc2268ef500c202543e38001003a0a9c0a8800f026e036c2a3401d8056005e002802d009e016c029801701560014182818f03de03bc14f84cf09f2189403e801b14520cfc05d8033009600f40fe80bf07a209a403c843b006e00c42f14017800a014c00d80ab060a063c0f780b91dd23bc404680ef0516133c27386250646013c514833f002e00dc00e82750fee094c251838d03aa03a40d9806912d500763a0833f053a00bc02e4017800a014c00d80ab060a063c0f7808d0e82133c077828b09ce1894191801d000200bc6d58cb91bc6005c6ee40698c1609a2029c04f000a00b402d80531cd6018600d800480a70054029808c80bb3bd400040538c4a0014016833f089a3bd40008247064604da027c625064628a40278005005a382400d8e59002a0cfc77a8001089a010c09b404f81de0a2c26784e70c4a0c8c18f8001011a1d04514802f1b71007626784f90c4a0c8c0778079003a054a026c005009300b4005403d80de133a01bc02d02b616c45094033800a056c098805d16aa0f42014c295053e04fa013c61f063a0a5414f8005049a096406281c700c206ca00ec585099e13cc052801c804b001406e8295163a086c1268060803b078c07f8092802f005405b875d037e0f8402981470c5e043a002c01d000a0c1c00b8029004a390c71a8d9d060a050200bc3c5000b00a4729807306ca00947218075000a005c01381cb0092367427680cb00d1009e729800500e60d9403a8017004e009472180371a5200f4039836500ea005c7298005006e00940198d291c8604643e28f1d108e2a74231804d1c690126012807306ca00cc6948e5300ea005c721804909da013c08c87c51e3a2a74231804d8b5e0482024c073000a0d9403a8017004e0094721803d809a36442d7812c806f01246ce8073004a390c27680690b5e1f2c5948225006e00f472b4069804a390c027cccb03d238d2024c0251c8636740278e350ef6393201ece4d030212742318593023d009e01286671c85001604780251c8600140208075004e030c0594027800a009472180410092022c03980251c8638cc4ba80fb080a0214694400580ea394c0028027011e038a013c0251c8601ac0388aa705fa395a002c0d51ca601cc0128e43011e030c071800500d2069c2d48523010a00f2002c46b012a3fa408b80270009023e03a80730142002a03ac073004a390c09e8075011e030c0658d2900f7127403d408f80ea005403980251c863674276809b1a52032c71a4075804a390c0898072805300a47234073945238fa014ca29005238fa038c0251c860f6407a81cb1bed01a6663800f1b3100a6034802900b2332a014ca290052005c0128e43008200440484069804a390c694802b8c4a023a014c0251c8600a471a80cb024d00a60128e430052044404a80a9199500a60128e4300e600947218ccb039639341ec80c101e2392a012c02500ea28a4038831f0276139c149801d1a5207fc72b80ef01920a2c729809504fa1ce40178d9a804b01d40128655003a394c0758837003a01d40ff8e57017a3932012c07500d2027c4ca80f301a600ac01480250512041405fc1c7017e0d342674105803a01d451482690bc616fc2d8862502c5009651480250ee210aa034c075003a07fc04f831f00d2041c0a9810509f207ac5a783d10876071c0b38069021204740d582090e660a1c22b8674823b18740aa85b30ba1041608381530d060f4203ac075003a391a03aca19014e0cf47fd8e3e807b34a46658013007a0472038c0710ac6121c30984f909ca0da43078074815301040544039805a00e200ec01d0f7d02862d780a08203382c0168e3c81db198c04a40e3801e3312061c00f01c501b624e84ef00d9010e02180b480d711ac03540b3823a37ba043c49d0201020e02080b4801f003c08282a904e6020c46f8557036e2ac404387548107041415682a904e6237c2ab85090a4e14a41ef8a910f2a0a0411d81c7018a03b40b5400f8c4a0414061833f001e02cc14b8661055208d40bb8082817702ac2678133069a02ec09fc0c5038e05b2093c13f1a51006600c812682af006414c414f80320b5207ec01901f9026e00c809a80e70064039404d8032013209fc019064d04e600c82dc825b00640bd407b803201ea047c019011d030600c80c081d30064074406d803201b2029c01900a5001600c80048257006430840af803202ba092c019149d048600c832c80d70064035411f8032147a08ec01905d9046600c89f2822f006417141158032092a089c01905b1043e00c82328203006413340fb8032098a075c0190439038600c821481b3006435240ad8032080204fc23f013d029e00c825080eb01d41e840a18032047a046c019044d022e00c8168806700cc69440639b8600fe01f80b480b33bd4006c59b130e))) (q (q (ReplayFast.packedGroup 5 0x7630c831d053e28a400285cf067a056c08d82430b1e00cc091809d0075004e0008d5b022a371a008c0110b9e28a4001801300020014046801d022a357a00ec2bf09de045c6b840139452000c0538001000a00b42e7800b1452000c00780110612371c009805f00c9004e0008dcd1b921ae40008d051b9a02dc3838003000a0c140108dcf0b66009c0284011800a00b40058a290006003c0008a29000600142e78305002204540538d6480230c146f3400f800a2b640b581b903aa026403b80d6801b28a4001400982ae02c2001c005003600040048003001a3a52001c0010012000c002815b0202003c7408015011a1c542e78d3f048e1fdc51f8db2801b00040048003000a056c0808015001a194430f8db3063a04bc01480431a7d003e0008003000a056c0048101002a003404a80590cc634fa004c00d00060014004809500920054008800f091a052c0238d3c801f003c6dc401180b20032004c00d00b20014016800b0006051418280130012118c23580111b7e04546a54011800a00b4005808d02b619e40088db51b76019c0a14011812a1f6408a8b751ae2350424f80671a9100360018005005a00340088cbd002a007419e8013196a0454018401d800600340088005005a32f400a8cdb003a03b4656401d802200dc66d40118022004e009800515b205ac0dc81d5011a026438a8096802700140168651060e05ac7088e0f03aa1b8a008c00100220c140b9801301c21f0c09280628023004c2e78095007e04a2006c0010006001401686ef19ba00340008e81012a173c0a4400d8002001466e8003005a1bbc000804107b60ecc00283051d2e00b415080e1025604dc38984e704e603dc22980568007000472d800502a2038404a8f9d0fb2003472c833d1dea34bc001800f1b4213bc22a802f093e0a2c731861f0639000e0168e01054e000a006c005005a38040068da1001e0a9c0418cd0801b00040238e5b000a05442758c35186600b470080e1012a153417582bd1f3a1f6428e84250ed212fc2a28fab0df63dac395801d051a01fc00680111dea040c0728d2e803b02343b380e1106a3e7414780e701b22f441f18055015a051a00bc005002e173c00e80cb000239d200ec001003a00b4044814f0002016467a401d800200b470980cb1cce016467581bd003e03f200bc02d0b9e0074015803d019639647018c3b186e016401c809502ae005a01ec02b003a00f4182820f003639fa01ec02b00b2032c0a88cd109d6042c095402b80b2173c00e802d005600dc24d80f901a2007c0584037860a000400f817301c21f0c0928cb505ce3382015c039003e025406f8dc2803f) (ReplayFast.packedGroup 3 0x15c45478747021a031a008c0010012018473a800f814e000a005c00b002d00360048daa80173bd4097801f00462c7405181b6801300140168145009a00341b2800b0012005c02c8011001e187c002802d0026005400c81350161005615980cc80270c146e180fd00da33ba008c0010016002402c801119d6003c07e4011801600240088059000a00b4009800f026d004e00084f1006a33d2008c001060a3b4a004c005060a00b4007801300220022009c001001e0014016813713da0192008c08d057e03e40368d5880170014016800b002a001401685cf001628a4001802506120044183809506da0e3400e80a70025)) (q (ReplayFast.packedGroup 2 0x40058003060a00240308011012a13343e380131cee137469982f5008a026c00684e7151e043451f808080270c140048061000602543ec8011001601ec0a68d3a80230004182800900c2002c0088d311cce39c461b8c3b1cda018400180950fb21cd424e80af00da021c22a8401080e0034232846909ce) (ReplayFast.packedGroup 1 0x28a4002801b0016002469c8001001e00440068003060a00241838007033239aa007c00f002300040048e74801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25773 : (runProg 6 (evenMask 217) (s25773,get4 s25773 0) p25773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h11 h50 h51 h55 h57 h68 h69 h73 h74 h75 h85 h89 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s25773 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3797,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1229 96),Z5127,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1984,(R (R Z6334 u55 55) u119 119),Z1984,Z1984⟩,⟨(R Z2759 u50 50),Z7522,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z326 u3 3),Z4153,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1451 96),Z5299,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2168,Z6650,Z2168,Z2168⟩,⟨Z3075,Z7769,Z3075,Z3075⟩⟩,⟨⟨Z695,Z4493,Z695,Z695⟩,⟨(R u96 Z1608 96),Z5674,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,Z7072,Z2338,Z2338⟩,Z3317⟩,⟨⟨Z991,Z4770,Z991,Z991⟩,⟨Z1811,Z5869,Z1811,Z1811⟩,⟨(R u112 Z2479 112),Z7402,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3855,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5183,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R Z2028 u119 119),(R (R Z6386 u55 55) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2936 113),(R (R Z7553 u55 55) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u68 Z380 68),Z4241,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u89 Z1504 89),Z5368,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u11 Z2207 11),(R (R Z6700 u55 55) u119 119),(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R Z3126 u57 57),(R (R Z7793 u55 55) u119 119),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z773 u75 75),Z4597,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1652 96),Z5726,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2361 48),Z7092,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3341⟩,⟨⟨(R u68 Z1027 68),Z4823,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1848 68),Z6066,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2518 113),Z7444,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u89 Z1342 89),Z5230,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2067 112),(R (R Z6554 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2990,Z7605,Z2990,Z2990⟩⟩,⟨⟨(R u11 Z519 11),Z4331,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1533 32),Z5501,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),Z6952,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3167,(R (R Z7813 u55 55) u119 119),Z3167,Z3167⟩⟩,⟨⟨(R Z905 u50 50),Z4643,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1712,Z5775,Z1712,Z1712⟩,⟨(R u48 Z2404 48),Z7139,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3434⟩,⟨⟨(R Z1116 u21 21),Z4904,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1887,Z6116,Z1887,Z1887⟩,⟨Z2628,Z7462,Z2628,Z2628⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3993,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1411 u75 75),Z5263,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2135 u73 73),Z6600,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3032,Z7738,Z3032,Z3032⟩⟩,⟨⟨Z634,Z4397,Z634,Z634⟩,⟨(R u32 Z1576 32),Z5564,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),(R Z7004 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3235 u55 55)⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4711,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1762 u66 66),Z5829,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2436 112),Z7155,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3491⟩,⟨⟨(R u85 Z1175 85),Z5058,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1943,(R (R Z6156 u55 55) u119 119),Z1943,Z1943⟩,⟨Z2678,(R Z7482 u118 118),Z2678,Z2678⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1238 96),Z5141,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1998 u55 55),Z6342,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2866,Z7531,Z2866,Z2866⟩⟩,⟨⟨Z344,Z4193,Z344,Z344⟩,⟨(R u96 Z1458 96),Z5306,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2172 74),Z6664,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3087,Z7773,Z3087,Z3087⟩⟩,⟨⟨(R u74 Z715 74),Z4512,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1633 32),Z5686,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2342,(R Z7077 u118 118),Z2342,Z2342⟩,Z3321⟩,⟨⟨(R Z1012 u4 4),Z4775,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1815,Z5930,Z1815,Z1815⟩,⟨(R u112 Z2483 112),(R (R Z7407 u55 55) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3862,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R (R Z1328 u10 10) u25 25),Z5189,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u48 Z2038 48),Z6398,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,(R (R Z7563 u55 55) u119 119),Z2958,Z2958⟩⟩,⟨⟨(R u68 Z392 68),Z4249,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5389,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2223,Z6887,Z2223,Z2223⟩,⟨Z3141,Z7797,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4609,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5740,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2376 112),(R (R Z7103 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3388⟩,⟨⟨(R u68 Z1034 68),Z4846,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u68 Z1857 68),Z6078,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2552 113),(R Z7448 u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u74 Z1350 74),Z5234,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2074 112),Z6572,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2996,Z7617,Z2996,Z2996⟩⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z4339,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u96 Z1547 96),Z5524,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),(R Z6966 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,Z7822,Z3182,Z3182⟩⟩,⟨⟨Z920,Z4671,Z920,Z920⟩,⟨Z1730,Z5784,Z1730,Z1730⟩,⟨(R u48 Z2408 48),Z7143,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3443⟩,⟨⟨(R u85 Z1126 85),Z4926,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1896,Z6130,Z1896,Z1896⟩,⟨Z2648,(R Z7469 u118 118),Z2648,Z2648⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4025,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5267,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2142,(R Z6610 u118 118),Z2142,Z2142⟩,⟨Z3042,Z7742,Z3042,Z3042⟩⟩,⟨⟨(R Z644 u9 9),Z4407,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1580 32),Z5576,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2308,Z7008,Z2308,Z2308⟩,Z3260⟩,⟨⟨Z971,Z4719,Z971,Z971⟩,⟨(R Z1786 u51 51),Z5836,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u48 Z2462 48),Z7162,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3500⟩,⟨⟨(R u85 Z1188 85),Z5062,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1955,Z6166,Z1955,Z1955⟩,⟨(R u49 Z2687 49),Z7486,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1245 96),Z5145,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z6349,Z2007,Z2007⟩,⟨(R Z2892 u118 118),Z7537,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z349 u69 69),Z4212,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1487 u21 21) u25 25),Z5334,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨Z2179,(R (R (R Z6674 u55 55) u118 118) u119 119),Z2179,Z2179⟩,⟨Z3103,(R Z7777 u118 118),Z3103,Z3103⟩⟩,⟨⟨(R u11 Z736 11),Z4545,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨(R u96 Z1644 96),Z5697,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2346,Z7081,Z2346,Z2346⟩,Z3326⟩,⟨⟨Z1017,Z4780,Z1017,Z1017⟩,⟨Z1820,Z6032,Z1820,Z1820⟩,⟨(R u49 Z2500 49),Z7413,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3866,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1333 u10 10),Z5204,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2045 48),Z6440,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7590,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4277,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1519,Z5405,Z1519,Z1519⟩,⟨Z2232,Z6895,Z2232,Z2232⟩,⟨(R Z3155 u117 117),Z7801,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4619,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5744,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2386 112),Z7129,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3395⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4875,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1865,Z6090,Z1865,Z1865⟩,⟨(R Z2574 u118 118),Z7453,(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3647⟩⟩,⟨⟨⟨Z262,Z3885,Z262,Z262⟩,⟨(R u11 Z1379 11),Z5252,(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6582 u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3005,(R Z7626 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4353,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u96 Z1557 96),Z5543,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),Z6992,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3206 u118 118),(R (R Z7828 u55 55) u119 119),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4689,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1737 u50 50),Z5801,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2428 112),(R Z7147 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3449⟩,⟨⟨Z1138,Z5007,Z1138,Z1138⟩,⟨(R (R Z1920 u69 69) u117 117),Z6140,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2669,Z7473,Z2669,Z2669⟩,Z3697⟩⟩,⟨⟨⟨Z308,Z4041,Z308,Z308⟩,⟨(R u32 Z1430 32),Z5280,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2157,Z6620,Z2157,Z2157⟩,⟨Z3046,Z7747,Z3046,Z3046⟩⟩,⟨⟨(R Z668 u69 69),Z4433,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1600 96),Z5597,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,Z7016,Z2315,Z2315⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z982,Z4725,Z982,Z982⟩,⟨(R (R Z1791 u3 3) u51 51),Z5855,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2471 48),(R (R Z7167 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3510⟩,⟨⟨(R u32 Z1209 32),Z5068,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1968,Z6310,Z1968,Z1968⟩,⟨Z2744,Z7492,Z2744,Z2744⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3847,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u89 Z1293 89),Z5160,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2018,Z6366,Z2018,Z2018⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7546,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z356,Z4233,Z356,Z356⟩,⟨(R u89 Z1499 89),Z5353,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2189,(R Z6686 u118 118),Z2189,Z2189⟩,⟨Z3108,(R Z7782 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u11 Z743 11),Z4575,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨(R u96 Z1648 96),Z5707,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2351 48),Z7087,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3333⟩,⟨⟨Z1022,Z4793,Z1022,Z1022⟩,⟨(R Z1844 u4 4),Z6049,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2508 113),Z7417,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3871,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u89 Z1338 89),Z5216,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2058 112),Z6538,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z7596,Z2984,Z2984⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4299,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1523 32),Z5416,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2239 u75 75),(R (R Z6942 u55 55) u119 119),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3163,Z7805,Z3163,Z3163⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4632,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5760,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2390 112),(R (R Z7133 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3428⟩,⟨⟨Z1095,Z4880,Z1095,Z1095⟩,⟨Z1880,Z6110,Z1880,Z1880⟩,⟨(R u113 Z2615 113),(R (R Z7457 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3653⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,⟨(R u89 Z1390 89),Z5258,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2121,Z6592,Z2121,Z2121⟩,⟨(R (R Z3020 u51 51) u57 57),Z7733,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4363,Z621,Z621⟩,⟨(R u96 Z1561 96),Z5560,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2275 112),Z6999,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,(R (R (R Z7844 u55 55) u118 118) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4701,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1755,Z5823,Z1755,Z1755⟩,⟨(R u112 Z2432 112),Z7151,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩,⟨⟨Z1165,Z5042,Z1165,Z1165⟩,⟨Z1930,(R Z6150 u118 118),Z1930,Z1930⟩,⟨Z2674,Z7477,Z2674,Z2674⟩,Z3704⟩⟩,⟨⟨⟨Z315,Z4101,Z315,Z315⟩,⟨(R u96 Z1444 96),Z5288,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,(R (R Z6640 u55 55) u119 119),Z2164,Z2164⟩,⟨Z3050,(R (R (R Z7759 u55 55) u118 118) u119 119),Z3050,Z3050⟩⟩,⟨⟨Z679,Z4461,Z679,Z679⟩,⟨(R u96 Z1604 96),Z5658,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,(R (R (R Z7027 u55 55) u118 118) u119 119),Z2332,Z2332⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z986 u81 81),Z4751,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1799,Z5860,Z1799,Z1799⟩,⟨(R u112 Z2475 112),Z7171,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3528⟩,⟨⟨(R u32 Z1216 32),Z5072,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z1974 u118 118),Z6322,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2754,(R (R Z7497 u55 55) u119 119),Z2754,Z2754⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1232 96),Z5132,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1988,(R (R Z6336 u55 55) u119 119),Z1988,Z1988⟩,⟨Z2840,Z7523,Z2840,Z2840⟩⟩,⟨⟨Z331,Z4169,Z331,Z331⟩,⟨(R u96 Z1452 96),Z5303,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2169 74),Z6652,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3077,Z7770,Z3077,Z3077⟩⟩,⟨⟨(R Z697 u10 10),Z4499,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1627 32),Z5679,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,Z7073,Z2339,Z2339⟩,Z3318⟩,⟨⟨Z993,Z4771,Z993,Z993⟩,⟨Z1812,Z5870,Z1812,Z1812⟩,⟨(R u112 Z2480 112),Z7403,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3542⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5184,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2030,(R (R Z6388 u55 55) u119 119),Z2030,Z2030⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R (R Z7557 u55 55) u118 118) u119 119),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u68 Z385 68),Z4243,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u89 Z1505 89),Z5374,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u11 Z2209 11),Z6710,(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨(R Z3127 u57 57),Z7794,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z774,Z4601,Z774,Z774⟩,⟨(R u96 Z1653 96),Z5727,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2362 48),Z7093,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3375⟩,⟨⟨(R u68 Z1029 68),Z4824,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u68 Z1853 68),Z6070,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7445,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3877,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5231,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u112 Z2070 112),(R (R Z6556 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2993,(R (R Z7608 u55 55) u119 119),Z2993,Z2993⟩⟩,⟨⟨(R u11 Z522 11),Z4333,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1534 32),Z5505,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),(R (R Z6955 u55 55) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3175,(R (R Z7814 u55 55) u119 119),Z3175,Z3175⟩⟩,⟨⟨(R Z906 u50 50),Z4647,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1723,Z5776,Z1723,Z1723⟩,⟨(R u48 Z2405 48),(R Z7140 u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3436⟩,⟨⟨(R Z1117 u21 21),Z4910,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1891,Z6117,Z1891,Z1891⟩,⟨Z2645,(R (R Z7464 u55 55) u119 119),Z2645,Z2645⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3995,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1413,Z5264,Z1413,Z1413⟩,⟨Z2136,Z6602,Z2136,Z2136⟩,⟨Z3035,Z7739,Z3035,Z3035⟩⟩,⟨⟨(R Z639 u9 9),Z4399,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1577 32),Z5565,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),(R (R Z7005 u55 55) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R Z3236 u55 55)⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4713,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1763 u66 66),Z5831,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2437 112),Z7156,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3493⟩,⟨⟨(R u85 Z1177 85),Z5059,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1950,Z6158,Z1950,Z1950⟩,⟨Z2679,(R (R Z7483 u55 55) u119 119),Z2679,Z2679⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3827,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u96 Z1241 96),Z5142,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1999,Z6345,Z1999,Z1999⟩,⟨Z2885,Z7532,Z2885,Z2885⟩⟩,⟨⟨Z346,Z4197,Z346,Z346⟩,⟨Z1466,Z5309,Z1466,Z1466⟩,⟨Z2176,Z6668,Z2176,Z2176⟩,⟨Z3099,Z7774,Z3099,Z3099⟩⟩,⟨⟨Z721,Z4533,Z721,Z721⟩,⟨(R u32 Z1639 32),Z5692,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2343,(R (R Z7078 u55 55) u119 119),Z2343,Z2343⟩,Z3322⟩,⟨⟨(R Z1014 u4 4),Z4776,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1817,(R Z5934 u118 118),Z1817,Z1817⟩,⟨(R u112 Z2484 112),Z7408,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3863,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R Z1329 u25 25),Z5197,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2039 48),Z6414,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z7566,Z2959,Z2959⟩⟩,⟨⟨Z403,Z4255,Z403,Z403⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5393,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2226,Z6891,Z2226,Z2226⟩,⟨Z3147,(R Z7798 u118 118),Z3147,Z3147⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4613,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5741,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2377 112),Z7104,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3392⟩,⟨⟨Z1037,Z4848,Z1037,Z1037⟩,⟨Z1858,Z6080,Z1858,Z1858⟩,⟨(R u113 Z2556 113),(R (R Z7449 u55 55) u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3641⟩⟩,⟨⟨⟨Z249,Z3881,Z249,Z249⟩,⟨(R u74 Z1353 74),Z5236,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2076 112),Z6574,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2997,(R (R Z7619 u55 55) u119 119),Z2997,Z2997⟩⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z4345,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1548 96),Z5526,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),(R (R Z6967 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R (R (R Z7823 u55 55) u118 118) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z922,Z4673,Z922,Z922⟩,⟨(R Z1733 u50 50),Z5785,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2409 48),Z7144,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3445⟩,⟨⟨(R u85 Z1127 85),Z4931,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1897,Z6132,Z1897,Z1897⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7470 u55 55) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3672⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4029,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1424 32),Z5269,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2144,(R Z6612 u118 118),Z2144,Z2144⟩,⟨Z3043,(R (R Z7744 u55 55) u119 119),Z3043,Z3043⟩⟩,⟨⟨Z660,Z4413,Z660,Z660⟩,⟨(R u32 Z1581 32),Z5581,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,Z7009,Z2312,Z2312⟩,(R Z3261 u119 119)⟩,⟨⟨Z972,Z4720,Z972,Z972⟩,⟨(R Z1787 u3 3),Z5837,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2466 48),(R (R (R Z7163 u55 55) u118 118) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3503⟩,⟨⟨(R Z1199 u119 119),Z5064,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1957,Z6294,Z1957,Z1957⟩,⟨(R u49 Z2698 49),Z7487,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1247 96),Z5146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2010,Z6350,Z2010,Z2010⟩,⟨(R u113 Z2921 113),Z7539,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4217,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5336,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u74 Z2180 74),(R (R (R Z6676 u55 55) u118 118) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3104,(R (R Z7778 u55 55) u119 119),Z3104,Z3104⟩⟩,⟨⟨(R u11 Z737 11),Z4547,(R u11 Z737 11),(R u11 Z737 11)⟩,⟨(R u96 Z1645 96),Z5702,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2347,Z7082,Z2347,Z2347⟩,Z3327⟩,⟨⟨(R u68 Z1018 68),Z4781,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1821,Z6042,Z1821,Z1821⟩,⟨(R u49 Z2501 49),Z7414,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3868,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨(R u89 Z1335 89),Z5205,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2047 48),Z6533,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7592 u118 118),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4289,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1520 32),Z5412,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2236,Z6933,Z2236,Z2236⟩,⟨(R Z3156 u117 117),Z7802,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4620,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5745,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2387 112),Z7130,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3397⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4877,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R u113 Z2603 113),Z7454,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3649⟩⟩,⟨⟨⟨Z263,Z3886,Z263,Z263⟩,⟨(R u11 Z1380 11),Z5253,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6584 u118 118),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3006,(R (R Z7627 u55 55) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R u74 (R u68 Z606 68) 74),Z4355,(R u74 (R u68 Z606 68) 74),(R u74 (R u68 Z606 68) 74)⟩,⟨(R u96 Z1558 96),Z5545,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),Z6993,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3207,(R (R Z7829 u55 55) u119 119),Z3207,Z3207⟩⟩,⟨⟨(R Z931 u81 81),Z4693,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1749,Z5813,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R (R Z7148 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩,⟨⟨(R Z1147 u118 118),Z5024,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6142,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2671,(R Z7474 u118 118),Z2671,Z2671⟩,Z3699⟩⟩,⟨⟨⟨Z309,Z4043,Z309,Z309⟩,⟨(R u32 Z1431 32),Z5284,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2158 u10 10),Z6626,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3047,Z7748,Z3047,Z3047⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4445,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),Z5603,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2326,(R Z7017 u118 118),Z2326,Z2326⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z983 u81 81),Z4731,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1796,Z5856,Z1796,Z1796⟩,⟨(R u112 Z2472 112),(R (R Z7168 u55 55) u119 119),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3512⟩,⟨⟨(R u32 Z1210 32),Z5069,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1971 u118 118),Z6314,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2748,Z7493,Z2748,Z2748⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3848,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5164,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2024 u119 119),Z6370,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u113 Z2930 113),(R (R Z7548 u55 55) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z377,Z4236,Z377,Z377⟩,⟨(R u85 Z1500 85),Z5359,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2203,(R (R Z6692 u55 55) u119 119),Z2203,Z2203⟩,⟨Z3109,(R (R (R Z7787 u55 55) u118 118) u119 119),Z3109,Z3109⟩⟩,⟨⟨Z748,Z4579,Z748,Z748⟩,⟨(R u96 Z1649 96),Z5712,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2352 48),Z7088,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3335⟩,⟨⟨(R u68 Z1023 68),Z4796,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨Z1845,Z6050,Z1845,Z1845⟩,⟨(R u113 Z2509 113),(R Z7418 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3873,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5217,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u112 Z2061 112),Z6539,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,Z7597,Z2985,Z2985⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4303,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1530 32),Z5453,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2240 u75 75),Z6946,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3164,Z7807,Z3164,Z3164⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4633,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5764,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,Z7136,Z2401,Z2401⟩,Z3430⟩,⟨⟨Z1108,Z4889,Z1108,Z1108⟩,⟨Z1881,Z6113,Z1881,Z1881⟩,⟨(R u113 Z2616 113),Z7458,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3656⟩⟩,⟨⟨⟨Z288,Z3954,Z288,Z288⟩,⟨(R u89 Z1397 89),Z5259,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2131 u73 73),Z6594,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7734,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4367,Z622,Z622⟩,⟨(R u32 Z1573 32),Z5561,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z7001,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3223,(R (R (R Z7845 u55 55) u118 118) u119 119),Z3223,Z3223⟩⟩,⟨⟨Z936,Z4703,Z936,Z936⟩,⟨Z1759,Z5825,Z1759,Z1759⟩,⟨(R u112 Z2433 112),Z7152,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3460⟩,⟨⟨(R Z1169 u21 21),Z5043,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1931,(R (R Z6153 u55 55) u119 119),Z1931,Z1931⟩,⟨Z2675,Z7478,Z2675,Z2675⟩,Z3706⟩⟩,⟨⟨⟨Z316,Z4124,Z316,Z316⟩,⟨(R u96 Z1445 96),Z5289,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2165,Z6644,Z2165,Z2165⟩,⟨Z3051,(R (R Z7763 u55 55) u119 119),Z3051,Z3051⟩⟩,⟨⟨Z680,Z4463,Z680,Z680⟩,⟨(R u96 Z1605 96),Z5668,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2334,(R (R Z7033 u55 55) u119 119),Z2334,Z2334⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z988 u81 81),Z4757,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1808,Z5861,Z1808,Z1808⟩,⟨(R u112 Z2476 112),Z7172,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3536⟩,⟨⟨(R u32 Z1218 32),Z5083,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1975 u118 118),Z6324,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2755 u50 50),Z7498,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1235 96),Z5133,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1990,Z6338,Z1990,Z1990⟩,⟨(R Z2864 u55 55),(R (R Z7527 u55 55) u119 119),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z333,Z4172,Z333,Z333⟩,⟨(R u96 Z1456 96),Z5304,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2170,(R Z6656 u118 118),Z2170,Z2170⟩,⟨Z3078,(R Z7771 u118 118),Z3078,Z3078⟩⟩,⟨⟨(R u74 Z702 74),Z4501,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1628 32),Z5681,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,Z7075,Z2340,Z2340⟩,Z3319⟩,⟨⟨(R Z1010 u4 4),Z4772,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1813,Z5871,Z1813,Z1813⟩,⟨(R u112 Z2481 112),Z7404,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1307,Z5185,Z1307,Z1307⟩,⟨(R u48 Z2032 48),Z6390,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7561 u55 55) u119 119),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z389,Z4245,Z389,Z389⟩,⟨(R u85 Z1506 85),Z5376,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2217,Z6712,Z2217,Z2217⟩,⟨(R Z3130 u57 57),Z7795,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z775 u75 75),Z4605,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1654 96),Z5733,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2364 48),Z7094,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3384⟩,⟨⟨Z1030,Z4825,Z1030,Z1030⟩,⟨(R u68 Z1854 68),Z6074,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2550 113),Z7446,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3878,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u74 Z1347 74),Z5232,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2071 112),Z6560,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2994,Z7611,Z2994,Z2994⟩⟩,⟨⟨(R u11 Z531 11),Z4335,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1535 32),Z5508,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z6961,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R Z7818 u118 118),Z3180,Z3180⟩⟩,⟨⟨(R Z907 u50 50),Z4665,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1725,Z5777,Z1725,Z1725⟩,⟨(R u48 Z2406 48),(R (R Z7141 u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3437⟩,⟨⟨(R u85 Z1122 85),Z4915,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1892,Z6118,Z1892,Z1892⟩,⟨Z2646,Z7465,Z2646,Z2646⟩,Z3666⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4013,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1414 32),Z5265,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2139,Z6604,Z2139,Z2139⟩,⟨Z3037,Z7740,Z3037,Z3037⟩⟩,⟨⟨(R Z640 u9 9),Z4401,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1578 32),Z5573,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z7006,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R Z3258 u119 119)⟩,⟨⟨Z967,Z4715,Z967,Z967⟩,⟨Z1765,Z5832,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z7157,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3495⟩,⟨⟨(R u85 Z1185 85),Z5060,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1951,Z6160,Z1951,Z1951⟩,⟨Z2680,(R (R Z7484 u55 55) u119 119),Z2680,Z2680⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3828,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1242 96),Z5143,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2002 u55 55),Z6346,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R (R Z2887 u118 118) u119 119),(R (R Z7535 u55 55) u119 119),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R Z347 u69 69),Z4199,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1476,Z5312,Z1476,Z1476⟩,⟨(R u74 Z2177 74),Z6670,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3100,Z7775,Z3100,Z3100⟩⟩,⟨⟨Z724,Z4535,Z724,Z724⟩,⟨(R u32 Z1642 32),Z5693,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2344,Z7079,Z2344,Z2344⟩,Z3323⟩,⟨⟨(R Z1015 u4 4),Z4778,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1818,(R (R Z5938 u55 55) u119 119),Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z7409,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3577⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3864,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5198,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u48 Z2041 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z7588,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z497 74),Z4267,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1511 89),Z5394,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2227,Z6892,Z2227,Z2227⟩,⟨(R Z3152 u117 117),(R (R Z7799 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4615,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5742,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2378 112),Z7106,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3393⟩,⟨⟨(R u85 Z1070 85),Z4854,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u68 Z1859 68),(R Z6084 u118 118),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2557 113),Z7451,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩⟩,⟨⟨⟨Z258,Z3882,Z258,Z258⟩,⟨Z1360,Z5242,Z1360,Z1360⟩,⟨Z2083,Z6576,Z2083,Z2083⟩,⟨Z2998,(R (R (R Z7623 u55 55) u118 118) u119 119),Z2998,Z2998⟩⟩,⟨⟨Z565,Z4349,Z565,Z565⟩,⟨(R u96 Z1549 96),Z5529,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),Z6968,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3190,(R Z7826 u118 118),Z3190,Z3190⟩⟩,⟨⟨Z924,Z4676,Z924,Z924⟩,⟨(R Z1735 u50 50),Z5787,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2410 48),Z7145,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3446⟩,⟨⟨(R u85 Z1129 85),Z4932,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1899,Z6134,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),Z7471,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3680⟩⟩,⟨⟨⟨Z300,Z4033,Z300,Z300⟩,⟨(R u32 Z1425 32),Z5272,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2150,(R (R Z6614 u55 55) u119 119),Z2150,Z2150⟩,⟨Z3044,Z7745,Z3044,Z3044⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4415,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),Z5585,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,Z7014,Z2313,Z2313⟩,(R Z3262 u119 119)⟩,⟨⟨Z979,Z4721,Z979,Z979⟩,⟨(R (R Z1788 u3 3) u51 51),Z5849,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2467 48),(R Z7164 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3505⟩,⟨⟨Z1201,Z5066,Z1201,Z1201⟩,⟨Z1959,Z6295,Z1959,Z1959⟩,⟨Z2742,Z7488,Z2742,Z2742⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u89 Z1281 89),Z5147,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2014,Z6351,Z2014,Z2014⟩,⟨(R u113 Z2924 113),(R (R Z7542 u55 55) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z352 u69 69),Z4221,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5337,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u74 Z2182 74),(R Z6680 u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3105,Z7780,Z3105,Z3105⟩⟩,⟨⟨Z739,Z4569,Z739,Z739⟩,⟨(R u96 Z1646 96),Z5704,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2348,Z7085,Z2348,Z2348⟩,Z3328⟩,⟨⟨Z1019,Z4782,Z1019,Z1019⟩,⟨Z1839,Z6046,Z1839,Z1839⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7415,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3869,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5211,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u48 Z2048 48),Z6535,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7593 u55 55) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4293,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1521 32),Z5413,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2237 u75 75),Z6937,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3157 u117 117),(R Z7803 u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4625,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5746,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2388 112),Z7131,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3424⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4878,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1873,Z6094,Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z7455,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3651⟩⟩,⟨⟨⟨Z267,Z3894,Z267,Z267⟩,⟨(R Z1382 u25 25),Z5255,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R Z6586 u55 55) u119 119),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3009,(R (R Z7628 u55 55) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z618,Z4359,Z618,Z618⟩,⟨(R u96 Z1559 96),Z5547,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),Z6994,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3208 u118 118),(R Z7836 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4695,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1750,Z5815,Z1750,Z1750⟩,⟨(R u112 Z2430 112),Z7149,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3454⟩,⟨⟨Z1148,Z5028,Z1148,Z1148⟩,⟨(R (R Z1923 u69 69) u117 117),Z6148,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2672,(R (R Z7475 u55 55) u119 119),Z2672,Z2672⟩,Z3701⟩⟩,⟨⟨⟨Z310,Z4047,Z310,Z310⟩,⟨(R u32 Z1432 32),Z5286,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2159 u10 10),Z6632,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3048,(R (R Z7750 u55 55) u119 119),Z3048,Z3048⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4449,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z5624,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2327,(R (R Z7018 u55 55) u119 119),Z2327,Z2327⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z984 u81 81),Z4732,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1797,Z5857,Z1797,Z1797⟩,⟨(R u112 Z2473 112),(R (R Z7169 u55 55) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3514⟩,⟨⟨(R u32 Z1212 32),Z5070,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1972,Z6318,Z1972,Z1972⟩,⟨Z2749,Z7494,Z2749,Z2749⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5173,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2025,Z6374,Z2025,Z2025⟩,⟨(R u113 Z2933 113),Z7550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z378 u4 4),Z4237,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u85 Z1501 85),Z5360,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u11 Z2204 11),(R (R Z6696 u55 55) u119 119),(R u11 Z2204 11),(R u11 Z2204 11)⟩,⟨Z3115,(R (R Z7791 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨(R Z771 u75 75),Z4583,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1650 96),Z5720,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2359 48),(R Z7090 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3337⟩,⟨⟨Z1024,Z4820,Z1024,Z1024⟩,⟨Z1846,Z6051,Z1846,Z1846⟩,⟨(R u113 Z2512 113),(R (R Z7419 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1340 89),Z5225,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2064 112),Z6548,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,Z7598,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4307,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1531 32),Z5459,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2241 u75 75),Z6950,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3165,(R (R (R Z7808 u55 55) u118 118) u119 119),Z3165,Z3165⟩⟩,⟨⟨Z883,Z4635,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5765,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2402 48),Z7137,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3432⟩,⟨⟨Z1113,Z4900,Z1113,Z1113⟩,⟨Z1885,Z6114,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z7459,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3658⟩⟩,⟨⟨⟨Z289,Z3981,Z289,Z289⟩,⟨(R u89 Z1399 89),Z5261,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2133 u73 73),Z6596,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7736 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z628,Z4385,Z628,Z628⟩,⟨(R u32 Z1574 32),Z5562,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),Z7002,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3233 u55 55),(R Z7848 u118 118),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z941,Z4705,Z941,Z941⟩,⟨(R Z1760 u66 66),Z5826,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2434 112),(R Z7153 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3488⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z5053,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1934,(R (R Z6154 u55 55) u119 119),Z1934,Z1934⟩,⟨Z2676,(R (R (R Z7479 u55 55) u118 118) u119 119),Z2676,Z2676⟩,Z3708⟩⟩,⟨⟨⟨Z320,Z4135,Z320,Z320⟩,⟨(R u96 Z1446 96),Z5293,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2166 74),Z6646,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3052,(R (R Z7764 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R Z692 u10 10),Z4475,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1606 96),Z5669,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2335,Z7068,Z2335,Z2335⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z989,Z4763,Z989,Z989⟩,⟨Z1809,Z5862,Z1809,Z1809⟩,⟨(R u112 Z2477 112),Z7398,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3538⟩,⟨⟨(R u32 Z1219 32),Z5097,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1976 u118 118),Z6328,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2756 u50 50),Z7499,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1236 96),Z5137,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1995,Z6340,Z1995,Z1995⟩,⟨(R Z2865 u55 55),Z7529,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z343,Z4181,Z343,Z343⟩,⟨(R u96 Z1457 96),Z5305,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2171 74),(R (R Z6660 u55 55) u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3080,(R (R Z7772 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨(R u74 Z703 74),Z4511,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1630 32),Z5684,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2341,Z7076,Z2341,Z2341⟩,Z3320⟩,⟨⟨Z1011,Z4773,Z1011,Z1011⟩,⟨Z1814,Z5872,Z1814,Z1814⟩,⟨(R u112 Z2482 112),(R Z7406 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3861,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1322,Z5186,Z1322,Z1322⟩,⟨(R u48 Z2035 48),Z6392,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R (R Z7562 u55 55) u119 119),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z391 68),Z4247,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u85 Z1507 85),Z5381,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2218,Z6886,Z2218,Z2218⟩,⟨(R Z3131 u57 57),Z7796,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z777,Z4607,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5738,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2375 112),(R Z7102 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3385⟩,⟨⟨(R u68 Z1031 68),Z4843,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1856,Z6076,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7447,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3879,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u74 Z1349 74),Z5233,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2073 112),Z6570,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2995,(R (R Z7614 u55 55) u119 119),Z2995,Z2995⟩⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z4337,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u96 Z1546 96),Z5513,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z6965,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R (R Z7819 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R Z908 u50 50),Z4667,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨Z1727,Z5778,Z1727,Z1727⟩,⟨(R u48 Z2407 48),Z7142,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3439⟩,⟨⟨(R u85 Z1124 85),Z4916,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1894,Z6119,Z1894,Z1894⟩,⟨Z2647,Z7468,Z2647,Z2647⟩,Z3668⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4017,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1418 32),Z5266,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2141,Z6608,Z2141,Z2141⟩,⟨Z3041,Z7741,Z3041,Z3041⟩⟩,⟨⟨(R Z643 u9 9),Z4403,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1579 32),Z5574,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,Z7007,Z2295,Z2295⟩,(R Z3259 u119 119)⟩,⟨⟨Z969,Z4717,Z969,Z969⟩,⟨Z1770,Z5834,Z1770,Z1770⟩,⟨(R u48 Z2461 48),(R Z7158 u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3496⟩,⟨⟨(R u85 Z1186 85),Z5061,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R u49 Z2686 49),(R (R Z7485 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3829,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R u96 Z1244 96),Z5144,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2004,Z6347,Z2004,Z2004⟩,⟨(R (R Z2890 u118 118) u119 119),Z7536,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨(R Z348 u69 69),Z4205,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1482,Z5330,Z1482,Z1482⟩,⟨(R u74 Z2178 74),Z6672,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3101,Z7776,Z3101,Z3101⟩⟩,⟨⟨(R u11 Z735 11),Z4539,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨(R u96 Z1643 96),Z5694,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2345,Z7080,Z2345,Z2345⟩,Z3325⟩,⟨⟨Z1016,Z4779,Z1016,Z1016⟩,⟨Z1819,Z6030,Z1819,Z1819⟩,⟨(R u112 Z2487 112),Z7410,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3865,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5203,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u48 Z2044 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2965,Z7589,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z498 74),Z4275,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1512 85),Z5404,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2229,Z6894,Z2229,Z2229⟩,⟨(R Z3153 u117 117),Z7800,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4617,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1659,Z5743,Z1659,Z1659⟩,⟨(R u112 Z2385 112),Z7128,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3394⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4860,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u68 Z1860 68),(R (R Z6086 u55 55) u119 119),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2558 113),Z7452,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩⟩,⟨⟨⟨Z261,Z3884,Z261,Z261⟩,⟨Z1369,Z5247,Z1369,Z1369⟩,⟨(R Z2105 u9 9),Z6580,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2999,(R Z7624 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4352,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1556 96),Z5531,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),Z6970,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3205 u118 118),(R (R Z7827 u55 55) u119 119),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z927,Z4681,Z927,Z927⟩,⟨(R Z1736 u50 50),Z5788,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2411 48),Z7146,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3447⟩,⟨⟨Z1133,Z5001,Z1133,Z1133⟩,⟨(R Z1919 u69 69),Z6138,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2664,Z7472,Z2664,Z2664⟩,Z3686⟩⟩,⟨⟨⟨Z303,Z4035,Z303,Z303⟩,⟨(R u32 Z1426 32),Z5279,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2153,(R (R Z6616 u55 55) u119 119),Z2153,Z2153⟩,⟨Z3045,Z7746,Z3045,Z3045⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4419,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1599 96),Z5586,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,Z7015,Z2314,Z2314⟩,Z3264⟩,⟨⟨Z980,Z4723,Z980,Z980⟩,⟨(R (R Z1789 u3 3) u51 51),Z5854,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2469 48),(R Z7166 u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3506⟩,⟨⟨(R u32 Z1206 32),Z5067,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨Z2743,Z7491,Z2743,Z2743⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3842,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u89 Z1287 89),Z5152,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2016,Z6362,Z2016,Z2016⟩,⟨(R u113 Z2927 113),Z7545,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z353,Z4229,Z353,Z353⟩,⟨(R u89 Z1498 89),Z5348,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2183,(R Z6682 u118 118),Z2183,Z2183⟩,⟨Z3107,Z7781,Z3107,Z3107⟩⟩,⟨⟨(R u11 Z741 11),Z4572,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R u96 Z1647 96),Z5706,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2349 48),Z7086,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3331⟩,⟨⟨(R u68 Z1021 68),Z4783,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1841 u4 4),Z6048,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u113 Z2506 113),Z7416,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3870,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨(R u89 Z1337 89),Z5213,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2050 48),Z6537,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2978,Z7594,Z2978,Z2978⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4296,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1522 32),Z5414,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2238 u75 75),Z6939,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3158,(R (R Z7804 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4629,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5749,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2389 112),(R Z7132 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3427⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4879,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1879,Z6098,Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R Z7456 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3652⟩⟩,⟨⟨⟨Z272,Z3902,Z272,Z272⟩,⟨(R u89 Z1388 89),Z5257,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2110,(R (R Z6588 u55 55) u119 119),Z2110,Z2110⟩,⟨Z3018,(R (R Z7629 u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨Z620,Z4361,Z620,Z620⟩,⟨(R u96 Z1560 96),Z5548,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),(R (R Z6997 u55 55) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3210 u118 118),(R (R Z7839 u55 55) u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4697,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1752,Z5816,Z1752,Z1752⟩,⟨(R u112 Z2431 112),Z7150,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3455⟩,⟨⟨Z1154,Z5030,Z1154,Z1154⟩,⟨Z1924,(R Z6149 u118 118),Z1924,Z1924⟩,⟨Z2673,Z7476,Z2673,Z2673⟩,Z3703⟩⟩,⟨⟨⟨Z314,Z4067,Z314,Z314⟩,⟨(R u96 Z1440 96),Z5287,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2162 u10 10),(R (R Z6638 u55 55) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3049,Z7753,Z3049,Z3049⟩⟩,⟨⟨Z671,Z4452,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5649,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2329,Z7021,Z2329,Z2329⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z985 u81 81),Z4745,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1798,Z5859,Z1798,Z1798⟩,⟨(R u112 Z2474 112),Z7170,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3515⟩,⟨⟨(R u32 Z1215 32),Z5071,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1973 u118 118),Z6320,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2750,(R Z7496 u118 118),Z2750,Z2750⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5178,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R Z2027 u119 119),(R Z6382 u118 118),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7551,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z379 u4 4),Z4239,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5362,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u11 Z2205 11),(R (R Z6698 u55 55) u119 119),(R u11 Z2205 11),(R u11 Z2205 11)⟩,⟨Z3121,(R (R Z7792 u55 55) u119 119),Z3121,Z3121⟩⟩,⟨⟨(R Z772 u75 75),Z4587,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1651 96),Z5724,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2360 48),(R (R Z7091 u55 55) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3339⟩,⟨⟨(R u68 Z1025 68),Z4821,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z7422,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5229,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u112 Z2065 112),(R Z6552 u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2989,(R (R Z7601 u55 55) u119 119),Z2989,Z2989⟩⟩,⟨⟨(R u11 Z518 11),Z4311,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1532 32),Z5480,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6951,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3166,(R (R Z7812 u55 55) u119 119),Z3166,Z3166⟩⟩,⟨⟨Z894,Z4641,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5774,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2403 48),Z7138,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3433⟩,⟨⟨Z1114,Z4903,Z1114,Z1114⟩,⟨Z1886,Z6115,Z1886,Z1886⟩,⟨(R Z2626 u119 119),Z7460,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3660⟩⟩,⟨⟨⟨Z293,Z3989,Z293,Z293⟩,⟨(R u89 Z1401 89),Z5262,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2134 u73 73),Z6598,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3031,(R (R Z7737 u55 55) u119 119),Z3031,Z3031⟩⟩,⟨⟨Z633,Z4389,Z633,Z633⟩,⟨(R u32 Z1575 32),Z5563,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),Z7003,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,(R (R Z7851 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4707,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1761 u66 66),Z5827,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2435 112),(R (R Z7154 u55 55) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3489⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z5056,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨Z1941,(R (R Z6155 u55 55) u119 119),Z1941,Z1941⟩,⟨Z2677,(R Z7481 u118 118),Z2677,Z2677⟩,Z3710⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4148,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1450 96),Z5298,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2167,Z6648,Z2167,Z2167⟩,⟨Z3054,(R (R Z7765 u55 55) u119 119),Z3054,Z3054⟩⟩,⟨⟨(R Z694 u10 10),Z4489,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1607 96),Z5671,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2336,Z7069,Z2336,Z2336⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z990,Z4769,Z990,Z990⟩,⟨Z1810,Z5865,Z1810,Z1810⟩,⟨(R u112 Z2478 112),Z7401,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3539⟩,⟨⟨(R u32 Z1221 32),Z5122,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,(R Z6330 u118 118),Z1977,Z1977⟩,⟨(R Z2757 u50 50),Z7500,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25773 ok25773)
