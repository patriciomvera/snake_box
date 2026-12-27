import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s20038 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7600770210677578252312) (lf 548875) (lf 548875)) (node (lf 163831125213194) (lf 141298385240102) (lf 163831125213194) (lf 163831125213194)) (lf 119311441748119) (lf 3490065)) (node (node (lf 25840603766799) (lf 9371927861033094037534) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819292327) (lf 9396240396) (lf 12819292327) (lf 12819292327)) (lf 14832803997) (lf 3375437)) (node (node (lf 117658348617879) (lf 8043744285419708792884) (lf 117658348617879) (lf 117658348617879)) (node (lf 96718788214909369626001440) (lf 11140972582) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1974445) (lf 3342715)) (node (node (lf 105014031999119) (lf 725157614459142152) (lf 105014031999119) (lf 105014031999119)) (lf 1679501) (lf 9445854497302812229816) (lf 1144006672785104936))) (node (node (node (lf 1188989885655154697) (lf 9150548914451132366872) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7449600047) (lf 2105454) (lf 7449600047) (lf 7449600047)) (lf 1777753) (lf 3162395)) (node (node (lf 113810124955787) (lf 9371846801737359360040) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416639145) (lf 10066509844) (lf 12416639145) (lf 12416639145)) (lf 17114587355) (lf 3440987)) (node (node (lf 50029859676187) (lf 8855364999165921312826) (lf 50029859676187) (lf 50029859676187)) (node (lf 581699) (lf 15570157672) (lf 581699) (lf 581699)) (lf 13577380161132323012656) (lf 954842291477438480)) (node (node (lf 1351717) (lf 141296639574028) (lf 1351717) (lf 1351717)) (lf 7583965263) (lf 16980549821) (lf 1117009263874179139))) (node (node (node (lf 1006739467) (lf 9371783744745506291740) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 78074452492296) (lf 7583703081) (lf 7583703081)) (lf 16711885013) (lf 3162407)) (node (node (lf 82209907429036952849072140) (lf 9371783753541599313964) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107765) (lf 108861718052886) (lf 8389107765) (lf 8389107765)) (lf 2105567) (lf 3342691)) (node (node (lf 981886983952621706) (lf 9298140907827865796680) (lf 981886983952621706) (lf 981886983952621706)) (lf 118211393167559) (lf 138555110105268) (lf 927825091357073432)) (node (node (lf 100067236446375) (lf 1157552657113350158) (lf 100067236446375) (lf 100067236446375)) (lf 16174948497) (lf 2105593) (lf 7895891089861657165840))) (node (node (node (lf 95117487743115) (lf 9371729702649489375262) (lf 95117487743115) (lf 95117487743115)) (node (lf 1523894) (lf 1044909888528777224) (lf 1523894) (lf 1523894)) (lf 1810525) (lf 3375425)) (node (node (lf 46732801187861) (lf 9371846805035894243374) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 127553684439066) (lf 4228309023) (lf 4228309023)) (lf 62129453998121) (lf 3342709)) (node (node (lf 1302559) (lf 9372081013107238862932) (lf 1302559) (lf 1302559)) (lf 128106595147913) (lf 1144050661371592886) (lf 1116978477548462108)) (node (node (lf 101716168335497) (lf 10805755926) (lf 101716168335497) (lf 101716168335497)) (lf 14832804051) (lf 3547567) (lf 9371864802941729341456)))) (node (node (node (node (lf 9463472261) (lf 7527046284777389129752) (lf 9463472261) (lf 9463472261)) (node (lf 11068316686594672459788) (lf 17248600134) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 135804653068499) (lf 3277077)) (node (node (lf 43432789794827) (lf 6715398561528040243240) (lf 43432789794827) (lf 43432789794827)) (node (lf 16577388711) (lf 82472901722126) (lf 16577388711) (lf 16577388711)) (lf 1826911) (lf 3490125)) (node (node (lf 13745439023113) (lf 8043618185729653817398) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564833) (lf 1044926380397887526) (lf 1564833) (lf 1564833)) (lf 16980517069) (lf 3473789)) (node (node (lf 8191210140627843104918) (lf 10805641224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12322848423588720590862) (lf 69827377979451) (lf 1144013269854871604))) (node (node (node (lf 110511187370117) (lf 9372080980121890029592) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015105872015) (lf 1319034) (lf 105015105872015) (lf 105015105872015)) (lf 5973385289) (lf 3391773)) (node (node (lf 927828394321764490) (lf 9150566937645734903848) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416622745) (lf 14093533204) (lf 12416622745) (lf 12416622745)) (lf 14967038111) (lf 3375457)) (node (node (lf 50029859659787) (lf 9150566947541339553850) (lf 50029859659787) (lf 50029859659787)) (node (lf 14295834757) (lf 16509747310) (lf 14295834757) (lf 14295834757)) (lf 1153054011328954544) (lf 1116971880478695440)) (node (node (lf 99517413531813) (lf 1157516373094875148) (lf 99517413531813) (lf 99517413531813)) (lf 7583965257) (lf 115457138711704186634616894) (lf 1117024657037197379))) (node (node (node (lf 221195) (lf 8855419025868775440412) (lf 221195) (lf 221195)) (node (lf 11879702673) (lf 91268592222216) (lf 11879702673) (lf 11879702673)) (lf 16711884953) (lf 3309863)) (node (node (lf 97316511015053) (lf 9371927868729675431980) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685107381) (lf 134150485868566) (lf 12685107381) (lf 12685107381)) (lf 2105565) (lf 3211631)) (node (node (lf 33537051025421) (lf 9372081006510169096264) (lf 33537051025421) (lf 33537051025421)) (lf 14362984647) (lf 66528440148023) (lf 1116976278525206552)) (node (node (lf 1384489) (lf 141297310679060) (lf 1384489) (lf 1384489)) (lf 1522266157846519874) (lf 3219847) (lf 8043492064049366286352))) (node (node (node (lf 95118293082253) (lf 8043600158137004769310) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443187381) (lf 82472767504396) (lf 16443187381) (lf 16443187381)) (lf 6241820749) (lf 3506497)) (node (node (lf 1237015) (lf 9150512897748741242926) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 10335764506) (lf 12819325103) (lf 12819325103)) (lf 1621361843598065704) (lf 3277175)) (node (node (lf 34636696870927) (lf 9298239996915272777818) (lf 34636696870927) (lf 34636696870927)) (lf 14564270217) (lf 66528440393817) (lf 1080950779504255006)) (node (node (lf 128104447385737) (lf 17248239642) (lf 128104447385737) (lf 128104447385737)) (lf 1098999269854716114) (lf 3227913) (lf 9372080975723843518480)))) (node (node (node (node (lf 1155205) (lf 7600842268271616311320) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 1107994370789785670) (lf 103915460010125) (lf 103915460010125)) (lf 135804116164759) (lf 3277079)) (node (node (lf 9961593105863934074890) (lf 9150368779262130241576) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825655833) (lf 108861181181966) (lf 3825655833) (lf 3825655833)) (lf 6376087583) (lf 3277139)) (node (node (lf 84628054252200188107194376) (lf 9371900852629469298742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 134153707094086) (lf 2105533) (lf 2105533)) (lf 138554572898476) (lf 3383707)) (node (node (lf 270367) (lf 88519813742600) (lf 270367) (lf 270367)) (lf 999913480378695822) (lf 1702429936633724986) (lf 1117002666804314179))) (node (node (node (lf 110512261177481) (lf 9371657643955939688476) (lf 110512261177481) (lf 110512261177481)) (node (lf 104465417232526) (lf 141302814326888) (lf 104465417232526) (lf 104465417232526)) (lf 5973286937) (lf 3408159)) (node (node (lf 1187857) (lf 9372026945722454507560) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 16509747220) (lf 16711622809) (lf 16711622809)) (lf 778333) (lf 3490145)) (node (node (lf 102815008776331) (lf 9372026955618059157562) (lf 102815008776331) (lf 102815008776331)) (node (lf 13691846788) (lf 1044950570459005010) (lf 13691846788) (lf 13691846788)) (lf 66528305913909) (lf 711652308504789016)) (node (node (lf 94569275629700) (lf 1157552656979132428) (lf 94569275629700) (lf 94569275629700)) (lf 14027448521) (lf 140754602934462) (lf 5829855753602429288464))) (node (node (node (lf 84671925944459) (lf 9372026939125384740892) (lf 84671925944459) (lf 84671925944459)) (node (lf 16174686381) (lf 127552476479496) (lf 16174686381) (lf 16174686381)) (lf 12765570287955625000986) (lf 3162411)) (node (node (lf 114908697043081) (lf 9371756733043346669614) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058221) (lf 9076843001849941131286) (lf 12685058221) (lf 12685058221)) (lf 1777825) (lf 3457393)) (node (node (lf 85837127663781805736280084) (lf 9372026965513663807564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 99135754527527676485877768) (lf 1684415537855774774) (lf 774704902311346204)) (node (node (lf 57727112224777) (lf 1318932) (lf 57727112224777) (lf 57727112224777)) (lf 14631469267) (lf 3293443) (lf 9371720687753653223440))) (node (node (node (lf 112711552835717) (lf 8043699237328807100446) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460773) (lf 91268860657676) (lf 134702859460773) (lf 134702859460773)) (lf 6241755165) (lf 3293511)) (node (node (lf 1252047977422454807) (lf 9150666020136072118318) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819292319) (lf 115459727441956) (lf 12819292319) (lf 12819292319)) (lf 136904835670185) (lf 3449251)) (node (node (lf 52228882882575) (lf 9372063014101892137072) (lf 52228882882575) (lf 52228882882575)) (lf 182525104881741) (lf 113643749955258445950812216) (lf 783718698635870248)) (node (node (lf 8560118005452542083208) (lf 11007172644) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 65426781003847) (lf 3195149) (lf 7526974227183351070744)))) (node (node (node (node (lf 40133852274697) (lf 7896134288639582126104) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 17248698450) (lf 846773498580074636) (lf 846773498580074636)) (lf 9076798002144061571270) (lf 3424537)) (node (node (lf 96217938927759) (lf 9297996775047603634216) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825541145) (lf 134149948997646) (lf 3825541145) (lf 3825541145)) (lf 6375989279) (lf 3359063)) (node (node (lf 7969822190145161576584) (lf 9372080996614564446262) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1450145) (lf 14093762642) (lf 1450145) (lf 1450145)) (lf 69826438094895) (lf 756683906732064784)) (node (node (lf 1319071) (lf 1157560353292206088) (lf 1319071) (lf 1319071)) (lf 122059683840142) (lf 114852675792889672658288700) (lf 1144026463994478659))) (node (node (node (lf 900812294115631236) (lf 9371729701549977747484) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7583703087) (lf 141303619731572) (lf 7583703087) (lf 7583703087)) (lf 14564384969) (lf 3227941)) (node (node (lf 26939175854089) (lf 8855220876281263800364) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107355) (lf 127551536955412) (lf 12685107355) (lf 12685107355)) (lf 106390194915959185433296928) (lf 3195235)) (node (node (lf 837756402579759242) (lf 9150512912042392404040) (lf 837756402579759242) (lf 837756402579759242)) (lf 47834058006599) (lf 139104933028021) (lf 810731500307120152)) (node (node (lf 161631296618535) (lf 891801246435426318) (lf 161631296618535) (lf 161631296618535)) (lf 16174948557) (lf 1056889) (lf 7379382255796850196496))) (node (node (node (lf 42334217707533) (lf 8043555122140730982430) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550856885) (lf 9127804936) (lf 12550856885) (lf 12550856885)) (lf 122060556427474) (lf 3309867)) (node (node (lf 7674638256168252833928) (lf 9371783754641110941742) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091037) (lf 90170288537626) (lf 16980091037) (lf 16980091037)) (lf 2900034) (lf 3178869)) (node (node (lf 990879889489084556) (lf 9372026966613175435342) (lf 990879889489084556) (lf 990879889489084556)) (lf 15638012103) (lf 140204310192311) (lf 918820090991370268)) (node (node (lf 92919941079177) (lf 141303619682324) (lf 92919941079177) (lf 92919941079177)) (lf 12544308438262711230546) (lf 3416479) (lf 9371765723749927010320))) (node (node (node (lf 7527046286980976582794) (lf 8043744273325080887326) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416639143) (lf 127552744914956) (lf 12416639143) (lf 12416639143)) (lf 16980353243) (lf 3424585)) (node (node (lf 118208171548823) (lf 9372080992216517935150) (lf 118208171548823) (lf 118208171548823)) (node (lf 17114325151) (lf 135250937036836) (lf 17114325151) (lf 17114325151)) (lf 136355079848104) (lf 3187075)) (node (node (lf 86441664369572614550798350) (lf 141302814277665) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1712333) (lf 136905775456473) (lf 963862685005930536)) (node (node (lf 3154485259) (lf 141298251022372) (lf 3154485259) (lf 3154485259)) (lf 65426780905495) (lf 3244303) (lf 9297861658262689251352))))) (node (node (node (node (node (lf 17314627594) (lf 7895918115857467949080) (lf 17314627594) (lf 17314627594)) (node (lf 163831125229578) (lf 13288128545) (lf 163831125229578) (lf 163831125229578)) (lf 135804250415303) (lf 3522833)) (node (node (lf 43432789811215) (lf 9372026940224896368670) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819292311) (lf 945832894944395276) (lf 12819292311) (lf 12819292311)) (lf 16980353229) (lf 3391821)) (node (node (lf 117659959230615) (lf 9372026952319524274228) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564861) (lf 134151559610406) (lf 1564861) (lf 1564861)) (lf 2072781) (lf 3375485)) (node (node (lf 122606218043535) (lf 141296371138568) (lf 122606218043535) (lf 122606218043535)) (lf 1695823) (lf 9445854497302006923448) (lf 918828887084392492))) (node (node (node (lf 1188989886728896521) (lf 9298122867041077215256) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7449468943) (lf 17248977012) (lf 7449468943) (lf 7449468943)) (lf 5973401685) (lf 3277083)) (node (node (lf 113811198697611) (lf 9371864816135868874792) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639129) (lf 10334978068) (lf 12416639129) (lf 12416639129)) (lf 14967070879) (lf 3473755)) (node (node (lf 50029725442059) (lf 9371873833230728282170) (lf 50029725442059) (lf 50029725442059)) (node (lf 680003) (lf 134155988795496) (lf 680003) (lf 680003)) (lf 111225898279995991730552880) (lf 963849490866397200)) (node (node (lf 160531650773029) (lf 1157507577001721868) (lf 160531650773029) (lf 160531650773029)) (lf 5436465169) (lf 1153060609204125884) (lf 1144030862041055299))) (node (node (node (lf 106507) (lf 8043699236229295472668) (lf 106507) (lf 106507)) (node (lf 7583703057) (lf 7748272096877392019464) (lf 7583703057) (lf 7583703057)) (lf 14564368537) (lf 3211559)) (node (node (lf 82209907429036952849072136) (lf 8855364991469339918380) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094009373) (lf 115458787917846) (lf 4094009373) (lf 4094009373)) (lf 1826977) (lf 3211625)) (node (node (lf 1286173) (lf 9371927884122838220872) (lf 1286173) (lf 1286173)) (lf 117661570236615) (lf 138554908508340) (lf 954846689523949592)) (node (node (lf 11678318759) (lf 141296774529038) (lf 11678318759) (lf 11678318759)) (lf 1728595) (lf 2105585) (lf 8043465042451602014224))) (node (node (node (lf 112709673787531) (lf 8043591150937750011934) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 78074720927756) (lf 1482805) (lf 1482805)) (lf 6241869909) (lf 3408193)) (node (node (lf 1243039678521868309) (lf 9371864819434403758126) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4228243487) (lf 10335666202) (lf 4228243487) (lf 4228243487)) (lf 66527500509225) (lf 3162487)) (node (node (lf 17044242358287) (lf 9372026971011221946454) (lf 17044242358287) (lf 17044242358287)) (lf 15638077641) (lf 139654554370230) (lf 1134992876326379548)) (node (node (lf 128104447402121) (lf 1157552657650221078) (lf 128104447402121) (lf 128104447402121)) (lf 16443416787) (lf 3383707) (lf 8043744265628499492880)))) (node (node (node (node (lf 11074084997) (lf 7822194189957278826520) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 945864784204152902) (lf 97318390243469) (lf 97318390243469)) (lf 122609976631447) (lf 3293461)) (node (node (lf 43433863536651) (lf 7379481348182792060968) (lf 43433863536651) (lf 43433863536651)) (node (lf 16577388695) (lf 84671925010446) (lf 16577388695) (lf 16577388695)) (lf 6376087639) (lf 3359055)) (node (node (lf 48929945329673) (lf 9371846809433940754486) (lf 48929945329673) (lf 48929945329673)) (node (lf 2105535) (lf 115462009143366) (lf 2105535) (lf 2105535)) (lf 16980517037) (lf 3506557)) (node (node (lf 8191210140627843104910) (lf 17248092168) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 114912858267791) (lf 68727731871803) (lf 1116992771199623222))) (node (node (node (lf 110512261111941) (lf 6346391615862070296604) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780697969049742) (lf 2105466) (lf 855780697969049742) (lf 855780697969049742)) (lf 8120901717) (lf 3473693)) (node (node (lf 927837190414786698) (lf 9298140890235679752232) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622837) (lf 15570108436) (lf 16711622837) (lf 16711622837)) (lf 17114587343) (lf 3408225)) (node (node (lf 50031738740763) (lf 9298140900131284402234) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295867525) (lf 135256305746036) (lf 14295867525) (lf 14295867525)) (lf 2007157) (lf 1134986279256612880)) (node (node (lf 95119098552453) (lf 10805673996) (lf 95119098552453) (lf 95119098552453)) (lf 5436416017) (lf 140754603131102) (lf 1144046255204073539))) (node (node (node (lf 9597722763) (lf 9150566931048665137180) (lf 9597722763) (lf 9597722763)) (node (lf 16174686383) (lf 747672312316477448) (lf 16174686383) (lf 16174686383)) (lf 1794139) (lf 3326247)) (node (node (lf 114908697059469) (lf 9372026947921477763116) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685107373) (lf 135249997512726) (lf 12685107373) (lf 12685107373)) (lf 1810593) (lf 3244399)) (node (node (lf 51129237069837) (lf 9371873843126332932172) (lf 51129237069837) (lf 51129237069837)) (lf 1646665) (lf 1684415537923154006) (lf 1134990677303123992)) (node (node (lf 22542605918217) (lf 141297579147284) (lf 22542605918217) (lf 22542605918217)) (lf 120410953392339) (lf 3227907) (lf 9371657637358869921808))) (node (node (node (lf 112711552868493) (lf 8043618172535514284062) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685058213) (lf 675616917301673996) (lf 12685058213) (lf 12685058213)) (lf 8389369941) (lf 3522881)) (node (node (lf 30238650343447) (lf 9298086850338686091310) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 1044919783328120858) (lf 12819325087) (lf 12819325087)) (lf 136905372803273) (lf 3309943)) (node (node (lf 52228882915343) (lf 9372026973210245202010) (lf 52228882915343) (lf 52228882915343)) (lf 15638012041) (lf 66528306077785) (lf 1116979577060089886)) (node (node (lf 128105521160329) (lf 1157552657918656538) (lf 128105521160329) (lf 128105521160329)) (lf 1761367) (lf 3293449) (lf 5829873772398985314328)))) (node (node (node (node (lf 1351813) (lf 7896017195049270280216) (lf 1351813) (lf 1351813)) (node (lf 12684992677) (lf 14093533217) (lf 12684992677) (lf 12684992677)) (lf 135804653068487) (lf 3293463)) (node (node (lf 87420906365067) (lf 9371729708147047514152) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639543) (lf 115458251046926) (lf 8120639543) (lf 8120639543)) (lf 6376054863) (lf 3293523)) (node (node (lf 828750302635278472) (lf 8043744286519220420662) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1515697) (lf 135253218738246) (lf 1515697) (lf 1515697)) (lf 69826572574799) (lf 3539327)) (node (node (lf 270365) (lf 1098966828892192776) (lf 270365) (lf 270365)) (lf 114363102445710) (lf 2072701) (lf 981896874993221699))) (node (node (node (lf 110512261243017) (lf 8043537106642709839900) (lf 110512261243017) (lf 110512261243017)) (node (lf 855780697969049742) (lf 1157559260223012968) (lf 855780697969049742) (lf 855780697969049742)) (lf 8120901657) (lf 3522847)) (node (node (lf 9346855575561) (lf 9372062974519473537064) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 999444) (lf 1531963) (lf 1531963)) (lf 778329) (lf 3514795)) (node (node (lf 120407194820747) (lf 9298276008120105762874) (lf 120407194820747) (lf 120407194820747)) (node (lf 14228717700) (lf 127551537004648) (lf 14228717700) (lf 14228717700)) (lf 1675405039931916340) (lf 756688304778575896)) (node (node (lf 98967322140804) (lf 1157559254048997388) (lf 98967322140804) (lf 98967322140804)) (lf 16174948559) (lf 2105473) (lf 6346364587667236257808))) (node (node (node (lf 1155085) (lf 9372080982320913285148) (lf 1155085) (lf 1155085)) (node (lf 11879653521) (lf 9127706632) (lf 11879653521) (lf 11879653521)) (lf 104576584825608357357961242) (lf 3195179)) (node (node (lf 7674566190327676371080) (lf 7600878309163263246382) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058205) (lf 1044917585110171670) (lf 12685058205) (lf 12685058205)) (lf 2105553) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 9372062994310682837068) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12101532535098593320968) (lf 140204444672215) (lf 783712101566103580)) (node (node (lf 89464347826477860678565896) (lf 2105364) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14631485651) (lf 3318163) (lf 8855220860888101011472))) (node (node (node (lf 6346382602072256233604) (lf 8043708244528061857822) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1098981675520925860) (lf 108861046964236) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8389369885) (lf 3342663)) (node (node (lf 1252047979033067543) (lf 9298239972726016966702) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325175) (lf 127554355527716) (lf 17114325175) (lf 17114325175)) (lf 136355549880520) (lf 3473785)) (node (node (lf 86440483642843358226989070) (lf 9372081028500401651824) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 1495245659191222284) (lf 113643749955258445145505848) (lf 900812289283219496)) (node (node (lf 8560118009301034123400) (lf 17248321572) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834326425623) (lf 3244301) (lf 7822122132363240767512)))) (node (node (node (node (lf 40134926016521) (lf 8043708241229526974488) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 15570575464) (lf 1433647) (lf 1433647)) (lf 8191327264458147414166) (lf 3473689)) (node (node (lf 113810124972175) (lf 9371783751342576058408) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639529) (lf 135249460641806) (lf 8120639529) (lf 8120639529)) (lf 8523603999) (lf 3211609)) (node (node (lf 972878685320454280) (lf 8043681238323460374586) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105521) (lf 134154512400466) (lf 2105521) (lf 2105521)) (lf 1648386740367253550) (lf 774698305241579536)) (node (node (lf 1319069) (lf 88519813840904) (lf 1319069) (lf 1319069)) (lf 1712209) (lf 14020102025499227422780) (lf 1080977167783411779))) (node (node (node (lf 900812294652502148) (lf 6863008536317934354460) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288702993) (lf 135250735743094) (lf 3288702993) (lf 3288702993)) (lf 16711885015) (lf 3260709)) (node (node (lf 44531361898505) (lf 9371729710346070769708) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819325083) (lf 84672461881366) (lf 12819325083) (lf 12819325083)) (lf 1827037) (lf 3228003)) (node (node (lf 981871590655615114) (lf 9371873840927309676616) (lf 981871590655615114) (lf 981871590655615114)) (lf 1468216364308684866) (lf 136905641074869) (lf 837753098071392280)) (node (node (lf 161631833489447) (lf 10805690382) (lf 161631833489447) (lf 161631833489447)) (lf 14027432081) (lf 1056881) (lf 7526956208386795044880))) (node (node (node (lf 42334217805837) (lf 9371720695450234617886) (lf 42334217805837) (lf 42334217805837)) (node (lf 12483739828) (lf 945830695921139720) (lf 12483739828) (lf 12483739828)) (lf 999920078253867162) (lf 3326251)) (node (node (lf 29139004497941) (lf 7600959373956556062766) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341815) (lf 91269800181786) (lf 4228341815) (lf 4228341815)) (lf 1908841) (lf 3195253)) (node (node (lf 990895282853224602) (lf 9372081009808703979598) (lf 990895282853224602) (lf 990895282853224602)) (lf 13490512009) (lf 139654621749462) (lf 927827290380328988)) (node (node (lf 128104447402149) (lf 141303753916436) (lf 128104447402149) (lf 128104447402149)) (lf 12544200349672429731860) (lf 3449251) (lf 8043618164838932889616))) (node (node (node (lf 7527046286980775231620) (lf 8855419026968287068190) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639127) (lf 9396142092) (lf 12416639127) (lf 12416639127)) (lf 14832853149) (lf 3457353)) (node (node (lf 118209782161559) (lf 9371765743541136310324) (lf 118209782161559) (lf 118209782161559)) (node (lf 516145) (lf 108862791794726) (lf 516145) (lf 516145)) (lf 1117024664621220008) (lf 3219847)) (node (node (lf 86441664369572614550765582) (lf 134151224172660) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14027432077) (lf 136905775456441) (lf 981877083783847976)) (node (node (lf 1342104577880981514) (lf 11141390374) (lf 1342104577880981514) (lf 1342104577880981514)) (lf 103367511432038939215151174) (lf 3408145) (lf 9371648634557661675544))))) (node (node (node (node (node (lf 1138821) (lf 8043492068447412797464) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 13288874054) (lf 1417261) (lf 1417261)) (lf 119311441649815) (lf 3178773)) (node (node (lf 43433863553039) (lf 9372062969021915398174) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577454263) (lf 1107962482066833420) (lf 16577454263) (lf 16577454263)) (lf 14832738461) (lf 3440973)) (node (node (lf 117659959279767) (lf 9372062981116543303732) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564857) (lf 135251071254566) (lf 1564857) (lf 1564857)) (lf 2072749) (lf 3391869)) (node (node (lf 7010483411371519295630) (lf 1157516372826439688) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 61028197523471) (lf 9445854496202495295672) (lf 1116988373153112110))) (node (node (node (lf 1188989886728962057) (lf 9371909843336049639448) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 61026049777679) (lf 16510099574) (lf 61026049777679) (lf 61026049777679)) (lf 8120901719) (lf 3293467)) (node (node (lf 113811198828687) (lf 8855364989270316662824) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622839) (lf 11140382740) (lf 16711622839) (lf 16711622839)) (lf 14967038159) (lf 3539291)) (node (node (lf 50031738724379) (lf 8043735281518988918842) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295867593) (lf 135255500439656) (lf 14295867593) (lf 14295867593)) (lf 13577380161131920359472) (lf 981863889644314640)) (node (node (lf 160532187643941) (lf 738678858970333196) (lf 160532187643941) (lf 160532187643941)) (lf 7583965261) (lf 69827243729007) (lf 1117012562409111619))) (node (node (node (lf 1812062219) (lf 9371864809538799108124) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 84671522357256) (lf 11879702701) (lf 11879702701)) (lf 16711885001) (lf 3227943)) (node (node (lf 82209907429036952849055752) (lf 9371873825534146887724) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107757) (lf 127553416003606) (lf 8389107757) (lf 8389107757)) (lf 1810649) (lf 3309929)) (node (node (lf 15944730714125) (lf 9372026963314640552008) (lf 15944730714125) (lf 15944730714125)) (lf 13826064583) (lf 2023543) (lf 981868287690825752)) (node (node (lf 12215189671) (lf 1157559254183215118) (lf 12215189671) (lf 12215189671)) (lf 1522263958689046594) (lf 3162371) (lf 9371630615761105649680))) (node (node (node (lf 95118293049483) (lf 9371756724247253647390) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 8559928838321111941132) (lf 64324987297813) (lf 64324987297813)) (lf 6241869901) (lf 3440961)) (node (node (lf 1243039680132481045) (lf 8043708253324154880046) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8523341855) (lf 134150754304026) (lf 8523341855) (lf 8523341855)) (lf 1621361844068098120) (lf 3211639)) (node (node (lf 34636696870935) (lf 9372062999808240975958) (lf 34636696870935) (lf 34636696870935)) (lf 14027399305) (lf 2039929) (lf 1144000075715338268)) (node (node (lf 97318121808009) (lf 1157560354231730198) (lf 97318121808009) (lf 97318121808009)) (lf 16443449557) (lf 3178761) (lf 9372026932528314974224)))) (node (node (node (node (lf 1122437) (lf 8043555118842196099096) (lf 1122437) (lf 1122437)) (node (lf 11879686309) (lf 1157540566243360838) (lf 11879686309) (lf 11879686309)) (lf 135804116164807) (lf 3162391)) (node (node (lf 43433863667727) (lf 7600842277067709333544) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642742935) (lf 90169483231246) (lf 105015642742935) (lf 105015642742935)) (lf 6376087631) (lf 3457359)) (node (node (lf 84628054252200188107210772) (lf 9371864823832450269238) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 127556637229126) (lf 1548465) (lf 1548465)) (lf 16174915757) (lf 3539325)) (node (node (lf 8191210140627843072142) (lf 1157540562082611208) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 122609439662223) (lf 69827243499579) (lf 918844280247222339))) (node (node (node (lf 92919001391241) (lf 6862900449926877265948) (lf 92919001391241) (lf 92919001391241)) (node (lf 104465417232550) (lf 1157552661676752978) (lf 104465417232550) (lf 104465417232550)) (lf 5973385241) (lf 3490077)) (node (node (lf 927837191354318991) (lf 9371927866530652176424) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 901140) (lf 12416524441) (lf 12416524441)) (lf 14966972575) (lf 3440993)) (node (node (lf 50031738707979) (lf 9371927876426256826426) (lf 50031738707979) (lf 50031738707979)) (node (lf 14228750536) (lf 16509780086) (lf 14228750536) (lf 14228750536)) (lf 68727597867093) (lf 1143993478645571600)) (node (node (lf 99517413499013) (lf 17248124940) (lf 99517413499013) (lf 99517413499013)) (lf 7583965201) (lf 140754603131070) (lf 1144050653250650179))) (node (node (node (lf 10403029131) (lf 9298140883638609985564) (lf 10403029131) (lf 10403029131)) (node (lf 11879686313) (lf 108860778528776) (lf 11879686313) (lf 11879686313)) (lf 67626072694811) (lf 3424553)) (node (node (lf 97316511015049) (lf 9372062976718496792620) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107357) (lf 10067329046) (lf 12685107357) (lf 12685107357)) (lf 1777873) (lf 3285391)) (node (node (lf 51129237020685) (lf 9371900864724097204300) (lf 51129237020685) (lf 51129237020685)) (lf 57729259986953) (lf 1684415537923153974) (lf 1143997876692082712)) (node (node (lf 57727112241189) (lf 108862456250388) (lf 57727112241189) (lf 57727112241189)) (lf 119861130461395) (lf 3252619) (lf 9371702673355143708688))) (node (node (node (lf 95118293049477) (lf 9371783745845017919518) (lf 95118293049477) (lf 95118293049477)) (node (lf 16443220149) (lf 84671790792716) (lf 16443220149) (lf 16443220149)) (lf 6241820701) (lf 3547567)) (node (node (lf 47830836387863) (lf 9371873826633658515502) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325179) (lf 747687705479266340) (lf 17114325179) (lf 17114325179)) (lf 136905372803241) (lf 3408249)) (node (node (lf 52231030431771) (lf 9298276025712291807322) (lf 52231030431771) (lf 52231030431771)) (lf 8560262142083443769480) (lf 66528306077753) (lf 1144001175226966046)) (node (node (lf 8560118009301034123428) (lf 1157559254988521498) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 48934106587159) (lf 3326217) (lf 6346382606463792283672)))) (node (node (node (node (lf 1122313) (lf 8043618169236979400728) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 14094180434) (lf 11611185293) (lf 11611185293)) (lf 122609976533143) (lf 3326231)) (node (node (lf 96216999387275) (lf 9371765736944066543656) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825639449) (lf 127552879132686) (lf 3825639449) (lf 3825639449)) (lf 8523604055) (lf 3391829)) (node (node (lf 972865490711134344) (lf 9372026953419035902006) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1515681) (lf 13288554566) (lf 1515681) (lf 1515681)) (lf 69826572574767) (lf 684626312694005776)) (node (node (lf 270361) (lf 1157559253780561928) (lf 270361) (lf 270361)) (lf 122059751022734) (lf 68727732084797) (lf 1117004865827602499))) (node (node (node (lf 756688309946753156) (lf 9371720694350722990108) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 104465350049934) (lf 141302814425192) (lf 104465350049934) (lf 104465350049934)) (lf 103972048106303450790821912) (lf 3178789)) (node (node (lf 26939175854093) (lf 9372080988917983051816) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341787) (lf 127550731649044) (lf 4228341787) (lf 4228341787)) (lf 761945) (lf 3539297)) (node (node (lf 120409073901723) (lf 9372062984415078187066) (lf 120409073901723) (lf 120409073901723)) (lf 14228750468) (lf 1675407238955171892) (lf 774702703288090648)) (node (node (lf 98967590576260) (lf 88520215658510) (lf 98967590576260) (lf 98967590576260)) (lf 14027448465) (lf 1056895) (lf 6420151563962208682000))) (node (node (node (lf 24740957921293) (lf 8043537107742221467678) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686377) (lf 134149546344456) (lf 16174686377) (lf 16174686377)) (lf 121510733439131) (lf 3244331)) (node (node (lf 7674638256168252850316) (lf 9371765740242601426990) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091061) (lf 1098960780236013590) (lf 16980091061) (lf 16980091061)) (lf 1712289) (lf 3506545)) (node (node (lf 85837127663781805736230924) (lf 9372081008709192351820) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14027399367) (lf 140204444672183) (lf 837755297094647836)) (node (node (lf 97318121824421) (lf 141301337702420) (lf 97318121824421) (lf 97318121824421)) (lf 1744981) (lf 3326211) (lf 9371729694952907980816))) (node (node (node (lf 7526974222789667537028) (lf 8043735266125826129950) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1499191) (lf 891789699415851020) (lf 1499191) (lf 1499191)) (lf 14832853205) (lf 3375433)) (node (node (lf 1252047979033116695) (lf 9372026949020989390894) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819226783) (lf 11006754852) (lf 12819226783) (lf 12819226783)) (lf 136355549880488) (lf 3506553)) (node (node (lf 86441664234464075638292494) (lf 9372081032898448162936) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 182524299550732) (lf 113643749955257345633878072) (lf 918826688061136936)) (node (node (lf 8560118009301034107016) (lf 1157552658589745188) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 65426781003799) (lf 3162383) (lf 7895909108658213191704)))) (node (node (node (node (lf 40134926082057) (lf 8043744270026546003992) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436111) (lf 17248878696) (lf 3154436111) (lf 3154436111)) (lf 9076798002144061571222) (lf 3490073)) (node (node (lf 113811198713999) (lf 7600959370658021179432) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639513) (lf 9530458126) (lf 8120639513) (lf 8120639513)) (lf 14967070935) (lf 3293529)) (node (node (lf 1269787) (lf 8043699252721969889338) (lf 1269787) (lf 1269787)) (node (lf 2105505) (lf 135254024044626) (lf 2105505) (lf 2105505)) (lf 1648386740299874350) (lf 837748700024881168)) (node (node (lf 1319065) (lf 1157503178955145228) (lf 1319065) (lf 1319065)) (lf 5436465229) (lf 14020102025498824769596) (lf 1117005965339246659))) (node (node (node (lf 900812294652559497) (lf 9371765730346996776988) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703085) (lf 76974940848136) (lf 7583703085) (lf 7583703085)) (lf 14564384921) (lf 3309861)) (node (node (lf 44531361882121) (lf 9371765739143089799212) (lf 44531361882121) (lf 44531361882121)) (node (lf 104466222637210) (lf 90170020102166) (lf 104466222637210) (lf 104466222637210)) (lf 1827033) (lf 3260771)) (node (node (lf 981886983952629915) (lf 8855419050058031251528) (lf 981886983952629915) (lf 981886983952629915)) (lf 1468220762355195970) (lf 139104664330421) (lf 900803493190197272)) (node (node (lf 161631833538599) (lf 17248141326) (lf 161631833538599) (lf 161631833538599)) (lf 16174948553) (lf 2105599) (lf 7600743184681767469072))) (node (node (node (lf 9887797112474236461066) (lf 7600842271570151194654) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1491124) (lf 1044909887723470856) (lf 1491124) (lf 1491124)) (lf 999920078253867162) (lf 3506477)) (node (node (lf 46731190542357) (lf 8855337970971087274030) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341791) (lf 108861986488346) (lf 4228341791) (lf 4228341791)) (lf 66528037642313) (lf 3277173)) (node (node (lf 8117414157133615939724) (lf 9372026969911710318676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 114912455614601) (lf 139654621749430) (lf 981870486714081308)) (node (node (lf 97318121824393) (lf 1157509776696098838) (lf 97318121824393) (lf 97318121824393)) (lf 14564368595) (lf 3482023) (lf 8043681215233716191248))) (node (node (node (lf 7527046286980976582788) (lf 9150566932148176764958) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16577405111) (lf 134149814779916) (lf 16577405111) (lf 16577405111)) (lf 14832804045) (lf 3490121)) (node (node (lf 118209782210711) (lf 8043618184630142189620) (lf 118209782210711) (lf 118209782210711)) (node (lf 466993) (lf 115459861659686) (lf 466993) (lf 466993)) (lf 1117024664621220008) (lf 3244411)) (node (node (lf 87421577519247) (lf 725156514947497992) (lf 87421577519247) (lf 87421577519247)) (lf 1810637) (lf 136905641238745) (lf 1080956277062393896)) (node (node (lf 163831125229612) (lf 17248337958) (lf 163831125229612) (lf 163831125229612)) (lf 119311441748167) (lf 3440913) (lf 6346391613663047041048))))) (node (node (node (node (node (lf 1130628) (lf 7379472332187444281368) (lf 1130628) (lf 1130628)) (node (lf 3020201997) (lf 13288611910) (lf 3020201997) (lf 3020201997)) (lf 122609976631495) (lf 3195157)) (node (node (lf 25840603750411) (lf 9372080983420424912926) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282290327) (lf 9529622542) (lf 12282290327) (lf 12282290327)) (lf 16980353181) (lf 3457357)) (node (node (lf 1253401) (lf 9372080995515052818484) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 11141070886) (lf 1564849) (lf 1564849)) (lf 1679533) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 891801246032773128) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 61029271330831) (lf 69827377979483) (lf 1116991671687995444))) (node (node (node (lf 92919001325701) (lf 9372026936926361485336) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524477583) (lf 17248993398) (lf 97318524477583) (lf 97318524477583)) (lf 5973401625) (lf 3375389)) (node (node (lf 783713206245908618) (lf 9150512894450206359592) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416622761) (lf 13288128532) (lf 12416622761) (lf 12416622761)) (lf 17114587351) (lf 3318163)) (node (node (lf 32437673615371) (lf 8855419042361449857082) (lf 32437673615371) (lf 32437673615371)) (node (lf 13758963845) (lf 16375513198) (lf 13758963845) (lf 13758963845)) (lf 16175145169) (lf 1080943082922860560)) (node (node (lf 160532187676709) (lf 1157515273583230988) (lf 160532187676709) (lf 160532187676709)) (lf 5436448785) (lf 69826975227999) (lf 1144034160575987779))) (node (node (node (lf 122891) (lf 8043744272225569259548) (lf 122891) (lf 122891)) (node (lf 11879702697) (lf 90169080578056) (lf 11879702697) (lf 11879702697)) (lf 14564270233) (lf 3260711)) (node (node (lf 79724190736521) (lf 8043744281021662281772) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389107741) (lf 10067230742) (lf 8389107741) (lf 8389107741)) (lf 1810641) (lf 3342697)) (node (node (lf 51129237069845) (lf 9372062992111659581512) (lf 51129237069845) (lf 51129237069845)) (lf 14362935495) (lf 69827109511223) (lf 1080947480969371672)) (node (node (lf 12215238823) (lf 141296774627342) (lf 12215238823) (lf 12215238823)) (lf 1522266157712302146) (lf 3195139) (lf 6641530507245635469328))) (node (node (node (lf 112710479093899) (lf 6863008537417445982238) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622757) (lf 9395404812) (lf 12416622757) (lf 12416622757)) (lf 6241869853) (lf 3473729)) (node (node (lf 1243039680132513813) (lf 8855364992568851546158) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819325111) (lf 135250265948186) (lf 12819325111) (lf 12819325111)) (lf 1621357445551554600) (lf 3252619)) (node (node (lf 52228882915351) (lf 9372081014206750490710) (lf 52228882915351) (lf 52228882915351)) (lf 15638143177) (lf 66528440393833) (lf 837756396606275614)) (node (node (lf 128104984289445) (lf 10805788698) (lf 128104984289445) (lf 128104984289445)) (lf 16443482325) (lf 3211529) (lf 9372062961325334003728)))) (node (node (node (node (lf 11074117765) (lf 9371720692151699734552) (lf 11074117765) (lf 11074117765)) (node (lf 11879686285) (lf 1157552660871446598) (lf 11879686285) (lf 11879686285)) (lf 118211661586583) (lf 3211543)) (node (node (lf 9961593097067841052682) (lf 8855220874082240544808) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9076653869361651826838) (lf 91268994875406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8523604059) (lf 3227987)) (node (node (lf 84628054252200188107210760) (lf 9371873831031705026614) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 13288456262) (lf 1548449) (lf 1548449)) (lf 16980222125) (lf 3359103)) (node (node (lf 1318945) (lf 1157552656710696968) (lf 1318945) (lf 1318945)) (lf 122059751022790) (lf 1702429936701104186) (lf 1080973869248479299))) (node (node (node (lf 110511187435657) (lf 8043492070646436053020) (lf 110511187435657) (lf 110511187435657)) (node (lf 96768768655502) (lf 1108000967859552338) (lf 96768768655502) (lf 96768768655502)) (lf 8120901705) (lf 3359007)) (node (node (lf 927837191354310794) (lf 9150666016837537234984) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622825) (lf 16375513108) (lf 16711622825) (lf 16711622825)) (lf 17114587295) (lf 3473761)) (node (node (lf 10404369013426366930954) (lf 9298239979323086733370) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 116561924391044) (lf 1044950569653698642) (lf 116561924391044) (lf 116561924391044)) (lf 68727597867061) (lf 702645109250031640)) (node (node (lf 98967590600869) (lf 1157540562351046668) (lf 98967590600869) (lf 98967590600869)) (lf 14027448525) (lf 1153061708849987774) (lf 5756068777307456864272))) (node (node (node (lf 10403045515) (lf 9371927859933582409756) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 115457848393736) (lf 11879686289) (lf 11879686289)) (lf 12765696389844770185298) (lf 3522857)) (node (node (lf 114908697059465) (lf 9372080991117006307372) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091067) (lf 1044917584304865302) (lf 16980091067) (lf 16980091067)) (lf 2105561) (lf 3441009)) (node (node (lf 51131384569877) (lf 9371927886321861476428) (lf 51131384569877) (lf 51131384569877)) (lf 12101532535098593321030) (lf 1684412239320891446) (lf 711654507528044572)) (node (node (lf 57727112241161) (lf 141300532297748) (lf 57727112241161) (lf 57727112241161)) (lf 14363033811) (lf 3260675) (lf 6420241635954756255760))) (node (node (node (lf 112710479093893) (lf 8043681222930297585694) (lf 112710479093893) (lf 112710479093893)) (node (lf 16443154597) (lf 90169349013516) (lf 16443154597) (lf 16443154597)) (lf 8389369933) (lf 3211591)) (node (node (lf 47832447000599) (lf 9371927869829187059758) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292335) (lf 108862657576996) (lf 12819292335) (lf 12819292335)) (lf 132506789159081) (lf 3424633)) (node (node (lf 34636696838159) (lf 9372063002007264231514) (lf 34636696838159) (lf 34636696838159)) (lf 1679437) (lf 113643749955258445950943288) (lf 774711499381112872)) (node (node (lf 8560081976655523119240) (lf 141297579933722) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 52232641470487) (lf 3178765) (lf 7379400274593406222360)))) (node (node (node (node (lf 22541666230281) (lf 9371864807339775852568) (lf 22541666230281) (lf 22541666230281)) (node (lf 12684992653) (lf 14093918290) (lf 12684992653) (lf 12684992653)) (lf 135804116066455) (lf 3408153)) (node (node (lf 113809185431691) (lf 8043618178033072422952) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639541) (lf 9530359822) (lf 8120639541) (lf 8120639541)) (lf 6376054815) (lf 3424597)) (node (node (lf 972878685320454294) (lf 9372062982216054931510) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105529) (lf 127557442535506) (lf 2105529) (lf 2105529)) (lf 62129856700463) (lf 702640711203520528)) (node (node (lf 270353) (lf 1107974028146950152) (lf 270353) (lf 270353)) (lf 999913480378695822) (lf 68727329235005) (lf 1135019264605519939))) (node (node (node (lf 900803498022609028) (lf 7600842270470639566876) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3288719377) (lf 141303619682414) (lf 3288719377) (lf 3288719377)) (lf 14564384981) (lf 3195173)) (node (node (lf 44531361898509) (lf 7600842279266732589100) (lf 44531361898509) (lf 44531361898509)) (node (lf 8254873627) (lf 1108013059601661972) (lf 8254873627) (lf 8254873627)) (lf 729169) (lf 3162467)) (node (node (lf 120409073868939) (lf 8855365006862502707272) (lf 120409073868939) (lf 120409073868939)) (lf 1630279) (lf 139104933028053) (lf 783709902542848024)) (node (node (lf 30239724216359) (lf 141296773791758) (lf 30239724216359) (lf 30239724216359)) (lf 14027432137) (lf 1056893) (lf 6641512492847125954576))) (node (node (node (lf 42333143965709) (lf 6862963501421172195358) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686353) (lf 135249057988616) (lf 16174686353) (lf 16174686353)) (lf 122610245066907) (lf 3260715)) (node (node (lf 7674638256168252850312) (lf 7600896323561772761134) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992669) (lf 1098960780638715926) (lf 12684992669) (lf 12684992669)) (lf 9445732885817342951584) (lf 3539313)) (node (node (lf 121506572230797) (lf 9150666037728258162766) (lf 121506572230797) (lf 121506572230797)) (lf 14564270279) (lf 136905775308983) (lf 900805692213452828)) (node (node (lf 101716168335525) (lf 141302814277652) (lf 101716168335525) (lf 101716168335525)) (lf 64327135158293) (lf 3350935) (lf 9371756716550672252944))) (node (node (node (lf 7527046280383705464964) (lf 9371900839435329765406) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 115458116829196) (lf 65424633159703) (lf 65424633159703)) (lf 14832853197) (lf 3408201)) (node (node (lf 100615985504407) (lf 9372062977818008420398) (lf 100615985504407) (lf 100615985504407)) (node (lf 17114325167) (lf 134151425392676) (lf 17114325167) (lf 17114325167)) (lf 131957033337000) (lf 3539321)) (node (node (lf 86441664369572614550798358) (lf 88520082333708) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1495245659191222284) (lf 136905775554793) (lf 927833887450095656)) (node (node (lf 3959808045) (lf 1157559255659610148) (lf 3959808045) (lf 3959808045)) (lf 65427317907479) (lf 3211535) (lf 8043483061248158040088)))) (node (node (node (node (lf 1188972293469110281) (lf 8855401009271242670104) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7449468967) (lf 1319022) (lf 7449468967) (lf 7449468967)) (lf 9076798002144061472918) (lf 3522841)) (node (node (lf 96217938911371) (lf 8043681228427855724584) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 945833994456023054) (lf 12416639157) (lf 12416639157)) (lf 14967070927) (lf 3359067)) (node (node (lf 32437673631771) (lf 9371864826031473524794) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445588753034933305504) (lf 14093860946) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1974385) (lf 918813493921603600)) (node (node (lf 1319057) (lf 88520081440780) (lf 1319057) (lf 1319057)) (lf 5436465225) (lf 16980549853) (lf 1144027563506122819))) (node (node (node (lf 1138699) (lf 8043618171436002656284) (lf 1138699) (lf 1138699)) (node (lf 3288670225) (lf 7748263089678137262088) (lf 3288670225) (lf 3288670225)) (lf 14564368585) (lf 3326245)) (node (node (lf 82209907356971112272592904) (lf 8043618180232095678508) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124061) (lf 91269531746326) (lf 4094124061) (lf 4094124061)) (lf 1827025) (lf 3309923)) (node (node (lf 981886983818403978) (lf 9150566955237920948296) (lf 981886983818403978) (lf 981886983818403978)) (lf 1468220762757849154) (lf 138555110105300) (lf 918817891968114712)) (node (node (lf 100617059377319) (lf 945844441963970574) (lf 100617059377319) (lf 100617059377319)) (lf 14027399313) (lf 2105597) (lf 7822104113566684741648))) (node (node (node (lf 9887797121270329483274) (lf 8855220868584682405918) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1523892) (lf 9076842994153359736840) (lf 1523892) (lf 1523892)) (lf 122060556427418) (lf 3350935)) (node (node (lf 46732801155093) (lf 9150485876150976970798) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 115459056353306) (lf 4228309039) (lf 4228309039)) (lf 66528037642281) (lf 3309941)) (node (node (lf 990895282853224588) (lf 9372062998708729348180) (lf 990895282853224588) (lf 990895282853224588)) (lf 128107668906183) (lf 136356019486902) (lf 1080949679992627228)) (node (node (lf 128104984289447) (lf 1157515274254319638) (lf 128104984289447) (lf 128104984289447)) (lf 134704738771155) (lf 3514795) (lf 9371846788543219826704))) (node (node (node (lf 1171471) (lf 9298140884738121613342) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 135249326424076) (lf 101717107859607) (lf 101717107859607)) (lf 16980353237) (lf 3539273)) (node (node (lf 100066162573463) (lf 9371864822732938641460) (lf 100066162573463) (lf 100066162573463)) (node (lf 1056825) (lf 127554489745446) (lf 1056825) (lf 1056825)) (lf 1974477) (lf 3277179)) (node (node (lf 122606218076303) (lf 1157502079175065608) (lf 122606218076303) (lf 122606218076303)) (lf 14832738445) (lf 9445854497302812360920) (lf 1116985074618228776)) (node (node (lf 163830319906826) (lf 1157559255793827878) (lf 163830319906826) (lf 163830319906826)) (lf 135804250415315) (lf 3457297) (lf 6420178589958019465240))))))
set_option maxRecDepth 524288 in
private def p20038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17042df85bd062e0c444438883110a21dc26e852d01be2654519886509fa07a4139467586161304074831d0312013c18b83110fa2019407480eb01de114c04c830b09820c740c487d70b8216f433a895f01be241233ac34b0b66137443086790ce921862e185c109e628ca3ebc04f0b8616f4264831d062e0c444ae80df01ba240c428827302be003c00344538b8616f4260831d06160ea41d5839f11061f944ac809b0319026626784c907d20a442e185bd09a6130418e831b0616114c04c818d110608f4121885b0f96035c06a80610012001a04cc5c30b7a134c18e831b0132220c11c824310c21f2c04a8007170a003406c40998b8617042de84c1063a0c2c0c4804f11660d4c33d85dd0de61f5c4b88239048623dc04c87e68faf0c2c260831d0312013c2e185bd0b660c5c18885750cf22ddc48187d184e61f3600980068cf316fc2de8239047a090412186790a5e1fa404c88f88cf316f418b83110cf202643eb87d108de1f3233cc5bd062e0c4446888bb08de224a229c4c1063a0c2c33c8453031919e62e185c10b7a16cc441888509ba19d61a985250b2f19e437886ce88a701fc1e18291032a170c2e085bf0b7a16cc260831d0616062408e804f11660d4c33a86790cf6178c2ed85dd0d3e17f436786f3018614943f2897312e2258c48a809b0aea0f2c2ca859712b225ac24684529167170c2de831b062e136c45984dd09c62efc45848b389b6170c2e085bd06360c5c4b884e111662efe0038013001a07d248bc31b062e07b40f9800b000d245603f8291032a170c2de85b30bfa199406183010fca0b7c04c88f4922317042df853e921f133c18e83170235243612183ad0189242e12183ad0a490b06160859c917b0b1c23985750b3a1bb43ecc7070e0911be0d4827280cb22f43ec85bf08de14ac2de85c307021444032890c91f700ac00348bd8b8216fc3ec846f0a7e16f448b85c3122a0c6c1888219117a1444192890b112b137450e47d98b7a170448b85bf12320c4418588fb0fb214b4488801304c20af45e1889514622edc48748958b7a16fc48c85c1122e1f64296891111f6170c48a84df09ba22545df890a93b7276c2b389d69787170c2e085bf09ea13cc5dfc1a9064a14423ecc7d916d22efa3eccb690fb123ee2de85c1122e16fc48c88fb0a8214bc5df87d8978304944f7c58b13dd2efe2e185bf08de085441ec3810a2111be18b831104e60972032c5bd0b7e2464029846f107a0194036800688df11bc2d983110616064c163859d0e16177c3168153023a0af413049f78df21ada45ec5bd0b82245c2df89190b860c6c18882190a2213cc192853f122214b445e490f8b7a170c48a84d309820c6c1858231072a235428b890e8fb316f418884c9063a057c41e89b313b205144f685bd09920c74188815f107a1f640038013117b26cc2de831b06222f0c4fb47d9936616f4269831d06360c445e0804f01aa2efc0e287d903b2015410c88bc9787086410388bc978327fc2de831b0616013c4e2822b043a23525dfc9c50b7a134c18e831b132a035c05987d8977b013c0a046918792173e00186910d9a173a5ddc17d0275179637c85e496fb190c0de464b8c962df419e4bb9881e0d225dbc04f000d2ed613281a6895716f425584d682630bac098818a976713b42c2448b8b72109424584b897630c2c260818a975f013403b4bad8336056a22dc3cf08b51ffe04280830ffd2eae24f8ba508ea11dc19a4801900202044084ba98cc60c025a1c4d9168607fa5d2c3b1174a135a5d3c1a903e92e961ab8390974701340394ba18bc21ad234ac7070d291ac62ef86b109710b161628b9f88de08241bb865d0d131acc344470f8e221c3a307c6fb0c1d2e76222858297370a0413049a789e216124d2c24d05a206a44d389a5063d2e6612682d1035208625cbc19d0232133c18f4b9585a2093418f4113833a044a2fcc5df0cd104660ce8118830b0664175818487df1b9c2fc43ed87de0fb425c4b938e0e18a25c8c3010da21b4c333468f8d1e1b9c37e46998e221a62345c7110d152e3e32181b88d731ae426c4b8d8c8e184636686108ce31a9c3384b8b80922e0c5ac4b89808e08741014b878c4219025c2c04b16dd175e2eb865a83f707ec5c1c5d10cb12e062eb864a96ff192c19f8b7d8bae19ca2fbc6fb0bed2dee20781048cab173c00145c58b8a000a2e6c6550346173431c463f8bae18fa1e3c323078d2de6310865096bf000c5af81a68c0b1be430246938d4e1a4a5bbc5c30b8216fc2de89710a5e25ca5bac35909e5190e26c86430df61ae25b9c22503792dc60e681ba96df00440034b6d828a039a2e4c5c90c8606ea35ec6bd09b1188637c86348bdf188437c85ee968b2d1410040c7818e2dae02580aa96d317042df826f0a8122be2e185c10b7a22cc45785151121172e2e5800296cf09d40de4b658b8216f4206855a96c706f45aacb550c85174e26c86bf0ba3174c2e8800296c306940018b5f8c6a1be42e24b5d80122d6e025800696b301241014b57867e19be3378b558b92171e2e3800296a71ae45a8c6fb0cdd2d3e26c8b4304052d3637386549697173435dc6bb09b12d2620783d2968f2cec5a2c4d9168719545a0c6e70d752cfe3298b3d8df6190a59dc049043e080a59cc32114112cde144855c966b0ea412084e10a45) (ReplayFast.packedGroup 6 0x132418e8311000e012c026862f01b6272c0b189b680c300442de85c30c4e220c03085c112e20024413829d0866014c2df8973099e1324260831d062227b4518896516d2001c025804d13fe056c4288473058e23fc06e895d130a03a407680eb12c6019420e83cb04b225ac49889b3824227ba4c2c5bd0b860c44264831d00220184003804d02b62144313888300a62614032828704b2277408f893092cb00444b280070b7a170c264831d0622012c026815b136621424b2c0110b7a170c264831d0622001c5c2804d02b6259442849db93b62762518c5c10b7a2cda4ffc5c30b7a134c18e831b062e00540fa80d71162005c3f249ed80c20c5c188822104e614ac26d80110b7a17042e189710012209c14e84330b7e25cc2d984c9063a0c44003804d02b622f442848ff832a23fa4e3c5c10b7e0f8c29f49c5809a001a30cc6f10c31189e3138b6e932b214423980db02aa1f5c08646658cca0c02468c99502122762313c31d00962342030c011000e170c2df85bd063a0c6c185804b009a189c1158bb111ea220c04087e500c60184288462f82b62142313c5bf0b7a170c4b984c909820c44185804b009a0af422f89c70bc724c42c5896a85bb170c2de831b061601fc115821d11e905de0ca8111018a186437885fc801300244af80e900a6170c2de84c909820c74003804b009a16545d888511106261403280fb12c6125c4cc85bf0b7a170c4b982c708e6064c188830b02a6189c2f1862f02ee0b7415e8930930b16fc2de85c312e60b1c23981930992130417089c502a6189c2f1862f02ee12444c249c58b7a170c26484c1133126ce2de85c3063a2ec444184c9098227b44ccc121130b117c4b549658b7a170c2df89730b8225c426784c9098214ac296895d07d2259422f83d292cb16f42e1831d1762220c1e5896b024227a2004c4cf063a0c5c004811a8b2b132418e83110b29257e18e8317099e045a4a9c6f512a31acc30e494f8472149200dc4e10035253607d811882ab0b1c0aa48a18b8616f41d2839d12b10b0629782c0910b170c2de888509ba2282442c5c30b7a22144a2494b86360c5c5d347cb89be1f2a48fc6190de21ab248ac5dd0bfd2416388862e91ff04443eb81548dcb1bec37248e383b206ca468c04d1761228e03080069143138c458488589be228200dc01b131d21de2e085bf0b7a25d42a4896690c30a7445e48458b86170427d85bd12e2209c458894509c600744c7481786d60cc23f0c5e10c051f2e00b898e8c9b2d4c26c45db89a60c7418d807d00f6012c06b4595809a056a25bc4d3063a0c6c01880d88443170c2e081db09e9027635b84d880d3170c2df831b06221444034809d035b2da410c409d80d216fc2e1851106360c4425b82190b7a17044a985bf12aa14b44a681ad0b8614444a885b306360c2c0d081a911460a6c12084df178625e45188a350b2a1f2c00a81d30c9a176c33286cf0602149411083a1075a238c4a587e1013a08c23e5c069035a170c2df8511178617042de895312a206a445184df09a6133c18e831b062e03644c787e1002e205a25bc1ad00d216fc2e185110b7a17044a98951014a06a445184df09ea28ca0d6c069035a16fc2de85c112a62554269831d063623fc27e852f136602940d98a390f9612dc0ec80d9132a1f840598bb7138912de51b85bd06360c2c11689ff043e238a052c5bf0b860294288406980a616fc2e18511042a12dc00a88770b7a25442d984d309820c6c1858861108a01a43f0819704860eb40628b5d0c0208c41ca85df11c6252c36a85170a4121de2e085bd12a616fc4aa8317062214ac297827311fd1f5e31487070c2d12de2e085bd12a616fc4aa84b70a5e1f5c47f44b78b7e170c28882150b7a0c6c18b887703ea12dc45148778b7e170c28880530b7a25442d984d309820c6c18584db10c2211403487e1032e090c1d685250daa177c30080c100fe08c41ca88e3010a252a430c5bd0b7e25542d984c909820c44185819308e60b1c2ce870b0bbe18b40a9811d057a117c48f8125129d12de2df85c30a2217042de895312aa25442d9829b0482137c4308069108a11cc16388bd0b3a12dc384852510cb177436848618b8216f44a985c312a2137c120829b0b66133c18e83170fc20eb429286cf0bb61bbc2ba8433102f046c40b47d78b7e0c5c2e18511042a0c443e8c52b04e51f2e2de85bf12aa1324260831106160af422f891f0b16253a0d6c5bf0b86144400885c10b7a254c2df89550b8625442d984cf09920c7418b8311014a002c0d681ab11fe228c08d815f0a5e0a5c26f8817108a10cc45e40a586360c4410c409b8b86170427a803309e50266074806501d6114c14885c30b8216fc2de85b309920c7418880990a56026c4438883110a137445e857510621bbc0af85db0d9e149411e824310b601a43e5409b813214ac074806501d6114c1a580ef0522041c2e185c1099e130418e831b062e0c2c0c48b6904c204d43eb87d107a6107c04d899904ee261427981f50389026e26080e906160c740c685c30b820c6c18b84f3068a029404d81c703da00f23ebc5c10b7a15723e8c5c30b8216f42d984cf098210744b1896509ba19ee2ba867986a61bcc33ac6d30cf513f62e085bf0a810266074806501d6114c07784c1063a0c2c04c84fd0cea063227ec34b0b86)) (q (ReplayFast.packedGroup 6 0x2642cd82591262162c4b5845f0796258c076888308a604cc459835282e716fc2de85c312e611cc07b88270b8225c4219800d0c56177434386290bb21aac0c980090b66134c260831d06360dbc198835b02e6015c3f280d5071e001c4ac88a1012612e424c888282e7134c2608377071e22820a8c62d0bbe1c2c2de85c302e504c60c98130816f00a407485c30b7a133c260831d062e0c2c08e81891106048405b896a817f00a407485bd0b861324260831d061602fc08e81891332220a05fc5bd0b82170c4b885bf12e600a407482c708e6133c18e8317017e10ac0c9829d01ba04c608887d702a1046614982df060103de01480e912bd02de05b80bf822e209a05bc5bd0b860c2c260802901d20c740c48883099203b44b183cb08b902d62e185bf0a2100a62df85bd0b8625cc16384730b8225c42d98317062200a42ec8705016a0b042ce87d1120502d601485d90d0616fc2de85c312e611cc26984c1016e02d405f806906b60e3c4508370817f170c2de85bf12e617044b882c70052176438284730b661674296895d064a02d601485d90e0a16fc2de85c312e60b1c23985c112e216cc05a80f712b902d601485d90e0a16fc2de85c312e611cc2e089710b6602fc0988119016904c605b800b0012170c2de85c112e2134c18e831b110a13ec4d88145007227ac5db80d4823302dc01485d90e0a16f42e181a903b207a446581310232245a098c5bd0b860024269831d063603543f2805513520b744ce41198b7e16f42e18973058e11cc2d984c909820c44185804f0b36117c15e85e2817f02dc2de85c30b8225c40ba852b017e07a42e085bd099e13244e483e913b610441458560817f170c2e0888509f6275a05cc5c30b7a02c402a88cb001606a401c40b7805217642de85c3016e04c42de85c30052176408c80b912b902de2e185bd02322574269831b063a002406c87e50d0616fc4b98473016e02fa0bac5c30b7a00a42ec870502e716fc4b982c708e616cc2ce40bf8b7a170c18e8317099e046c41380db1206134c18d800901b21f944a28845017e06a402a88ca826325142de85c309a60c6c18e800901b21f9426783170236260c00c8826823316f42e187050b7e25cc16384730b8225c42d980f78a5a167205fc5bd0b86134c18d831d001203643f284cf062e25fc00c811b104d02e62de85c309a60c6c18e800901b21f9401485d90d0616fc4b98473016f0c940348057074e0dca05ac2c1120500a62df85bd0b8625cc1638193001217044b884d3063a0c6c30b86ed016a240c014882708660a74087810d002a037406c895d0fca005c00c88b1128a02dc0d081a91196015411d832500d20e9c5cf40b78b660c6c18b831104e607d429584db0ae900a6267831d062e045c37680090b7a17042e189710b66134c18e831b0172258c21280290fca03644b2802d005e22c427d829b1362275c2b98145016d00a62de85c10b8625c405c8963016a240c05f80290536046445840298b7a170c05a89030172258c33181930b7e16f42e18973058e16cc37685c112e2109405f83010d56133c18e83170622046c08c80f7001600a4139852b0ae903de18e8317099e046c0588039000e16f42e085c312e210942df897308e6064c2d984d3098203dc441849705c612e447a83a312b2028c1ad839081ef170c2de84c1063a03dc03282db05be24c447a809f0261046618e8317099e046c00a85bd0b82170c4b884250d5617ec2df897308e6064c2d98033004e25141d584b90916030c24b896b00fe220c5d88133000d02e62de85c30cc616fc4b982c7032617044b885b301f203ec441806505260b8418085bd0b8602d44818631032600242e0897109a6133c18e831b062e046c05c80bf0fca00b406a896509f601fc4eb89b1028a05ca05fc0090b8616f411f823b11622e6446540b98b8616f401780330fca08fc45840b58cc618c430b85bf0b7a170c4b982c7032600242e089710b66134c18e831b052e018441380bf096610942178963128a257c07c80fb11060194170830102f601fc06a87e50172170c2de84cf062e0bec11f80b5116205ec019888301f2046205cc5bd0b8617044b880bf085e251421289630966185c0308827052e198c31885bf12e60b1c0c980090b66268c07c80fb11060194170830102f608fc05c88b1006625fa05fc5bd0b8617044b8861700c2209c14b85bf12e614bc13186ed0bf6064c2d984cf063a0c5c2ba862701c2046c4ae8015005205d44b287e5046e02fc06242378b8616f41d383ab00d20c944a240bf802a00242e185bd06360c44185823f047608dc45888cb11ea00cc4a282190756238c05f807f04552596016802f110905d618e83170b7a170c2e089710c2e018441384cf0c4e045c14b85bf12e614bc2d986ed0ae2198c31882c703260024269831b028a02dc4b180f901f6220c03282e102e60c0403f80b512c902de35586310b7e16f42e1897308e6064c00485c112e216cc269831d0636152403280f71106125c25c817500fe02dc4b2c0d50fc9189e2de85c10b8625c42df89730a5e098c27e89d8805300a4013888480c30a5c0c9843301b60432004c5bf0b7a170c4b985c112e2014c0048827032a10cc14e80611206189c4ca84c9063a0c4447fc15b0c5f00444e246278b8616f400488270c4e220c03089030022) (q (ReplayFast.packedGroup 6 0x16f42df895f10521304185831d031a221c4a4801501da277a0bdc5bf0b7a1304185831d031a221c13289c901db16fc2de85c112ea10bc00484dd075216cc26784c1053a03b44b3841f0a8a19e42b940b9872e08cc2df85bd12b6002447c85170b7e16f44ad88f9010a270a04dc6b30c01018612183ad018100a601484db0a5616fc2de85c112ea170c2d981ad01720184414829d086615d437786f10d9e026c25b84f48137136c00485bf0b7a16cc48587e880c300a404d806082671acc36a890a817300a403085bf0b7a02e404d88288173014c03080150052136c29585bf0b7a17044ba80090b66065414e84330aea1bbc37885fd017224343f440b98b82018401481ad0b8600c427a4067883e259a032c5c102f501862df85bd0b8225d418e8317099e046c4148433053a14ac01484db0b6615d437a86b30c3a065405c80e9021e06b437687070d06134c264831b062208e4032832512aa019c0af80d910a61fa40308017120e22d45cc80b480cf00241d285bf0b7a0c74264831100a627140ad885308e20dca032c5bf0b7a06b411c85b30a5600a426d831d062e133c08d88290b8225d405c80e9026613241888961066a0374429815f00ce019211cc5bf0b820ca429f40b9835a00a41ac81ad0b7e16f42e089750a560c7418b84cf023620a414e802909b616cc21985750dde1bc436780090b86130418589c7083614fc1928955074a08e405c8919051e13d40df894f11f108e62e085bd0ab506b62e0802902f7170c2794029863a0c44264802911fe057a0aac46506e500be3e588b4805316f42df8029129200242df85bd0b8222544ba40298b7a16fc0aa890710a617044ba8009063a134c2678317005e046c1b68829005200440bd85db129622d43e588a30fd105ee2df85bd064a258406e89d2805f16fc2de85c112ea00bc14d829d116a00cc414402f86b600544e3852b0b7e16f42e08975001216cc26784c1005e20a421981ad09be22d401887e904860eb411c85710a8a10644b3829312aa0c944b080dd13aa05ec4e74293832611c402b80c50c0617fc33686d30d6a186c25c83f7021d08e600483ad048616fc2de85c112ea10cc0c986ef0dea1bc435985fd0c3a0314088805701ba255411bc32512c106b62df85bd0b8225d4017882908660d6c00a89c7032614ac00485b3099e13044eb8a2d0aea037437786f512c21bc435983250d5a18744aa810f074a11c407483ed0836259a017c35b002a271c0c9852b0b7e16f42e08975001216cc01780330fd222d412183ad09be28b4507817b0ade1bbc29f86f1064a17f44aa8057018905ee2df85bd099e13042a283f10832259a0bac3a909ba10bc33d415584c613f200dc01b129104662398155023216720b9c40f02010546006835b066102e62df85bd10ee02e44b34133832a0a74219810d12a615d208cc70b0d6618b2077c5c30b8213d205cc0ef13c90286050884f108204ac41840a1817221b4090892c813326c44f5814513ad00a65b48029014a0196003832b122100a618d8311035a00a2028c5e10c6500a6028807f09920c4418e802902ba001429585c30b8216fc260830b0a7e1444192845f057a0d141a380970142028c04c8133023226b400485c10b7e16f42d984cf063a0c5c032811b00aa1f9c3f487df0f8a13742178860823316fc2de88cf10b623244d988c080cb064c00482390b8216fc2de85b3099e0c7418b8015006e045c07d806502a20eb402a80c3119e233430082c70bf204620a8c0090b8216fc2de85b30fce1fa43ef829309ba10bc45e41338b7a20d40fb884082632e4429240f786b600e205fc0090b8216f449a84df113502e6092811f110101460148050813316f404c8838816f0adc10040998b7e16f447c88ef17822362014c0b7009e244419284d309820e541a240098b8616f4264831d06220024014815f10a101a61ad8036805300242de85c309a60c7418d831706220c2c01480e9013203645cb87e5104e02e4034805712fe04244d040b98b7a17042e1897106360c2c1888317005203a404c8b97104e134c18e800901b21f942df8973017202fc296852f12ba240c1928945108a00644bf805508de232a05fc0b90b7a170c18d830b06220c5c01480e901322e5c46888268173134c00485bd0b82170c4b8831b06160c4418b802901d202645cb8827053a10cc18e80d90fca16fc4b982c708e6064c2d984cf098214ac4e3859d0e0a176435586ed0ae2151420e896307ea0fdc4d7898d017a12e204cc02901d216fc2de85c312e60b1c23985c112e216cc26784c1002a02fc4ae80f7104e10cc14e80990a5602e4034832507c6167438285d90dda15c42a2841d12c60fd41fc8347141902e6004836f013202de5b480a48133064c2df85bd0b8625cc23982c7002a02fc4ae80b70266054c00484d3063a0c6c006809900d2015c3f280d5000e013c4f440998b7e16f42e1897308e60b1c00a80bf12ba02dc07b88270b8225c4219829d0262036c48183170622003413981930266054c014800909a60c7418d8325128a02e404c87e504b203544988007007602540d488f503ee232a099c5bd0b86005405f895d01ee209c2df897308e60b1c05b85c112e210cc14e813101b6240c01480e90b66133c26484c10c5218b42ec85df0cee1c2c0a8852b07d205cc0348325128a) (ReplayFast.packedGroup 6 0xa0c13082eb01fd04ce1e0825701ad043e1d7839081df0edc23b84d681db16ec29140e98a7a11fc2d140c38b7e0aac29c85808173066c0af40b5858e166a04fc00d102d026607d82a3005101be21c84a50762135a017c29d086612e448f810c805310f408b401b803601fc2df85bd0012170c2e085b3063a134c26784c906360c5c188802f09b601bc003804b009e05744298193013203643f48243075a242c36a86b30c02030c030805712aa00a408d88290032037411b894881330dac2794029803601bc003804b134200a44ec85bf0b7a13240278311063a057442985c112ea134c267831b062e036408d89830fd220a400b801900ae015445a894912aa233c1928b9902e901be01485bf0b7a17044ba831d09a6133c264831b062e0c4400680110026057c06c82730236214c3f489071052036c4ec89830a6200644b083291291019e32581ba805f16fc2de85c112ea002426984cf005e019c03784dd09be252445a88fb06d901be03387cd00dd019e017801b00fe16fc2de85c112ea002418e84d3099e1324188804b009e057442981930132137426f8949116a0db4018801501da00cc3f48829075a0a7421980c30bfe1b4c30d811101ba036c0338961120e0c940d480b4813316fc2de84c90036012c188831d013100be00d85bf0b7a17044ba8009063a1324188802f1292137404f8b85000e0266027815d0132214a04fc00d002603a2017c35b062e16f42df85c112ea002404f84df116a006c0748013063a133c2648311170a001c027815d10a6046c05c882901ba036c4b0802f120d027e1ad80e9002616fc2de831b062e03bc45a81f3131e006c2df85bd063a133c18b89d7023620a408489e3050e001c07f809f038d03be00d85bf0b7a17044ba8009063a134c18d890f10521f2c3f48b8501b103a62df85bd0b8225d4004831b062e07d445a84df00dd00b62e185c116e9006e01680e906b203a400d802d0b7e16f42e0897500120c6c18b806f09be22d41ad81f481d3006c2df85bd0b8225d4004894909ba0194037c029146627d42df85bd062e0c440bd402f864a252c05a401b805a16fc2de831d09a60c6c00d87e901ae0354005835b0662018c003401b805a006c1ad85bf0b7a006c00a8009075a00b419b85c112ea16cc4a484dd085e0d44099867c803700b42df85bd063a133c18b811b1052006c029800f00de25240178983002e22d41ac80b9805216fc2de85c112ea0c6c18b89db146207ca017c5bf0b7a014c0378949063a0c5c267811b105202c401685c112ea00240748359029e00ba037c5bd0b7e0c7418b84cf023620a42e08975021e002200dc5bd0b7e0c7418b84cf023620a40d0800909920c440af815b10a6037406d8961120e01bc02a8057119e25540d48325116a03bc00d406f8b7e16f42e0897500120c5c185897f021e005c4a488b5064a269405a402d8b7e16f418e84d3099e0c6c18b802d01ae1fa4037811b1052056c033816f06da088405c416f80de16f42df84d306360c7401680d70fd217044ba80091292137403289c1131e02cc4d8415b9342260c05989b680df16fc2de831d09820c2c03788870c5e062a037c5bf0b7a01bc02984d306360c7401680d70fd217044ba8009099e130418b811b10520044087894902b6005c45a814f136e020c0d6415b805a16f42df84d306360c7406b87e900de133c00485c112ea014c18b811b1052043c4a4836d0022170c4c1814f09e9043e21983ad0486065c26e8019018a0d4c301866d0cfd01be2df85bd0b2a001c037806d03a6233a074c31d09920c440ad402d8b7e16f42e0897500120c742648311002a00b426e84df129222d40768033006200ac41487e9032a0a7421983ad046603140bb86010c0617fc359866d0da619a435a861b021e03a40a7815b938a056a0a7c0290b7e16f418b831110a6037406d8961120e0c9413981a900f903a62df85bd09820c2c18e80e9031a221c2d984c9062226740af816f02e2214c180814f097108ce2de85bf001217044ba802d09ba252426f88b500621fa411981d9017108ce02980090b7a16fc2e08975005a13744a484df116a00cc41484db06360c5c0f68067005216fc2de85c112ea28c44ed4067805216fc2de831d09920c5c188815f04e6214c06d8906805b00b41b5806683a716fc2e182050a21019e01680ed001216fc2de85b309a613044e08a0f0466019c29183a10359019e0168029146603b400a85bf0b7a17044ba831706221b4436b86d30cda193c0338829006622d414d81d3034205ee4eb827304ca241a033c61b0de625e450785bf0b7a17044ba85b3099e130414e84330ae6043c2a283f901d2019a076c0090b7e16f41208243116a00c43f4402d802a16fc2de85c112ea00242d98949075210bc076882902f6270450783530cfa1acc36a82330a462cd412188b5005a1fa2119c5bf0b7a134c2608385035b0e5c4ad417b8b7a16fc07688290b82170c27d81e3005a1fa405cc4d309820c6c18580b881db03b407485bf0b7a17044ba8949085e00241d48015032a0a74087861f0cda19fc1a94175920e14c44b040ed8b7e16f44a48015063a1304185818d110e257c414817501da278a0bac5bd0b7e257c4148949002a170c2e084fb03d206b42df85bd0b8225d414e8029001216cc18b831104e6241c0bd8174835b)))) (q (q (ReplayFast.packedGroup 6 0x7fa11bc02b02f627cc2e184d309820e3c2df8511046e081c149c381135908de2e185bd0dd905ee2e085c309ea072459c85bf044227f410f81b90c9219145a681710a220e044d680430ba105c610282150dd226b2015c6f9135a288426984c1071e0e94283802b043e0b744fe81f7040e0b5c4f981c70026057e12c81b4805728ac37c89ad0086288450e8b3909a613041c785c30b7e00ac0af82370dde137400486f111e500ae26984c1071e288437c89ad074a141c0b88a2b1672133c1b6802b00621bcc055804f02f627a20b8ca1d0b8616f41498327038606c44fe89f3043e081c0b843a58df226b40218a21143a282459c84d309820e3c2e185c10b7e16f4267831b0622144410282190da60d2c1b686c9038627f410f83a503fe1bbc3298b51167a065c0de83eb0a92156c51346c986220c6c2e185bf0a2208640e481d90d9227f2379c6f314551be651084d309820e3c267801107020cc41b68a2b018e1bce4de82df04461bca37ac1d903851bce2df88eb0b7a23b4188830b0b12161c46b88e5057a04dc00346f18b122d3a377c16f0b8617042de88f10a2623da376c2dd02e305c445d42dd82de170c2de88c30a2a2312149c2dd02de0a4a0afc5c30b7a057c0b788dd0a262382374c04303fd1176103845c8dcf0a942b046dd800a0354069825300751b6623a845e8da7004c19846d185ea062a019c033055a046a367c24901b1187610d861c8d9b0d2c1a346cb81fe10f408d46c9843e2e3a361c189015d1b061688245063d1afe1ad81f28d6f110c08b46b587ee191a359c3f1032d1abe137825c8d5b0fac1a446ab869619de1f5834680fb0dac33b407980fa001403c46a9854a14f2353c35b068d1a7e0e781ba8d3b0044198469b87c60f3a34bc671032d1a3e0ef81c282af04ec0cd815709ad1a361eb81908d0f14f427a4683801a00e233fc00d06b60cca33ec355068919ee1ac83448cf3088c5a14677801a0cca336c21d04ee06f2335c61101e519a610e81bc8ccf0d641a3466389ee13cc1578661887614f232fcb7903fd196e1a583d50665193e0e58b8e8c9709d41304635843a07fa319c34d032d18b613186098ace14ca2b8c60909b109c62b881d904e2070c0e282ef063d18ae084862981e6184432a4627890e0b6405c462586fe0cd2311c34b032d187e0e881a28c3b09d40e3461b8392068a30bc3eb0b8b0e0c1a442fb8b9617145a686210402069c15982fa8c2b1a4c31e454f8ace1ae4372854e8c27004c19a460b8646000a304c6930321180e00981b48c03171c5a8819685f7098c12f419386460bea0bac51902e900be0ca802e8233064c08c45ff8b6e22f22fec7ff100103de00680f6816b16dc05a45fb8b822eca2fcc2a7172916a62e089a68aeb16e42ba41538326054a19ec5b50b51065e190833c818b065c06240c1832e0302292c5bb0a4904460ca8110821b065408645998b6e16622cec5b70b39166e2db859a8a4316ec29040038cbe000a2f9c65f0c2917b632f85ec886b1a9c21a45eb8d4e18922f3c6a70c25178e353860a8bc31a9c2f545df8da61a322eec6d30d0d176e37886968bb31c1c34145d58e221a7a2d9c6cd0db916c636686228b5f1b3430445ad8dce17ca1e2c6fb078916ae37d86c28b471bec2f345958df21b6226cc6bf09b112e635a84b88b231abc25c45858d5612e22c1c6a9097110d634e8434878b1a6c21a43018cd20c0219fc6670601000e2ea800283230c8c1e24179832205e20aec321067d056e1d4815a80db01b40ae410f893e043a074c5bf01d116062e08b9c80530674014457f80260cca030c19700c115ce2dd890a8ae3002c47140d9833e0362069c19f01a5035e0cf80d681ab067c06a4159833605620c6c199031906260cc81888a53170c294411b833a046a08ac19d0229045e0ce81168adf17042c245618b82160a29ec5c10b01148e2e0857e830f06640c3418b8332062a28ec5bd0b6112de2de85ae893316f42d644978b7a16aa245c5bf0b4504ce0cf81328133067404c447f860212e45d0866a88bb13641a986b688a719841804399860219b4335439389b22d043654235873212fc1c9422f845e0c1c11a40678642019a215cb510c6d1096006836c85bf0b7c4de431d8b4a0c7220cc5670a9d0a4e2e182930832138c26f89368833170c2e0895709c224e21fbc6cd0dd10fb636686fe874b170c2e0888d11d2137c47342dd8b820b72149c5c30b820a4a16fc3a514410b7616e82df1122137444543c99152137444f43b796a2194a1d2c38514110cee190833a8747069c26c89f70c690e8650c844d13d10e5e2e085bd001225bc26f88ac86ef170c2df800912d2162449341d38642074a0afc5c30b7a057a1b9c6e70d950d4e37c863503450d462d28590863b16445a586fc85bb170c2e082dc85f7164434783c885bf137c27088de85bb23c444784e311b90b6e0be810485370fe414d42d782de170c2de89210a2a248a160c65b0b22197c380429b86422d5a149c8a5114e137444e4283843e280211cc5a50a3908de2e185c111d2239c26e88da84671bec36441d396fe06f20d6c6c109b1006e2c6858b003505ee15b8b8a82ef16f400d88ef0b1623620bac5130fa6020c42f41719172144c45b416f8a32145c004415f91b624ec28a893682bb0b5c05c415b8b7609042708524829f) (ReplayFast.packedGroup 6 0x68a31ac0470c692006154844302351ffe155853b0add1fa612780d887cf0f941f383a08fcf0d1c1d883488fcb045421e844307991f7e2d586368fb300145dd44af895e12da312c0110c491f5e12f829f04c1170617381b50b8206ca3e9c3dd06651f4620683488f9b16bc31d45e58996130c2f283c308b11f2e1ac84f682e30fd40b847118696072427c4707833e066405445e58bca1c1602389ba8bcb112c0cf803f033202a426184d5071e029c1848319045a1c140cd8001142a287c09c851d14520acc18e8a25051217920b9c199033a05ca382c04913cd199602189aa8c331864332417989360b940bc4701833e06740e48017007a25f237fc2a7053e071237ec00f042a06d237dc2b9063d1be623d80b88de70d841a246f193f609dc4f040ed84860eb407641858de609840c282eb0316102c37846f385e203f40c586f189460f4a377c1c7038a097413082e9048e0a9c136831e8ddb10fc21b83468dcb12ec26383948423084c106831e8417082c108831e81d30b5407446ab86821aac369847d0afd0a3614681c68d930fcc0c846c1888a11042bf46bf8baa1142355c06f094a15fc21b83a081df12740774485890a02e234ec437083d192e1de85288bf3002c0ec85f88c3711f41d045f983620b440d945f583b607122f9c3af072917c62ae8563087615ba2f2c40d0ac5173601185e50be9172615680fe8b8704240124033888e00ca077c43901dd170615082ca81fb0bc407e84a9031908d617884ad046a0e540c683b101fa0d1a165c24d05960c7a2dfc19f033a002c2df42218332067411045bf83b200d22dec19f0332067440c87c10106200a2d4c24b076614a41c7823504ae12b4053424b8766092c29445598ce21b122a6c0f502ba17cc339405f80be008c2d185f0826b0bac25181350311152659e8b51032e15240dd454b8aae1aa2283c43b0ac113f621b83cb0839135e15785a882a711cc3ec8b930b360adc0a944d3894e0bcc2ac84b6899f1124158811a8993095c06c4283839e13a414181ba89830e0434e43c988ee11f41e8400980121b02138c00904e1055e004815681df0024077406f801201ba1dbc00917550e9600485f8874700245d243a18012135a18fc009063d0e5e008807685270a4c43f4393908621c408f891c863720ac42c812510ad0c460e781b88617004c0d842df856e080a16bc5d704010a4e495811f1099088614380fe83fb18840d2417b872608e2032c17b00c907b602380908327190c5b941718b4a064a05fc3210ba501c62c3886c80d7002c110405180a212e2032c5a50a95006e2ca809c801328ac0048065143a17042de8323167228645b282df017e289a004c01b06960b5c35d8b4d0012086c18d830b00d607f4159807103fe0e044d6820713e6004c130822d037e06c2038c043052501ae1028065143a006c1a5800904360c6c18886bb035a2d3431f8171043227cc038806b0c3e068c0f6898a858307340dc422183b206c2032c01b06960192016cb830dd1006e160801b0b86170427a81c9005a2ce4004831b061608b41108a2313e606b431f89d306ef09940d242c18036170c2e084f309ea002418d830b058213f45cc8b850461006e50e801b00120c6c1858a3104590cee1c181d2862f07340d18b8703710a0e5c086c6814b09d4131825c803728ac052801b0566289c0fe8b4d0d760b7c14141fd8012086c2e185bf040607f40218205107a26b2141c5c10b7a02fe14187ac8037006c5138567050602fa00dc01b064628644e38a228037002410d84c9098206b431f85d71446271c1608459040a05c400d861b13e50b7e1918a19144e271c2b38a228583170c2df8511064a244205fca270b8216f43d686b90dca192c2a6401b858202fc00d83968583170c2e085bf0582006c2c3892f1266137c44c42c18b7e0ddc16084df1156162444b42c18b8216fc4b685891251029616080a485af170c2df831b06221444369833100220862052ca23138e002426d85c30b821324260831b062e0c441858459014a24fc49e82d709be0af41e48b6903ea00345db8230814b00242e085bf06360c2c1d08b690a7e18bc11880a506562eda16bc5bf0b7a246c4a1858912810b062e085bd144e159c4a382838b4a28820f6c1c9007106de160820282ef087c0dc402b8b9a0802004c02b005a28740bb85c10b7a15745138a21005605dc0e3802d06360c5c0db82830012169451c8a0116d227e40f681cd115e151c444428382ee28840e3821f13f906de2e085bd0aba00ac0e3856705ae27f40db86b90f0a0a0c3d641b78dde071c11981b7047228aa0dbc6e50b560a0c0db854b0d5613a2141c5a5050505de015817716ca0a2413a8a21143227f4191821f16f905de510827505ae17042df84c90982289c5158a230b4a15044e38b6904c6096422c8a1913e605dc1918223074626f41038b8513590b5e015802d0b8216f450e8a271456159c2d287ad0ace169411bc54d02f70fdc35e4009805a17042de88f700120c6c18b84df09ba224c35f88e082df172431b40c78d7216ac274402b944217042e1802b09ea0724279834b09a613041c7831b062228240bd823704320b5c0b78223137a031c5b5898b0162008c19d82dd8bda19ca16bc311005605ec18d82370432081450485c10b8613cc1a58b85137a0b7c023833b076e)) (q (ReplayFast.packedGroup 6 0xa1c12e429385120972148c2b7167508fe1af8405068d08ee0e6827703761ad420c42098bce03ca0f8c5ed0d8d07be20083ce82db11d41d0416b86c20d1a0abc1cb148105563bf80c682a70c8c2b8414b85ce1bea0a4c04d02ad02861d780a0828f0c840014131873a0552096c1f1062607ba095c3670fa504a624e84fc816b11cc05a402f85da00ba093c4410ffd049617c84ae8247111426b411f8876152a088c3c1099101b6240806c81db152427440c5876a0352061c28701861bfc12e40c3850e030612e8261059209ca050c3b10661026e1fc819680e30a2c12e406188f2122a007c00f042a06c2017c4a10a39005e0a38017005e0494095812d0332066c3a785d2805f005c0a3802f0242048c0cc87670ba500be00b81470332066c41687550252174a00bc19b002e20fc0a38199105e049c3ae85d10336005c3ae84d8802f051c00b806100e20ad40174071833e06640a38017023e1f240cd85bb0b6e154443f85090a1621c403c805712ed01860cf8199028e005c08f87c9048615440cd823b0a020c6a017c199028e005c08f82bf1052063c0cd830f099600bc25984b5084e10b4219843110f221d40b6886f0aa6169c05083990b32163429b848a805f06640a38017023e20a40cd802f05220a7414a886902da218c2aa80a100c20a4c415858d016a1c2c381870f00e2125443c855709da030c2a84071833e06640a38017023e1f240c786b1075a0cf42a8854509d9018618784cb0a72122a017c19f0332051c00b811f0f920afc414818f03360cfc5d4830110ca0444437802f01da0184038847f08e211b41c9832510e901c60a38017023e066442a886f09aa0c6403885210aa213bc294407180fe06640a38017023e130c26a8387072a21ca030c18f002e0afc5d4802f07321c3419f8915033e06640a3811f0f92130c0cd830902620304258805500ae0c6c1c9850f0526166c28e8070805f067c0cc8147002e047c3e482bf03360e9c1d683930aa214242868293063601540a94017828e067c0cc818f0336135418c819d10d620543ed8561013600bc00b816d0b7210cc25c80a105ca0184062892682630cfc23f891502960302062c0c509b614a208cc4730b3903162dc85ff0aea24ac37b850b073208ec45f4017805e026c2b0819f0fb6067440a814709a20c540c782e1018a25ec2b784db0262249c2fd84eb112e00f400b8992818b051c170802f013615840cf87db033a20540cc886b031e066c25c80a10b6a0314493824300c20e6425a842d0e1a24942ce8537125503160cc819b028e12e40a480a0805f026c2b0819f0fb6067440a819910d6051c0c7819b05fe0a4414e829502d605b447e85550142126c01785390a760a4c4928473085a03742ce81190e16015402b86b1117e0e4c1d6850d124d00be0ce8815053a05b414c889705fa134418a830f099617ec493848b005e0a4a04dc30f099614ac04d848b1255026e11f816d0a5a249429788fd033a205414e80c5033e1f6c04d88bf00aa08ec2958561028e0c54187827303420c94104891b0222197211fc52b033e1f6c04d88bf047600bc49385b70ac2067440a814709a20c540c7856f05c217ec275889712360a640888300818b14ac0cf87db013622fc11d802f124e01540ce881509a20c540cd891d00f203140b6856f0bf613ac3808896818b067c3ed83a7013622fc02a823b0a560c54187852f11fa09cc0d082c4813714ac0cf87db09a20c5418785050526026c11f8243112e249c2fd816d0a5e11bc47e409b8a0a0a4c0178501124d00be23985b70ac2067c3ed819d102a0664435814709a20c540c7819b005e0eb40b6856f05c2136c2b986d50dae219404d8399018a0a4444b816b09ae155448d80a10862126c2c8456185860b1c4958505117d04c612183ad026115460cc819b1092047c43d44ed8332066c0a384c3061212dc05084d1062a1584414819f033a13b4275803d0aa2162400b801d0fb915460cc819b1066047c42a41498aa21862062c017053203140a483988c33134418a8561033e1f6c0ce881509da13ac44b803d002e16264cd89970b4a26422a8c4d5063215dc29444b989860c2428e416d828e05b44944293828e06640cd829282db06640cd883082d7051c0cc819b1212219c090883a82d306640ce810082cf1aec5a6863482cb16942a841478332066c09e89e6821b15dc279407180e2162c2c4888080e301c4435406182ca0eb4121847f0602051c0a5809b12a201840b1810c82cb090c0b2402f848610cc14e82c7005e05960b6816b02ce0c0404d8951106900be1638473075a090c219829d08fe12e40b481650fc201840a2802e85c30664435819b05ca0b840508555121104464a8809b086204422d3c4d103320a6414a885510c614ec26b459989a20c540cc87130e1a0cf42a2853d0a5614dc41e455389860c242a984b681db0a6411f80170602186404d8838818706640cd811f0aaa02840cf87c9075a0afc2688315031e030c2b086a9105621fc26d852b14761664384870b10ca1ac42d380ec8aab130c1848555096d20f62cc887e822300641d58111107305140624619802e08fc30c8110906b01840a2810c9063212c08f887c9057047c239887e905306640cd819d100a047c3fb458d8332066c2c685890525209e1f8868c90330ae412f4817840e) (q (ReplayFast.packedGroup 6 0xe5440d4017898606740cf815f09a2005c20d8069070a0c5a00bc4c3099611640ce881d062e066443c80eb1226066c423819f0fc6005c0fd84d10986135412c81491202013406d88c700aa267a115c011009608aa2dec19f033606742de87ed00b21eba2dfcb47043e171c1598b3d16ce09822dec19b033a1fc40cf819d101201543dd458d87ea163209cc199033604e218bc15f13c108ae02680728443004c02681b0843b015441b41d38332066c0e94219833e066c0ce87b701ba1f1a0e9c04f027106fe1a5857e835301345d14167839606920afc167002e0acc0cc819d044206a407f827502be012c4fd89bb0cd219145a68b8882bf057c4d541a982be001c00889aa82bf059c0af81fb02e706640cd81be82bf057c026819f06320c244dd89f10442081c11589fb043a05cc18b8989143600341b586c082bf06640cd816702be04ec0fd415f809a059c00b8199033a00140af80fe82e702cc10387ce82d316344df41678986132c22c82210bca06640ce8173140a27ec0b3810101fe0fac1e58275043200140d4834b0665059e0cc822102e628144fd819d137608740b483eb01fe09d40b381d28433067c0cc80a7043202a20d4c3210c0104de1ac833280eb08745c7404d80ea04dc0268289038a06a412e4137826e07ec0268013176d076626181990336132c0fd8459037f013c09d413780ea134426184d50442076409b841d03570e541a4413780ea0c6418481370462070a09bc6b500ea01342df81ab0352001c12e813704ea06fc1e983eb13a21c140ce89bb1312287c1c2862b04461cda0ecc0750442278402680750442076426884c3083e13541c885bf0dae26244e886f1021216f44dd46f187e60fe451746d7930e26e450889cd141604241fa85bc83b328140ec86b507f2289235ac075044227820ecc0750442278402684d100ea0884261841f079e1c1436b84d507220f542df81d90b7a0e164c4810913a107664c081d9136904de02681a9026e097a19dc567050505d65028167870a287a03ac167007e01d4102817504c20acc36b8b44826f04dc0fd4175833e066426184d500ea0e3c18c8309045a02b450f81751375086610d833a82cf130c26a8075071e1c1c10286d713f6059c4dd41fb89860c3c2658309043101d650f84c3061e132c18481fb00ea013c10cc2bd08be005a03ac075137507ee03a8319061208b40cf8199014e26ea03ac0750986135403f83950fa2130c03f82230e0a081426586f708b2005c15981fa80eb08642808074843306640ce80ff02eb09d4111807f0e0a08140ff8653167a2dcc4fd40758612130c25b822309aa01fc1ca8319045a0c540cc819d051e05d4408885d11a603ac4f0404d833e066c187831904321bd4008804d00e905d618a8309051e067c0cc8175144a1bc446a404d809a130c265845f0d691bde1918a148deb0c3c18c838104311b5e1908a048d83067c0ce80368d6b005c26884c303320c3c26a830902920af219ec6c102460d6419e85dc85db1574156c2ed057900a615680288d63110c08a46a983ae07122acc4a50839093e1a684e90ab2065a0f2c01303ca093c01e45bb85d616ea32ec65d022d0c6e144831b05251a461e983d1086e129420f466f88820f3a123c1c5048e071a335c2a904b9197621e8443079d190e21d833c8c6b0db400683348c37094c06c42f1809a117a0c3c2f10206061a2dbc2d509150b4e13785b6849f093c0d840b985a602e22dcc2d30b711866151894c8bff010c2e341d98c56195413a85af03b209722fdc36309ed17e623a84a10741177600981b284fb099c13e825c835f09bc0d745c98516158a11cc2890ac508ce11982388b8309ec15480fe8b770bc413045b989022eb22dbc5c104bd169e22285228b3b046c07f459b88ea10dc24e83a081df0ccc19a80ef07a115561998331086e186a020c0410aa9166619085d08b1b0c8c3484069801a01a22c4c44b028115f60f181c48aeb0fcc0a9457384c6039a2b8c5770a7d02de02480b681af094c06b4561894e125a2abc21d153d15565aa8b728aa70424079455189de14422a5c1db036115260218a628a77088c10142df80920b7a29cc4a70a3914de02281630a5e19521afc35f0afa13ca297c61101e9148635e83f702c901ae2df806a83b3042413180e480d717e437a81d900d607140d9824505de1bfc18f40098dfe0022285c2ed096d141e2a1853f0556141a138c06b0dea0914138446f821211ba27ec10901c913b61c6838b0741135e32186688993010c53644bb869a04240e78024878f0f5c1e344b9854a15ba0c4c2eb031112d62ee8590870f0c8433783868967010c1038b5e8963081c5da44af839605be0b781a4892b011c2e9447f8386071c15081f488e718541bb446f81ca1f341bb44478c7e0dda219c64d070d10c621e8114875b12ec263838e822706fc0898034874f0c041bb43938512157a17ac2f503110e1e1f9819686cf09e40e341138226045c223803886c3127c36c433f881e0d1a03bc25104ae01da19ec2ab0add01ce0cd819f00e50c6e16482608603178431e42ff899a107a15fc2e7057d0bf61fe86ed079d0be6167848a85c31af4084866a858b1b84304427f84fe17240e242bf85d2071a15ac5e301ca0424520429d8916144210bc2a3022d083e10b820f063d0a66157856e852b) (ReplayFast.packedGroup 6 0x8562af84a70ab9035e1c082150b6a1bf2018c3bf0062035a2dac30b00260cd436980e9061e14420cec14d033a079c18542d9869a073c16c86328b2f0a1c08140958646025200ecb51003a065a1d4c34b0981007659e860f01e600740dd41f583ea04b415081c682b70ea4270815b0b2e0d3a2cec439077e057a20fc59d083d166e10382dc8a4b0f540a9450b894e142a120c2410a49094612885288af311dc24e815e8ab317f43de87b1011a1ed22aac697057d154624c845702bd14ee1458139082212ae017856285270a4c14484aa8a73127420f84c508bd09a6134826d029908ce16682230466194a138c0b7056e09c21b4c4c107021bf410a800f06ca0da431a80310b7201e228ec2a90d6d036e1c084c101b6184a286c1e906d604a216ec177167e0b721afc35909e60d7c2bc831488d70d6423542f581520bd405544ef88521742276c2a504b90b2e27682cb149513b60e581cd14b9135614384c2888f099430481cd088e1b82268c38b06aa0d0a265c5a70fa6148a264c441024e1b9c12e44c384ba12ae123826088eb0f8c1e842bf86421362123c2c9057e091c23a449b809a0f3a24cc3d307a2121e203848587c2057a00dc01b0c1111d637f814c826f004c09b410d866604341dc819e88d70d1c1a2820f0365114e1a3855906891126114828c85ef078c14486af038e0bdc2f84445851e07540a64443860e0a040f942f785ee078c28e8539093212f414483930bea1abc2b74429809213220f1c2790d5100e60f18038884f10340a4424386921f9c24f84750dda057a0cac1950485109624f83af02bd106e24b84a1094e0f320dac4450a7906ce25281fa82d700340b5807d02a21bcc21b847d094a083c0af419186b210341a3417985ce06d40d982a102f102562e781908073070c1b5800d013e00e41dd8007012a018c06a41c1844e07021f3c65d0886085c33543b78702027a166c0470a7505060a0813b059a1212063c567018d0b7610f86e8831f0d141a383af031d0b6616e8024831b029c16c80ae827f04ec0c6813e87571f7c27443a5881e05221d1c01b0a650e861c88acb081e2c4a1c8c40d08222b021c2c0590c3d05260a483d286db0d243f3817286c30a1c0e3431f84aa0a840a6430386060c3411840d58492035218cc49f07290c5e1f083d0862b2dd43e582af0cc2199a163c335084a0cb200bc0170d5d04661638118861f0954277864a85d7046c0af82a3094a04120c6c2eb03190ac622482b10a790c2616482e902990bbe14381988363004c0e181c50bba06c4177800885e30f740af42e58642193435942d9876a186a169c52306da104c1a442cb96120744576402d840e00b214bc3b909e5061e0c3818a84e319642f5812e8497176c3424243884e161211fc3490fce127c0af404d82020414221804c84572ee45a4840f047e127c10687e708aa057a110c04314e1087625184a907a508660de8b8d01e906de15b81b683c307740f0814c8423121c16c8bac841f0ebc1b18330841b0f3c1b083d284170f8c077c0ef079d005e00b82d281df005c0774009802e00220fdc0170aa9076600b85f883a7005c2cd41bf802e09c20d5c01709d906a600b820e833f005c1f3419d802e082a0a5c0170295066e00b82108333005c377418f802e1aaa0bcc017059501be00b806e82eb005c1db4173802e12aa0b6c017074905a600b83a282bf005c1d0414d802e0c7a0a4c0170692127c3f383cf05fa05b209cc28b04c104a600981b10da6143427b40e1841a09540d840db8dfa003c10a80e90aa101ce080804d8546046a00fc35b067d005e0fd819b033e036c0fd8017009e01344d58073062e067c0ce89bb01c228140348989070a02cc38a87b30b8e081c2d189f1003e072411040e183f6005c02789bb09aa26ac03984c303360c641848321066e172c1c883ef0462287c0ba82230cf208740f6401783f6005c1598138802f005c0398321066e2d3c26184d5071e1c1c50f82231375005e00b81fb0332066c225813a80e71c141158664802f005c0398a0481b700440d4407387d601cc26184d503f6013c0d540738986135403983950d5901ce1f5834703f6130c0cc819b09962edc09d845900a30ca41e7401780a22814382804d033a067c0348017062e130c26589bb070a036c07089ab00220bc403940e1833a067c0348989062e0e140af80b30e2a1f043d985c7081a04a410385a313e206fc01040db83f61344261819f0332066c26a819d02921fdc3e1880d00aa26aa028c317033e06740288a0500d20e12028ca0503f6005c0e98173009e01fc08e84d1062a067c0cc818f03360c3c265819d0152029c01780510d361fd440187c10cce2094245856f176e092c2da82e502f2208c4108013103e241416382730486204c14b845280a307ec027819f033202a40b981d3005e01fc0af840d02520d0402689d1170a036c02889aa81b715fc1e181fb023a0c540cf819903360c3c0ce87bf0f8a1ee43d887af08da10a4070821902f209cc318852b0d2a0f62028c1fb023a06640c7819d01b6053402a87fd101e202c40385b5093605e421483ab00a1036e0fd811d0332063c0cd819d0ff61fac3f987ef0b7a16d424d817908520eac482858308d6140c3fc401783b2005c26184cb08b2036c382816881b7067c0ce87c30332201426184d50106))))) (q (q (q (ReplayFast.packedGroup 6 0x29a4084871480b7016c282871a80ab02d4252809906820cc4260832d01520ecc036838b000a0e0c0a880eb081e103409f85050172037c02a80570f05037e3ac80590ea102d6252809906820cc4260832d01520ecc03683b507160e6c26380050706054405a80eb081e103407187e5092e1d5c3b2875d0ec6037c39740eb864629dc52780b31525038e207840d0fca04fc24b80b900ae1e643c9878d0f2e1cfc06fc5870032296205cca6d150229fc53d823314c502d604c81410e3e1c9438b872b08ca0dc4344870b023202d429585870b160fa4396871d081a142a054c09906820cb41ea86d309820cc4252838302a2050419181d3033e057c1f0848114ee2bc45278aa916360994258800500020c8c31b863d0bee178c27e8b6d15862b7c09d87d902c22a4c059808e81330c8c1908b0b02820c8405c809906f203cc526861901be0cb419a8613022a0ec41b183bf006600140088aef01f22c340548a7303a22a44059871881bf200412e40998172050404c83e102be102c1f34099817202640a080df058e01f40ae825c81bf02e40f083d081730c8455380eb01c60c8408e83e3162a058c0798a4d02120e8456083910172134c09280fe81730c841bc83350022131c05c85a5161d02e63d180df01ba1e2405c876482c70c8458a83e30282057c312837d0b3e29cc16384750ae211ec22a8b13161e106c56e85a5028a1d9208ec0eb01c60c840a08b11023a058c0af862506fa0b1c309807d15de2934132810907422b041c881b304ea12bc1438afa83670c8403e8a4d02122b0458a80ff024a2c3c2d287a301ba1d941e8842b0df1058e190837901e60cb43098a4d06960d8c5778109161a074413283690742056e2b383aa823b0c8407580e302820f841e5815f07360de40798a4d0212042c1d08391023a0d8c2938662823b0c845888a03140e050458685670a461e943ca846506e217642c2848f09221eb4092876a81e70de41b2800d066103ae071832106460fac204849d094e12a4172840b15820f441f18b11154e042452680f301d609dc3b68afb0a8e00e4264876a81e70c840068aa707aa03cc58684c90ace10643c586e30b2a14cc131826504be05e457740f386420034553836b0072143457d8aef04ca05bc0e4803a81c70c84553814101e6038c1be837902be15e420483d109920f8c19284ff0cc5038e079856506421cfc0718743065a0cd43098469069600345778a4d023a1d041ce83710d121b540ad8b0d03a213a40f8802482b7136c27884eb0e6609043a3411d875a01ba071c73f01e615941908a03140e05041f080e30e8201bc252834f066213040af81b30e5d01b603686270a21038e1ce832306420fac1ea83e107961d14232848d06e21a042ec868b0baa16141c4845100fe04741cf80e30e5e181c0ac83a9078903ce1908a03140e0c8c3a4815b16220b541f083cb0e8a03cc39f846502c60d3c3a0848d073a0dc4340868b0baa0e24228807f073f047409081850e610d3e190814100de1294260815f14e60ed417cc0570e29058e39f83cb0e8a0f841ea814101c61cbc303860f02c61d0403784a5066213040af81b380da189c1d9851082c71194191832107d612341ce83710d02176434585d50b0a0e2422885690742058c07840f38e92056c16a83cb0e8a0f541908b111406281c19183eb06560de419281fb03661cf42448409094e0b942058741085e1d342b38ac1073e151c1a780f30cea18342c8860508ce038a16ac32116221d0c29685310e961ce414f84830b6d0a7e16a861304e60f4414f82f904c1056e19083e30a7e167c0ad832d07a21cfc24e845f0c5e167453986270e2a015c397415b82820de42bc847482830c8c19084cd084210e421d8437087a0ccc260857f065a00340a08a73149a2a9c585840107fe2b0458981090e861cf4201853f0a12143c31387470e6a1cbc0ad80550e66186c38a44038e920c8458885670a5a14c4586874b0e72142416a84fb01ea09ca0a0c43708720cb4199800d000a130421e84bd098a0c8c1fe84051552293c5618109080611640b083230e8a050456f815902421cba201c43d064610e421b833307fa2aa42028ac3001a293c0848403163a1cc458f81250b7b1d342a6c5a516310b9658e84071625054e0a9865b05c90d4e5c7809d03f20d4a215c261059209720ebcb790c3d07560ea81d70299044e13c81128637170c084834b0cee03ca152c11f054a06d41a34075839a01d2184c42b0c650ab613a84c2849f0744127423986360f2c1568238859b098c5b042a786da156a0eec1dd038102561f883d70129086613082b30599078621e8578837b0a9c184415d8552046a0a3c04f015d03d615082a704b9034e1dd80d2811707840e140898086174a043c321010e086407a854d0c22022c32a40878642021c339815d011a02245b140879702051c04381bc846f159c11b4233856e08ca2a1c5e309f90dfe1bb86150d190cbe1bf832e88e7123425a8130878f11cc1e345418caa16bc27e44418a82150c22086e681db0d340e785ab01d916e621f81d88b6b0034353835b014206cc1a240a1814219f21b4c1d1034900b6021802c85970edc1b441a183420b2a138c04904e111161508444836f01240db455d8b6a180a221c3050885038600980e080d7002c035442588ee109217cc47905f1) (ReplayFast.packedGroup 6 0x293c58b802b06422c2c09780d301d6017c0e4805d0a3e1b3427381f10045017e191806d0105017609780d3005601b40758723011a0c943908423064e0d2c393832314ee293c58b8a93142e284c1908b0b06de00040e4802300be17a42f0823d0b5a0fbc362805d09d211b41618349070605d404780910e4a1244171812108a21a9435083990bb615b41ec408d80da0216191802b06420d1c585408381c61c62036c02b07a601b423b802b06f204ea036c02b07a600ac042815b0262128c097810f08ee0e041908aa715ba04bc5488a7302b201b40a2875b0106023438b80d50ea504c623b813108b502160ad832106f629cc1dd83af097e131c56e812f15222a9c0ac81450eb61c5c041808500da1b443a9415b8056056c1a341558056199a098c47d05e104be097802b0262055401583cf0261056e19283ce82ab0f7421283d282630c8c1908b0b02620506015834682630c8c097832116160d5c1be81aa825f0c8c190812f161600ac1a4412f825e0de41e4802b027504be0988379009605041e48001064200ac1e983cf08960c941ee834302be2b745398aa7043a2c540a282b7015a04bc10d85b10cae2d620a0c36f00020c840588131009e012c01583d3079e112c192834315ba29cc5538b15028a0adc09785ef00b904c6098800682770f4c1e7845705e104c6195812580560f3a091c00d176d047628c85170f550466191832109260fea08bc02b068504460a2827082171d1c3a685150e6d03e6006800681c707440e78af103622bf206fc437090903760068439086e0cca067c00d06ca033c01b40d18a0e11e423a402987fa103c203835b01ba057c068802900d1037600883e1065d036637585e70aa502f6008800d01d502e6191821f15f902d605a87a90f2213843bf40b5816a1dcc26e877c816b138c26f878e80af2a8c5458057148902661aa8099065902a6155866081330ebc33e406d86422b745538a7302b205143a7405b85ea036436783070d85015e084855880ab085c335811680a7036430d811106261a1a015c09902820c8c190802b06fa0e041bc857902be122420984a5094e12a4172840714ee014c58d834506b20d6c1928b170b4e293c2b3879d0f4a1eb43b580550f4202a42318785089e1b3c35187290bbe02f4041838880a702640a0802b06f20df40af84a5068a0c8c04c814100560de41be815f080e1054561841306420b941ac835b064a293c029853f0a0600aa02ac3230a9a1eb2029c323162e0d2c2b285810dce0abc0e28afd04ee0a0a015c0990282054402a8053065a0d641aa802b081e101c206815f00ae167c283405788c210c419683230b4e015c5578ab11556159c3ce87950f421d241ce842d06e2092c1ed4057865a169c218833500220d2c309805700da016c0e88b23158a099408487430e921ce4296829f0e9501b652b8a5514a2159c3d0874901ba1d8423d83d080af015c5238a5714aa01b4528405780ae016e57b8af3157a2be42b381090e91015e02b805b15922b14036c15b06ed016e08485c30e7e1ccc2d1861b0c6e1c540d1837700b229f202bc32107422cac1d385c280570264029832d06b20d2c30981510646293c58b8aa915e207440158b1b06ee18dc2d185ab0b8613a45618567082e2c72015c099064605445278053065a0d6458b861315e2074419a801114ee2aa41aa834b163e00ac24e845908f6016c58e8b190ac216943cc87810eca186c02b872c80b7026419184171586170c1808816805702641918053163e0544527832d06b22c5c3098af103a20cd40088a7715520d540a0800100b6105c2098ac30862057c084859f040e00ac3a2858b0e95016e04c832300a62c7c0a88a4f065a0d6458b861315e2074450b8a1300aa2c7458c85610b4a1e643cf87810f4e1e8c1ce803308ca12343a68371085a12d2029c09902a20504191832100b60cc41aa8487149e014c0cf8aa90826129c172841515861ac458f81090b79014e03680530132016c198835503a60d6402a815102820c8c1f58a4f162e2c6c05a80b9067a047c2b7812315e20c1418981c503a22bf41168b19043e1dc205cc32306b22c5c0a88a4f142e284c029834b07aa1e943ce879508ca12341ce81310bb2161406b8af103a213a4362843502162aa205ac09900b60cc41ac8323162e05445278a1714260d540e98055028215ac2b38b1d082e104c561815f08c22aa435881090e821cfc3a2839d08e501b604c805b06620d540e9835900aa05440a0832300da0cf405a815f08c20f842408aa914ee293c58b8b1b0172159c58e841715861ac42ae81090fd21cbc17c873e81730c8c3d2879d0f2a1d84246839d06e2051435f8680816b026419183210912104c25382e5080e29dc5278b171636159c3d287ad0f3a1e54232839d01520dc43c286810d9e1a2c39480b3071101b604c805b06620d541ac834b00aa05440a08323064201b420982e5080e0b4c53b8af1149e2c5c58d81d10ace13a43ca81550d8e186c31f83850e5102a61918519163101b61ea832302be0f8453b8af1149e2aa458b8b1b03a209941bb86370c7a168c2f1802316da03ac5db8ade80b7015404c83290689015604c84a506820cb405484c700aa0f2c22c405581320d0419884c1065a02a41d9806d076a054419180b500aa1c7c38b805b14ee299c51e840f0fca)) (q (ReplayFast.packedGroup 6 0x2b745868363027501ce0128321004600f455383e3162229cc03984b115de01742ae4073804a0c84017805d000218e45a681ff040a081c2ae8aee80df00941908023007a0f8c5888aa7005e017400086d309822bbc53982070cbe12c2036c0250642008c01e83e316222a9c131826515de097412f801302f100f60928022803300ac00c80230d360f4c1e783dd03b200f402fc55b0972158a01ec0250642008c1e98019079e0f741f0815f093e076402e8aa7013e156c267803d09d617241908a4d158204243a387410e9a144c587403d80460f3c1e9801907ba07642b18275004a0c8402e809f149a2a9c34d8b110da62bbc13284af05262bea00cc023079e00641ea8025064201740118aa70d362c4401783630da62bbc132803d03920ddc31b863b167a16cc0dc853315f615941c9403d8a4e13da00cc3d5099a0e6c011869b004a0c84586801907620d94526803d00be0094190805d00462a9c34d8b110a8a281c501802f07262bec0e783110eea1dfc3bc87770c9219042b584930232178c310869906ee160c57784710ae6177201ec34b06422c342668aa7005e072414c839315f60c4432485e10b862b04145855e803300941908b0d07aa133402e8023154e1a6c588802f0da62bbc132805f003207241bb8637167a0b041c98afa80330094190805d0da62bbc05a83c10032041c07285af0c760da43418a4c80330c8401e8a4d03a21c643b980190e65017e2b7812709d90166207807280a3046c08a82a316f5009602f802380ba0c8c1908b0b004a01640288af10da60d6c1aa802301ae186a011c32306422c2c02e805900a22bc4369835b149e0d2c58b8025016200bc000830b01c6081401181ff169a17a202cc32306422c2c1ac808480a30c8c1908b0b00ba05441918b17004a02c40178a4f03a201641038a77002213041a580230bd22c7c5a682df138a2b7a012c32306422c2c02e802500561a9c3338a4f162e01445788059040a081c53b804b072d0166017800103ae07fa028c323004a0c84585802b163201743538a4f005e000436980d7069629dc02881c90aba081410981ff05ba194c57e85a303aa08a41468aa90b862b0a028c32306422c2c01580d714ee199c58b8b190d4e293c18581b101c6081416e8afc804b0c8c1908b0b00a203dc5278a93142e01740158667162e038c3ba87790e3202f407580bb01660cc419a837506960d542ec8349048601641ca877b0ca6122423285a3032a0092028c085061e0c8c1908b0b00561a9c527808506960724549806d01ae03ac2e2805080db0c8c02e8321161600ac3338b170d4e293c042834b03922a4c57883490706014405e80eb00b21944310861f040a14445d7821100f10166191802f00ba000410181ff040a2ebc58f82b715bd014601785cd03d900ce1f1869b00de0cb2018c01100f500be0188321005601b40798033079e035457d802f0d62200414a402f80620c8406a8afb005600cc1e783d507a6016403680f3149a0144577869b16222a9c132808d0436165c560810909fa042c2d7802f0c761cec0fb81a680db00cc046805900da0f4c1e783e107ba057c0ec849f023a1e6a036c03300b2145c28a806d0f3e0f4c1e783dd03b101b60188033071e127c1e94051806600c4046805900ba0c8400986d30c260f8421f8aa701ae29cc1118a91176e2b740ac81450ebe145c28a875b0eca0ec40b9403380620c841918b0a806300cc018821b03860242019c02b043600c40e1805900ba0bf40198051066a0f8405c81ab069100ce02e802b05fa086c01881c300b20cb41f08343035602e2018c02b011e086c0e3834900620e3401982f3051212da019c32300561a9c0368a4f011e0d1c10d808d00b200cc554810b02120d84561406d80560d24018834706ae01b40d54031811e086c0e3802b068e0d243f3835700621a9c046805906460c643728395152629040b983cd0066020c543810b02122a22018c05900fe08d401886e502e6034c28a872d01021db2069c08d0e4e02043b440b98446087c547408f8122017401586a70cce04b4369835706aa184c046805904360f84019815f010603545248aa5157e04241b6810a811b02e40478329011a00ac1e78090811f023c08b808d06460ecc0698319072a035425283d315f9035610f805881a7023c046805d01220cb417e83e1035502e602e8331011a01741de8335087e023c015809107c2057c1a4849f0931024605c8058811f01640468321043e2bea026c40b03060132046c02b0436070c02e83230642072418786d3068e2bbc585869b16222a9c13283770c7a178c196833107aa00340728a4d02121354560405f8056052202cc05906422c3a02cc05900bd0186103811080b3017417e802b00b2184c1f0823f07a5016610d815502820d6c0158059011a07d4186824d07a6017434d80610a21023610d8155028200ac047808d1641023e34d84270b4d02360e1802b0d360bf409283e1054e0f5457a8b2716522ab42238b00810701342568bb880ef0f842438551041a0d0a02cc21b0106055402e802b09a20944294825504ae03840a881c315ea06843b787750e32016453d8011009601da041c05f00560d243f3831907a501ce039810480db0f841e7405f86462c6202ec323064201b4585815500560c8c036832116161a9c1c0832300da) (q (ReplayFast.packedGroup 6 0xa141f383dd00de09ac0a681e506ca16e402f404d95ce00e456f801d0016005c572803d15c200d403f403d8072143400ecadf006a0f3c1e9803d15ba291400e805d010e01ec55d827515b60134570869f0c92178425d8aa2809b007456f8035010e0a1402e8abb007209f45228aa3000200e456f8035079e0f54009806f04c609ac2a0819d0851007601c8ae7003a2b840268ae500a62b6c000803d15ba2914570834d09aa2aec326809a80a700f456e8a45069a015c19d404d84de1abc12f844105ce168415e401d948a00e400e81db0bba098c03b401d95ce2b6c02b8adf00722a8c01e8add148a00d41e783d5002601340378abb04c60fe400e404d80ce2b7c01c8a4515ce004c0958adb006a0f4c1e780d715c629b457486d90b4a12fc250804d043e014c545822f01661f5201cc03915b200d456f83cf07a601ec56d806715ca021c13a805515c207345b886410c42020a02acadf006a00e4043827515b2019c5728055079e0f4c03d8adb07aa0dac551826502de072404284f8810f0f4c255826080bb14ec1e9405595be00e401a83cf07a601ec56c8a4500aa017455d407b851208e4130405d95be00d41e783d515b6072c0338ae5154609942374055879e01c41458054807301745738ad9006a00f456e8adf079e0f540338ae500f6291401c800d15c2001c551803f04ca18242cc86de80f7019c5728aa304ca01de56f8035079e2a8c1ea803d15ba135455d8543057d017656c8ae715b600d456f83cf07aa019c572805d00ee2b8202ecad915ce2b6c0338ae500ba00341b58aa304ca01ec0e481eb02de09d4060407b95ce019c02e803b056213e2033cadf006a1a6a02eca450396015c0dd86410c4200d456f83cf07c6023a02bc03515be09d413b8abb079e097402ac801020500d601a805715ca017402a8ae0806b0a4c01a405580020fac02a854f15cd017601a8039007a2b7401a84d5157601541f58a451546042410482be80af00f401a8adf09aa14e423a405584ea098402e8035806a015c570803d15ba2b6c1f58adf00f62b9c20883ff08122aec0338ad9002603bc551805501be023452280cf010e2a2a033cadf07d62b6c02b8ae1006a00f456e81cd16e2019c320834d0c422914006820b011f2b94041c377154501ee56f807b15b2004c00b8ae508321b8c2ca80ef00de0f54316407b95be00f456e81cd16e2019c323834d07ee291420c800d04162b9201ac05704ea097401a86af0c8601ec0418ae6811b042416c407b80ae2b8456f8adb04ea00d43578ae5007a2b7412e801301de0f5413182770c122aec36d840b01da037c0798a44806b00d4573805704ea2b6c12e83eb15c22b640e6807b0c86020a01ac3eb00ae2b8413a8adf15b600f456e825d15b2073403d8ae5085608ec2b38abb049e2914006800704e603d415485c1006a024c0c2407b95be0974131803d15ba0f8c077800d034a0c24522405780ae2b6a00ec4fd003a181a02bcadf00ae01ec01e8add07d6023c56c801300de03bc1358267011a10442048abb01be083c1b186d307720eec2fd84f303ce047c043814d04c22a2c2dd82e90159023656f803d15ba01ec02b808f15b2004c03783eb01520232047caa315ca0994257816f148a072403e809f06d613dc27c83b9023e037c12e84090151015e03d8adf04ea09742158261011e10441ff8409157601540c480830af609cc00980ef01be083c1b186d307720eec2fd81e903ce06f40568056811f09d456f825d085601ec57380a904ee2aec2058adf07d6023c00980ef01be0d8c14b86d2811f00f456e827301ea0afc27c86710c45023600082bf0d7219c459e81970e2206ea042c56500020e8a03dc07b15b20206009801680f72b7c03d8ae708120f8c040408388560bb413040818ae20f4423c845e80f72b7c1f18545007a0f4429c8adf07c60f4403e8a4503960fac01e8add080201ec13a806706960cb41bc857880f70f8c03e825d085609840ae814f057900f656f814900f600f45708adf07d6103403c8ae500022b9c26182750a9d01fe0008013079e01bc1ea8263003501ee56d8adf007a0524000840d15ce103c55d827707d62b8403c854f15c901e6206840707fa0f8c068809902bd01de2238aa2807b2b7c0c88359007a04dc00986d307c60f7403b83b9041e198c1a1403d800208ac55d8aa302d629140c88ae715b200f456d814907d6130c13a82e0807b09dc0e5803c80e7004c235406f84ba05e412f4015802a01b613786af0882110c1438445059e097a02ec24704b900f60dd86490bc2179c18d4031829a077c147402b94d629d41fc8a84804b00045c74023830e040200cc5d3000301b40128321004600f41f18b1107aa0064589805d00de0d2c1948001040a00ac58684cb0ace18243c386db0b56139428f802f81d21442015c06f004a0c841b18b15005e00c40158023007a0f84012832105be04ec56e403180020814039806d004a0c84011803d07c62c4455383d500322c4c02e86590ca2178c2ca80e70a6a18240a18593161a00c403c8511013e012c099400180e601b40128321004600f41f18b1107aa0064589802f000207fc32886210b2a069c3048aef01b62c32039c06f005601b40128321004600f41f18b11154e0f841ea8019162600bc0008a7300e608140ff86590ca2178c2ca8b6d0c12) (ReplayFast.packedGroup 6 0x161d2805100122e140a482fd018e101c06a849901be15e419a832d000a0d0402d4051801219fc1ad83e107ba0f9c0d580cf01be0d0a022ca57159601cc558401d84de097c35782e700390106297806a806b088400c4033956601cc56640298296003a012c081014a01ea011c2d700cd007e0218a7e803701c400140098012006c0098023084e03bc105806f15122a1c54d80d107aa0f9c54c8263152a182402c82b50dbd006e00480130046007c105806f084e03bc5648263159603441ea801b1589007e0048023002601bc07782630a3a0f5402c801f084e295c55880470121007e2a280d10012004c037826b00c6004c10580ef07aa01bc1318067170219b4581801b15fd00760f181bf00da0072004c00903220342004c0090132002401a8a99152a2a5c2b38009153a01941f58148801300a4056801f00520d640118abd001209dc57a8041098229ba00fc00900522bcc57a808b004a2af40e7801f148d00a600484270052034459281cd004a2ca2014c42701a200241d28029158e02d4562402984ee0252004c3370052109c5828149074201f4001803300a20022014c54501a200a458080670bae2c1c2d28aff043209d404d8035160500a62a280d1006a002401a84c304ea1354014814907d61514001804500fa023c06c40ad884e2be204cc427153501fe15b807e811b06d427a408b84ee0232031c4c303620a040ea400b8016097202cc35b02a201a400383bb00c61b72011c01f081e1f9c5dc802305fa1b9425680db0201014604c803480472ee419f840f003e0bf402c802300a202b408d40098292130c20380d301160d141ca85f30dca0ecc00440d38292130c140840701ae0e542f986e50766034a047c08f15aa020456b407d8292130c1f5827500f901b60ed806c80630a8401840df87ba121a06dc2eb022900ce0c8803281a7034c1818231048a0a72069c1c303ea0c34126829c80130a04069825f0b6e1444004816d0385036606c80db01022b4c53080731571036e5688ab700e6297a06ccacf14ba01cc55a40d782920ff433e80d58aa2115424c408b89860a0413c814901fa101c1fe84d506ba057c22a83d1090204f409f82b90296001404582490225034e13c82b90296122c288824d048a070a02cc01f05fa0164256816908aa0c5a04cc6670cf60f8c20380990729034633380338cf6101c37285f3072a0ecc0198314818f0e2c33e40c5839a0002060ca7916ba2942024c049000502f60e6809c8177004423540b982c2162205ac1cd004902ce51f80a914b502b6182818a8153087c016408580920212050c21f012501c602480188077072404e4037840e01c2014c4c302920bf4006835b000e085c1a280370076094c04b80290189027e113868e810f019c043863f05660694131825a804b0894012400180020d4a00dc00100350276000845c811300040444075800201d204dc001046d025600084d681270004327409180021502047c0010a9d02360008192805b0004016408780022d3a042c0010b7d020e00085fe8083000402040818002148203fc001168d01f6000853680f7000425940658002019203cc001063901de000862880e70004315407180020bea035c0010ca9019e00081ac80bf000435e405d8002027202ac0010d7500d603c869a802b00042e8400b88560af418282728007000c01a800b0362076c17b400b95ce005456e800b006a004c02e401580022b9c01a8003036207240ed8ae1002a2b94063834b031e1b4a00ac003006a01ac52281b103b6005200ec1e3003900d600182930002002c5738ad900aa2b9402f8ae1035a18fc2b3806715ba00d4522800d00b9019e2da8a4503a2020a02fcad900aa2b940058ae700be2b7415f8693104e2a8a02fc00315ca002c333835907d62a8c1bf81c9038a0a9427c405d87e2054a02ac00115ce015456e800b07e2174c0a980110851015e06c816480ab2b9c02a8ae10b6a2ba40008ad9148a074400581ad0c7e069413181a30d760dcc2f684d900060a545518abb15c60fd42e885c303f2169403284dd0a350156001800b07860d64177845307ca0d7c27f832c80a7097c12e84410566164c2c7403f8002070c0e2821b04ea05ec30b85208073000424a400f84d2097a001c001000600e4007805309b20b2c277400f948a003c000803915b62b8c06b84290b8e2cf40bb400f80062b6c0e78ae1007207241858205001604a4007834b06b210a456e8599070e196455d8201056604e201cc0010072000c005803f1576014c56e8055069610ca02ac03f1576002c001803900a62b741f9800d0a4a0cca029c00d06b6014a01fc00100062b6c56c805515c2073401c800d000e01c401f82cc80ab000401c816b15ba01f41ea80030016015457284d90d261b2455d813900e20a2c1648263010a0bb202ac003007205ac56e807d07aa0dac04f800d001615dc0868215051615d455d4053868e028420981fa8007000c006804d800e00fc00c400395ce00e40408ae5009a2b840098007007e000c2ee8603049a07cc150825c80070004005826315460f5c00182c4809b01cc56e80131546002c04a803d807e001a01cca4515b2005c56d403587e2093a00ec19b035d005e00081cb0d72027459e8621037602940b3400b807200d456f83cf07a600740058017007a013413e805d010e)))) (q (q (ReplayFast.packedGroup 5 0xb401f8051017e011c00a8043002e031452083b70051010658c807f163d00de2158261020a0b6c0c082bc805b00b4008800d008100b65ad8bb7000600b4026803f006e0142026c08514f5010601f80510032010c51e80a114f500fe009804c8067010c539403184d62062016c049176e0052014c0c11529009610f855680430014031401f800a1a4200ac0470a91001e003800980720064024862f0a91001e0038aa9000e2c64010800700a200240018049002900260138293163e2c742d28067007e017c31f81c907da0ddc0d28b1b04c6097440c8053050200c2003c0090006001c1498ab1155a2acc2d2844d036e01bc10d83611541001e010800900a2000c0248293000e113415b8061003e00942c68b8514fd00965658079158d007e15b844d05260d8414384490436089c0e2805b05be072432b83c707da2cac1a88b26800f0a4c596801f159a0fd45c280070059007e143804080130024013829315622ab45598aa107ea0ab4040400980420144149800700120a4c0138033170a009400c82930086007c0368a7a804b0a4c5298a3d14ae0fd40124009804e00245c28a688013009c0388ac9098609e41408029044e0022019cacd165a0fd45c28123005b2a0452c8043005a187401940218526008402b8b0a80e3099403d405780e200845778057161e2c4c56083f5170a0094539407180422c52020c1c7038a086c0e48086802b2c7c00a8659170a02dc1038a768043006c0918057008201445548a4f158600841498b1c804300845c28a76804304240278043010600b4010829a80830104027805701f22e1403883f3017e010c51e8a79069a1552038c08914d1015e143819901850106028804f01f20102022ca8114fe020453d404180e20a4c04f804f170a01f40208275038e071410d81c90119010603b80410436022c1f9802d008a29fa020c1c703860d9c0a581c9011e0fcc020801f0086011653d8a3d00ae299a020c0410089023e5658aa115920fc41bf408d81160fcc0168a6706fe29f203bca5915022b34559810900860fcc03b408b805a29a203ec199050209e40144073811a13da038c2870afa0162020c3f5008202e42c6406f856e05c2013cbb700b20a1c0be8027038901b61fa82ad00ad01a6182806880d7115c1c74069862609ec02d406587be07ba031c3d10d3a0f4a02dc26904b9009e01380fe8043168c307821b00410166143817d05b609fc36540518032011c0218051151900861c181470156058405880f106720082005c00b04c101465c28a6e807706340e140098076070a003c00d06b600141a38345094a0374003841d0146025c0e380fb00d1) (ReplayFast.packedGroup 4 0x1412f87d7002a003c0d480c9013e089c5b5838f0b5200ba016c293000a0a54143802d006e0194034826d04c2107c2dd82bc80070024013804f00660a4c0a680350006097c01080a7019a00ea010c21d026a0082001c1c3001200f41498259002a009c019800517320c7c1298003071e00be0028039075e00bc1e7403d804e013c149826103ba0704129818d000604d400f4031806200ce15d8b9a806300c40f1819b03aa0c2a00cc033003100e625f82fe806b089c114814c80670014019402d843a102c24d4029809202fa012c1fd00b9008e11080be802f0004008401588ae05fc5de4011806a00445ad8039151d0036330866f0a79000e02780aa8003005401480030b6a2e1400c803902ae0002001c0150052005c0128089000605ac016807514c5000e006803d176e05ac0018207017a02a40118aeb056e2cca001c0670bae000c53d8291150100b601c8a64804b00940e580670002182a012c0891479005e00a85b5002a00a400b8005004a024c0164017802a00a400280410086004405d8bb7002e000a021c0050086072c050809d1505010e00280b2808300540028029008600445db80410005010e0e680050086028405e8a82808728fc2cd8a5a805b001401c8a42805300fc0284017965e01fc5984015805a005401c8a90802b)) (q (ReplayFast.packedGroup 3 0xb441318275001201440028bb702460cac23f85110436147c03d802500aa00ac1b9802c80270014011802101de0f3c1e880130a720144013800304f2130a013c3eb0856206413a8263004b01ec022400d8046002404f84c304f20a040a68019001a098c40c8028801b008c01384c304f20084006805100f629ec012805503920dcc27a81c30a3e086c016c51b14fe169454040278026078c01340238002008401180188017002402c800a804f076c2a5850100e5006600c8021970a0022005c009050e00b400540158572008400a8227006a007e13c805a802b012c00280a7015e032c035801e801f009c019804b0526) (q (ReplayFast.packedGroup 2 0xfc00380190052005c002803300060c4c00f40038012005c002800304da0032004c0190052005c1498005003a00245ae800b001e00cc00a4005800a0a4c00b40058046135400c8023000a00c401440058046008400c84c304f20014014800d9032000a002c01b0046008400684c304f209cc186801301d2) (ReplayFast.packedGroup 0 0x10022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20038 : (runProg 6 (evenMask 217) (s20038,get4 s20038 0) p20038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h73 h74 h85 h89 h98 h101 h115 h118 h121
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u98 Z2554 98) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u53 := (R u117 Z2681 117)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have good : Claims4 f s20038 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4929,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R Z6448 u125 125),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,Z2219,Z3397⟩,⟨⟨Z308,Z5306,Z308,Z308⟩,⟨(R u89 Z1397 89),(R (R (R Z7015 u37 37) u101 101) u125 125),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2387 112),Z3671⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5638,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),(R (R (R Z7608 u37 37) u101 101) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u118 (R u117 Z2764 117) 118),Z3872⟩,⟨⟨Z767,Z5958,Z767,Z767⟩,(R u118 (R u98 Z1969 98) 118),Z3101,Z4311⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5044,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1163 21),(R (R (R Z6616 u37 37) u101 101) u119 119),(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2242,Z3441⟩,⟨⟨Z341,Z5381,Z341,Z341⟩,⟨(R u96 Z1444 96),(R (R (R Z7180 u37 37) u74 74) u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2430 112),Z3737⟩,⟨⟨Z622,Z5728,Z622,Z622⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7804 u37 37) u101 101) u119 119),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2864 u54 54),Z4023⟩,⟨⟨Z883,(R Z6036 u74 74),Z883,Z883⟩,(R u48 Z2038 48),(R u118 Z3202 118),Z4663⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5147,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1219 32),(R (R Z6740 u37 37) u101 101),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2280 112),Z3498⟩,⟨⟨Z377,Z5463,Z377,Z377⟩,⟨(R u32 Z1532 32),(R (R Z7362 u37 37) u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2475 112),Z3774⟩,⟨⟨(R Z670 u73 73),Z5781,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1796,(R (R Z2994 u114 114) u121 121),Z4091⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6148,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2076 112),(R u112 (R u96 Z3309 96) 112),Z4745⟩⟩,⟨⟨⟨Z276,Z5234,Z276,Z276⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6873 u125 125),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,Z2348,Z3614⟩,⟨⟨Z478,Z5550,Z478,Z478⟩,⟨(R u32 Z1578 32),(R (R Z7462 u37 37) u101 101),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2647,Z3849⟩,⟨⟨Z724,Z5852,Z724,Z724⟩,Z1854,(R Z3050 u115 115),Z4179⟩,⟨⟨Z1023,(R (R Z6262 u37 37) u101 101),Z1023,Z1023⟩,(R u98 Z2167 98),Z3339,Z4875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4957,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1121 u54 54),(R (R Z6572 u37 37) u101 101),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2227,Z3417⟩,⟨⟨Z315,Z5328,Z315,Z315⟩,⟨(R u89 Z1401 89),(R (R Z7060 u37 37) u101 101),(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2401,Z3677⟩,⟨⟨Z567,Z5658,Z567,Z567⟩,⟨(R u96 Z1646 96),(R Z7619 u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u118 Z2774 118),Z3877⟩,⟨⟨Z773,(R (R Z5998 u37 37) u101 101),Z773,Z773⟩,(R Z1999 u37 37),Z3109,Z4467⟩⟩,⟨⟨⟨Z182,Z5056,Z182,Z182⟩,⟨Z1191,(R (R (R Z6626 u37 37) u101 101) u125 125),Z1191,Z1191⟩,(R u48 Z2253 48),Z3452⟩,⟨⟨(R Z348 u67 67),Z5409,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1451 96),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2434 112),Z3758⟩,⟨⟨Z633,Z5744,Z633,Z633⟩,⟨(R u98 Z1753 98),(R (R (R Z7813 u37 37) u101 101) u119 119),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2891 u119 119),Z4039⟩,⟨⟨Z920,Z6052,Z920,Z920⟩,(R u48 Z2047 48),Z3234,Z4711⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5183,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1235 96),(R (R Z6810 u37 37) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2287 112),Z3505⟩,⟨⟨Z382,Z5502,Z382,Z382⟩,⟨(R u96 Z1546 96),(R (R Z7374 u37 37) u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2479 112),Z3820⟩,⟨⟨Z679,Z5788,Z679,Z679⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3009,Z4111⟩,⟨⟨Z989,(R Z6172 u74 74),Z989,Z989⟩,(R (R Z2109 u9 9) u57 57),Z3320,Z4779⟩⟩,⟨⟨⟨Z287,Z5253,Z287,Z287⟩,⟨(R u89 Z1337 89),(R (R Z6924 u37 37) u101 101),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u48 Z2359 48),Z3618⟩,⟨⟨Z512,Z5563,Z512,Z512⟩,⟨(R u96 Z1600 96),(R (R (R Z7467 u37 37) u101 101) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2652 u50 50) u51 51),Z3855⟩,⟨⟨Z738,Z5864,Z738,Z738⟩,(R u98 Z1859 98),Z3055,Z4239⟩,⟨⟨Z1031,(R (R Z6320 u37 37) u101 101),Z1031,Z1031⟩,(R Z2185 u74 74),Z3353,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4971,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1138,Z6594,Z1138,Z1138⟩,Z2231,Z3427⟩,⟨⟨(R Z323 u3 3),Z5337,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1419 32),(R (R Z7137 u37 37) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2405 48),Z3703⟩,⟨⟨Z591,Z5692,Z591,Z591⟩,⟨(R u96 Z1651 96),(R (R Z7773 u37 37) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 (R Z2786 u114 114) 118),Z3881⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6014 u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R Z2025 u101 101),(R (R Z3131 u53 53) u57 57),Z4579⟩⟩,⟨⟨⟨Z186,Z5072,Z186,Z186⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z6660 u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2260 48),Z3462⟩,⟨⟨Z353,Z5414,Z353,Z353⟩,⟨(R u96 Z1458 96),(R (R (R Z7270 u37 37) u74 74) u101 101),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2456 48),Z3762⟩,⟨⟨Z658,Z5749,Z658,Z658⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),(R Z7822 u125 125),(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,Z2962,Z4055⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6080,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u112 Z2061 112),(R (R Z3261 u119 119) u125 125),Z4734⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5189,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u96 Z1242 96),(R (R Z6857 u37 37) u101 101),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2317 u37 37),Z3517⟩,⟨⟨Z392,Z5520,Z392,Z392⟩,⟨(R u96 Z1556 96),Z7386,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2483 112),Z3829⟩,⟨⟨Z694,Z5813,Z694,Z694⟩,Z1843,(R (R Z3025 u51 51) u57 57),Z4131⟩,⟨⟨Z1005,(R (R (R Z6202 u37 37) u74 74) u101 101),Z1005,Z1005⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3325,Z4812⟩⟩,⟨⟨⟨Z292,Z5280,Z292,Z292⟩,⟨Z1351,(R (R Z6963 u37 37) u101 101),Z1351,Z1351⟩,(R u48 Z2363 48),Z3649⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5581,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1604 96),(R (R Z7539 u37 37) u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2674,Z3861⟩,⟨⟨Z742,Z5870,Z742,Z742⟩,(R (R (R Z1945 u34 34) u37 37) u54 54),Z3075,Z4259⟩,⟨⟨Z1039,(R (R Z6370 u37 37) u101 101),Z1039,Z1039⟩,Z2203,Z3373,Z4912⟩⟩⟩,⟨⟨⟨⟨Z159,Z5030,Z159,Z159⟩,⟨(R Z1142 u85 85),(R (R Z6604 u37 37) u101 101),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2236,Z3434⟩,⟨⟨Z334,Z5371,Z334,Z334⟩,⟨(R u32 Z1430 32),(R (R Z7149 u37 37) u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2410 48),Z3716⟩,⟨⟨Z616,Z5707,Z616,Z616⟩,⟨(R u96 Z1655 96),(R (R (R Z7799 u37 37) u101 101) u119 119),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2807,Z3987⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6024,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R Z2029 u101 101) u119 119),Z3181,Z4619⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5114,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1210 32),(R Z6708 u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2273 112),Z3491⟩,⟨⟨Z359,Z5427,Z359,Z359⟩,⟨(R u89 Z1498 89),(R (R Z7282 u74 74) u125 125),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u48 Z2471 48),Z3767⟩,⟨⟨(R Z665 u73 73),Z5765,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1770,Z2985,Z4071⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6134,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2070 112),(R u48 (R u32 Z3283 32) 48),Z4741⟩⟩,⟨⟨⟨Z263,Z5217,Z263,Z263⟩,⟨(R u89 Z1281 89),(R (R (R Z6862 u37 37) u101 101) u125 125),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R (R Z2342 u101 101) u125 125),Z3524⟩,⟨⟨Z405,Z5541,Z405,Z405⟩,⟨(R u96 Z1561 96),(R (R Z7403 u37 37) u101 101),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3842⟩,⟨⟨(R Z719 u74 74),Z5834,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u98 Z1847 98),Z3044,Z4155⟩,⟨⟨Z1018,(R Z6224 u74 74),Z1018,Z1018⟩,(R Z2157 u34 34),Z3331,Z4848⟩⟩,⟨⟨⟨Z297,Z5298,Z297,Z297⟩,⟨(R u89 Z1388 89),(R (R Z7010 u37 37) u101 101),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2377 112),Z3654⟩,⟨⟨Z545,Z5586,Z545,Z545⟩,⟨(R u96 Z1608 96),(R (R Z7544 u37 37) u101 101),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R (R Z2678 u114 114) u115 115),Z3866⟩,⟨⟨Z748,Z5930,Z748,Z748⟩,(R u118 (R u98 Z1962 98) 118),Z3086,Z4291⟩,⟨⟨(R u21 Z1045 21),(R Z6400 u125 125),(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z2209,Z3385,Z4919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4931,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z6569 u37 37) u101 101),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,Z2223,Z3399⟩,⟨⟨Z309,Z5309,Z309,Z309⟩,⟨(R u89 Z1398 89),(R Z7018 u119 119),(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u112 Z2388 112),Z3672⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5649,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),(R (R Z7609 u37 37) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 (R u117 Z2768 117) 118),Z3873⟩,⟨⟨Z768,(R Z5964 u74 74),Z768,Z768⟩,Z1977,Z3103,Z4335⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5045,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1164 21),(R (R Z6620 u37 37) u101 101),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u48 Z2243 48),Z3446⟩,⟨⟨Z342,Z5389,Z342,Z342⟩,⟨(R u96 Z1445 96),(R (R (R Z7194 u37 37) u74 74) u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2431 112),Z3738⟩,⟨⟨Z627,Z5731,Z627,Z627⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7805 u37 37) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2865,Z4027⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6040,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u48 Z2039 48),(R Z3207 u125 125),Z4671⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5160,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1221 32),Z6741,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2281 112),Z3500⟩,⟨⟨Z378,Z5484,Z378,Z378⟩,⟨(R u32 Z1533 32),(R (R Z7370 u37 37) u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2476 112),Z3794⟩,⟨⟨Z671,Z5782,Z671,Z671⟩,(R (R Z1812 u97 97) u115 115),(R (R Z2997 u114 114) u121 121),Z4095⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6156 u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2083,(R u112 (R u96 Z3310 96) 112),Z4746⟩⟩,⟨⟨⟨Z277,Z5242,Z277,Z277⟩,⟨Z1307,(R (R Z6893 u37 37) u101 101),Z1307,Z1307⟩,(R u48 Z2349 48),Z3615⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5558,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1580 32),(R (R (R Z7464 u37 37) u101 101) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2648,Z3850⟩,⟨⟨Z735,Z5859,Z735,Z735⟩,(R u98 Z1856 98),(R (R Z3051 u115 115) u121 121),Z4183⟩,⟨⟨Z1025,Z6272,Z1025,Z1025⟩,(R u98 Z2170 98),Z3341,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4959,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1133,Z6574,Z1133,Z1133⟩,Z2228,Z3418⟩,⟨⟨Z316,Z5330,Z316,Z316⟩,⟨(R u89 Z1402 89),(R (R Z7074 u37 37) u101 101),(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u48 Z2402 48),Z3680⟩,⟨⟨Z580,Z5671,Z580,Z580⟩,⟨(R u96 Z1647 96),(R (R Z7769 u37 37) u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 Z2775 118),Z3878⟩,⟨⟨Z774,(R (R Z6000 u37 37) u101 101),Z774,Z774⟩,Z2010,Z3115,Z4503⟩⟩,⟨⟨⟨Z183,Z5058,Z183,Z183⟩,⟨(R Z1195 u85 85),(R (R (R Z6628 u37 37) u101 101) u125 125),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2254 48),Z3455⟩,⟨⟨(R Z349 u67 67),Z5410,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1452 96),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2435 112),Z3759⟩,⟨⟨Z634,Z5745,Z634,Z634⟩,⟨(R u98 Z1756 98),(R (R Z7815 u37 37) u101 101),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2946,Z4043⟩,⟨⟨Z921,(R (R Z6070 u37 37) u101 101),Z921,Z921⟩,(R u48 Z2048 48),(R (R Z3258 u119 119) u125 125),Z4719⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5184,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1236 96),(R Z6814 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2295,Z3506⟩,⟨⟨Z383,Z5505,Z383,Z383⟩,⟨(R u96 Z1547 96),(R (R Z7375 u37 37) u101 101),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2480 112),Z3821⟩,⟨⟨Z680,Z5795,Z680,Z680⟩,Z1818,(R (R Z3020 u51 51) u57 57),Z4115⟩,⟨⟨Z992,(R Z6176 u74 74),Z992,Z992⟩,Z2110,Z3321,Z4783⟩⟩,⟨⟨⟨Z289,Z5263,Z289,Z289⟩,⟨(R u89 Z1338 89),(R Z6928 u119 119),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u48 Z2360 48),Z3619⟩,⟨⟨Z518,Z5564,Z518,Z518⟩,⟨(R u96 Z1601 96),(R Z7475 u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2671,Z3856⟩,⟨⟨Z739,Z5865,Z739,Z739⟩,(R u98 Z1860 98),Z3066,Z4243⟩,⟨⟨Z1035,Z6328,Z1035,Z1035⟩,Z2189,Z3357,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4985,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u118 Z1139 118),(R (R Z6601 u37 37) u101 101),(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2232,Z3428⟩,⟨⟨Z328,Z5339,Z328,Z328⟩,⟨(R u32 Z1420 32),(R (R Z7145 u37 37) u101 101),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2406 48),Z3704⟩,⟨⟨(R Z612 u74 74),Z5693,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1652 96),(R (R Z7774 u37 37) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2795,Z3886⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6018,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2026 u101 101) u119 119),Z3158,Z4603⟩⟩,⟨⟨⟨Z187,Z5083,Z187,Z187⟩,⟨(R Z1199 u119 119),Z6664,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u48 Z2261 48),Z3467⟩,⟨⟨Z354,Z5416,Z354,Z354⟩,⟨Z1466,(R (R (R (R Z7271 u37 37) u74 74) u101 101) u125 125),Z1466,Z1466⟩,(R u48 Z2457 48),Z3763⟩,⟨⟨Z659,Z5750,Z659,Z659⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R Z7839 u119 119) u125 125),(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,(R (R Z2970 u50 50) u57 57),Z4059⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6092,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u112 Z2064 112),Z3264,Z4736⟩⟩,⟨⟨⟨Z247,Z5192,Z247,Z247⟩,⟨(R u96 Z1244 96),(R (R (R Z6859 u37 37) u101 101) u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2318,Z3519⟩,⟨⟨Z401,Z5524,Z401,Z401⟩,⟨(R u96 Z1557 96),(R Z7387 u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2484 112),Z3830⟩,⟨⟨Z695,Z5815,Z695,Z695⟩,(R Z1844 u34 34),Z3031,Z4135⟩,⟨⟨Z1015,(R (R (R Z6204 u37 37) u74 74) u101 101),Z1015,Z1015⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3326,Z4822⟩⟩,⟨⟨⟨Z294,Z5287,Z294,Z294⟩,⟨(R Z1359 u74 74),(R (R Z7001 u37 37) u101 101),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2364 48),Z3651⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5582,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z7540 u37 37) u101 101),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z2675 u114 114) u115 115),Z3862⟩,⟨⟨Z745,Z5871,Z745,Z745⟩,(R (R Z1946 u34 34) u37 37),Z3077,Z4275⟩,⟨⟨Z1040,(R (R Z6372 u37 37) u101 101),Z1040,Z1040⟩,Z2204,Z3375,Z4914⟩⟩⟩,⟨⟨⟨⟨Z160,Z5031,Z160,Z160⟩,⟨Z1148,(R (R Z6606 u37 37) u101 101),Z1148,Z1148⟩,Z2237,Z3436⟩,⟨⟨Z335,Z5372,Z335,Z335⟩,⟨(R u32 Z1431 32),(R (R Z7150 u37 37) u101 101),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2411 48),Z3726⟩,⟨⟨(R Z617 u74 74),Z5712,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1656 96),(R (R Z7800 u37 37) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2809 u51 51) u53 53),Z3991⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6026 u125 125),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2030,(R Z3182 u54 54),Z4635⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5127,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1215 32),(R Z6710 u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2274 112),Z3493⟩,⟨⟨Z360,Z5430,Z360,Z360⟩,⟨(R u89 Z1504 89),(R (R Z7299 u37 37) u101 101),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2472 112),Z3769⟩,⟨⟨(R Z666 u73 73),Z5767,(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R Z1788 u3 3) u51 51),Z2988,Z4079⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6138 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2071 112),(R u48 (R u32 Z3284 32) 48),Z4742⟩⟩,⟨⟨⟨Z267,Z5221,Z267,Z267⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6865 u119 119),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R Z2343 u101 101),Z3525⟩,⟨⟨Z471,Z5543,Z471,Z471⟩,⟨(R u32 Z1573 32),(R (R Z7415 u37 37) u101 101),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2628,Z3843⟩,⟨⟨(R Z720 u74 74),Z5837,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u98 Z1848 98),(R (R Z3046 u115 115) u121 121),Z4159⟩,⟨⟨Z1019,(R Z6228 u74 74),Z1019,Z1019⟩,(R Z2158 u34 34),Z3333,Z4854⟩⟩,⟨⟨⟨Z298,Z5303,Z298,Z298⟩,⟨(R u89 Z1389 89),(R (R (R Z7012 u37 37) u101 101) u119 119),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u112 Z2378 112),Z3656⟩,⟨⟨Z548,Z5597,Z548,Z548⟩,⟨(R u32 Z1629 32),(R (R Z7597 u37 37) u101 101),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R Z2679 u115 115),Z3868⟩,⟨⟨Z749,Z5943,Z749,Z749⟩,(R u98 Z1963 98),Z3087,Z4295⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R Z6418 u37 37) u101 101),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,Z2210,Z3393,Z4920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4932,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z6570 u37 37) u101 101),Z1095,Z1095⟩,Z2224,Z3412⟩,⟨⟨Z310,Z5311,Z310,Z310⟩,⟨(R u89 Z1399 89),(R Z7032 u119 119),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2389 112),Z3674⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5651,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z7610 u37 37) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 (R u117 Z2769 117) 118),Z3874⟩,⟨⟨Z771,Z5980,Z771,Z771⟩,Z1996,Z3104,Z4411⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5046,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1167,(R (R Z6622 u37 37) u101 101),Z1167,Z1167⟩,(R u48 Z2248 48),Z3447⟩,⟨⟨Z346,Z5393,Z346,Z346⟩,⟨(R u96 Z1446 96),(R (R (R Z7219 u37 37) u74 74) u101 101),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2432 112),Z3741⟩,⟨⟨Z628,Z5733,Z628,Z628⟩,⟨(R u98 Z1749 98),(R (R Z7806 u37 37) u101 101),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R Z2866 u54 54),Z4031⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6046,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u48 Z2044 48),Z3222,Z4699⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5164,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1229 96),(R (R Z6785 u37 37) u101 101),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2285 112),Z3501⟩,⟨⟨Z379,Z5487,Z379,Z379⟩,⟨(R u32 Z1534 32),(R (R Z7371 u37 37) u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2477 112),Z3799⟩,⟨⟨Z676,Z5785,Z676,Z676⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2999,Z4103⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6160,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R (R Z2107 u9 9) u57 57),Z3317,Z4750⟩⟩,⟨⟨⟨Z281,Z5246,Z281,Z281⟩,⟨Z1327,Z6895,Z1327,Z1327⟩,(R u48 Z2350 48),Z3616⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5561,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z7465 u37 37) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2649 u50 50) u51 51),Z3852⟩,⟨⟨Z736,Z5861,Z736,Z736⟩,(R u98 Z1857 98),Z3052,Z4187⟩,⟨⟨Z1027,Z6288,Z1027,Z1027⟩,(R u98 Z2176 98),Z3351,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4961,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u118 Z1134 118),Z6576,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2229,Z3422⟩,⟨⟨Z320,Z5332,Z320,Z320⟩,⟨Z1403,(R (R Z7087 u37 37) u101 101),Z1403,Z1403⟩,(R u48 Z2403 48),Z3684⟩,⟨⟨Z588,Z5679,Z588,Z588⟩,⟨(R u96 Z1649 96),(R (R Z7770 u37 37) u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 Z2776 118),Z3879⟩,⟨⟨Z775,Z6004,Z775,Z775⟩,Z2021,Z3121,Z4555⟩⟩,⟨⟨⟨Z184,Z5062,Z184,Z184⟩,⟨(R (R Z1196 u85 85) u119 119),Z6632,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u48 Z2255 48),Z3456⟩,⟨⟨(R Z351 u67 67),Z5411,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1456 96),(R (R (R (R Z7268 u37 37) u74 74) u101 101) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2436 112),Z3760⟩,⟨⟨Z638,Z5746,Z638,Z638⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R (R Z7817 u37 37) u101 101) u125 125),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2958,Z4047⟩,⟨⟨Z926,(R (R Z6072 u37 37) u101 101),Z926,Z926⟩,(R u48 Z2050 48),(R (R Z3259 u119 119) u125 125),Z4727⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5185,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1238 96),(R (R Z6848 u37 37) u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2314,Z3510⟩,⟨⟨Z385,Z5507,Z385,Z385⟩,⟨(R u96 Z1548 96),(R (R (R Z7376 u37 37) u101 101) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2481 112),Z3823⟩,⟨⟨Z689,Z5801,Z689,Z689⟩,Z1828,(R (R Z3021 u51 51) u57 57),Z4119⟩,⟨⟨Z993,(R Z6198 u74 74),Z993,Z993⟩,(R (R Z2130 u97 97) u121 121),Z3322,Z4798⟩⟩,⟨⟨⟨Z290,Z5267,Z290,Z290⟩,⟨(R u89 Z1340 89),(R (R Z6938 u37 37) u101 101),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2361 48),Z3620⟩,⟨⟨Z519,Z5565,Z519,Z519⟩,⟨(R u96 Z1602 96),(R Z7497 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2672,Z3859⟩,⟨⟨Z740,Z5866,Z740,Z740⟩,Z1869,Z3067,Z4251⟩,⟨⟨Z1037,Z6340,Z1037,Z1037⟩,Z2193,Z3359,Z4906⟩⟩⟩,⟨⟨⟨⟨Z141,Z5007,Z141,Z141⟩,⟨(R u118 Z1140 118),(R (R Z6602 u37 37) u101 101),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2233,Z3430⟩,⟨⟨Z329,Z5362,Z329,Z329⟩,⟨(R u32 Z1425 32),(R (R Z7146 u37 37) u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2407 48),Z3708⟩,⟨⟨(R Z613 u74 74),Z5704,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1653 96),(R (R (R Z7775 u37 37) u101 101) u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2796,Z3975⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6020,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2027 u101 101) u119 119),Z3165,Z4611⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5101,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1200 u85 85) u119 119),(R Z6672 u125 125),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,Z2266,Z3488⟩,⟨⟨Z356,Z5417,Z356,Z356⟩,⟨(R u21 Z1480 21),(R (R Z7279 u74 74) u119 119),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2461 48),Z3764⟩,⟨⟨Z660,Z5751,Z660,Z660⟩,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R Z2971 u50 50) u57 57),Z4063⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z6102 u74 74),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u112 Z2065 112),(R u48 (R u32 Z3274 32) 48),Z4737⟩⟩,⟨⟨⟨Z261,Z5203,Z261,Z261⟩,⟨(R u96 Z1245 96),(R (R Z6860 u37 37) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2328,Z3521⟩,⟨⟨Z403,Z5531,Z403,Z403⟩,⟨(R u96 Z1558 96),(R Z7392 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2485 112),Z3831⟩,⟨⟨Z697,Z5816,Z697,Z697⟩,(R u98 Z1845 98),Z3032,Z4147⟩,⟨⟨Z1016,(R Z6208 u74 74),Z1016,Z1016⟩,Z2136,Z3327,Z4825⟩⟩,⟨⟨⟨Z295,Z5293,Z295,Z295⟩,⟨Z1360,(R Z7005 u119 119),Z1360,Z1360⟩,(R u112 Z2375 112),Z3652⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5583,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R (R (R Z7542 u37 37) u101 101) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2676 u114 114) u115 115),Z3863⟩,⟨⟨Z746,Z5872,Z746,Z746⟩,(R (R (R Z1947 u34 34) u37 37) u54 54),Z3078,Z4279⟩,⟨⟨Z1041,Z6380,Z1041,Z1041⟩,Z2205,Z3382,Z4915⟩⟩⟩,⟨⟨⟨⟨Z161,Z5042,Z161,Z161⟩,⟨(R u21 Z1160 21),(R (R Z6608 u37 37) u101 101),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2238,Z3437⟩,⟨⟨Z336,Z5374,Z336,Z336⟩,⟨(R u32 Z1432 32),(R (R (R Z7151 u37 37) u101 101) u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2428 112),Z3730⟩,⟨⟨Z618,Z5720,Z618,Z618⟩,⟨(R u96 Z1657 96),(R (R Z7801 u37 37) u101 101),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2813 u51 51) u53 53),Z4007⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6032,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2032 48),(R Z3184 u54 54),Z4639⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5137,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1216 32),(R (R Z6723 u37 37) u101 101),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2275 112),Z3495⟩,⟨⟨Z366,Z5453,Z366,Z366⟩,⟨(R (R Z1516 u85 85) u125 125),(R (R Z7312 u37 37) u101 101),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u112 Z2473 112),Z3771⟩,⟨⟨(R Z667 u73 73),Z5779,(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R Z1789 u3 3) u51 51),Z2991,Z4083⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6140 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2073 112),(R u112 (R u96 Z3300 96) 112),Z4743⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5227,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6870 u119 119),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,(R Z2344 u125 125),Z3533⟩,⟨⟨Z472,Z5547,Z472,Z472⟩,⟨(R u32 Z1575 32),(R (R Z7453 u37 37) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2645,Z3847⟩,⟨⟨Z721,Z5849,Z721,Z721⟩,Z1851,(R (R Z3047 u115 115) u121 121),Z4171⟩,⟨⟨Z1021,Z6236,Z1021,Z1021⟩,(R u98 Z2164 98),Z3335,Z4863⟩⟩,⟨⟨⟨Z299,Z5304,Z299,Z299⟩,⟨(R u89 Z1390 89),(R (R Z7013 u37 37) u101 101),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2385 112),Z3658⟩,⟨⟨Z557,Z5603,Z557,Z557⟩,⟨(R u32 Z1636 32),(R (R Z7605 u37 37) u101 101),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2680 u114 114),Z3869⟩,⟨⟨Z761,Z5954,Z761,Z761⟩,(R u118 (R u98 Z1967 98) 118),Z3092,Z4299⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R Z6420 u37 37) u101 101),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,Z2217,Z3394,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z4956,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨(R u21 Z1101 21),(R (R Z6571 u37 37) u101 101),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2226,Z3413⟩,⟨⟨Z314,Z5312,Z314,Z314⟩,⟨(R u89 Z1400 89),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2390 112),Z3675⟩,⟨⟨Z565,Z5652,Z565,Z565⟩,⟨(R u96 Z1645 96),(R (R (R Z7611 u37 37) u101 101) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 (R u117 Z2770 117) 118),Z3875⟩,⟨⟨Z772,Z5994,Z772,Z772⟩,Z1997,Z3108,Z4459⟩⟩,⟨⟨⟨Z181,Z5053,Z181,Z181⟩,⟨Z1180,(R (R Z6624 u37 37) u101 101),Z1180,Z1180⟩,(R u48 Z2249 48),Z3451⟩,⟨⟨(R Z347 u67 67),Z5394,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1450 96),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2433 112),Z3756⟩,⟨⟨Z632,Z5743,Z632,Z632⟩,⟨(R u98 Z1751 98),(R (R (R Z7812 u37 37) u101 101) u119 119),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u118 Z2878 118),Z4035⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6048,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u48 Z2045 48),Z3228,Z4707⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5178,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1232 96),(R (R Z6798 u37 37) u101 101),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2286 112),Z3503⟩,⟨⟨Z380,Z5494,Z380,Z380⟩,⟨(R u32 Z1535 32),(R (R (R Z7373 u37 37) u101 101) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2478 112),Z3800⟩,⟨⟨Z678,Z5787,Z678,Z678⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z3006,Z4107⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6168 u125 125),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R (R Z2108 u9 9) u57 57),Z3319,Z4755⟩⟩,⟨⟨⟨Z282,Z5247,Z282,Z282⟩,⟨(R u89 Z1335 89),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u48 Z2352 48),Z3617⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5562,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1599 96),(R (R Z7466 u37 37) u101 101),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2651 u50 50) u51 51),Z3854⟩,⟨⟨Z737,Z5862,Z737,Z737⟩,(R u98 Z1858 98),Z3054,Z4211⟩,⟨⟨Z1028,(R (R Z6318 u37 37) u101 101),Z1028,Z1028⟩,(R u98 Z2179 98),Z3352,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4965,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u118 Z1137 118),Z6580,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2230,Z3424⟩,⟨⟨(R Z322 u3 3),Z5336,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1411,(R (R Z7099 u37 37) u101 101),Z1411,Z1411⟩,(R u48 Z2404 48),Z3701⟩,⟨⟨Z590,Z5686,Z590,Z590⟩,⟨(R u96 Z1650 96),(R (R (R Z7772 u37 37) u101 101) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 Z2780 118),Z3880⟩,⟨⟨Z777,Z6008,Z777,Z777⟩,(R (R Z2024 u101 101) u119 119),(R (R Z3127 u53 53) u57 57),Z4575⟩⟩,⟨⟨⟨Z185,Z5068,Z185,Z185⟩,⟨(R (R Z1197 u85 85) u119 119),Z6646,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u48 Z2259 48),Z3460⟩,⟨⟨(R Z352 u67 67),Z5412,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1457 96),(R (R (R Z7269 u37 37) u74 74) u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2437 112),Z3761⟩,⟨⟨(R Z643 u9 9),Z5748,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z7819 u119 119),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,Z2959,Z4051⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6076,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u112 Z2058 112),(R Z3260 u125 125),Z4733⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5186,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1241 96),(R (R Z6856 u37 37) u101 101),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R Z2316 u37 37),Z3515⟩,⟨⟨Z386,Z5508,Z386,Z386⟩,⟨(R u96 Z1549 96),(R Z7384 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2482 112),Z3828⟩,⟨⟨Z690,Z5810,Z690,Z690⟩,(R Z1839 u34 34),(R (R Z3023 u51 51) u57 57),Z4123⟩,⟨⟨Z999,(R Z6200 u74 74),Z999,Z999⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3323,Z4799⟩⟩,⟨⟨⟨Z291,Z5272,Z291,Z291⟩,⟨(R u89 Z1342 89),(R (R Z6951 u37 37) u101 101),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u48 Z2362 48),Z3644⟩,⟨⟨Z522,Z5580,Z522,Z522⟩,⟨(R u96 Z1603 96),(R (R Z7531 u37 37) u101 101),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2673,Z3860⟩,⟨⟨Z741,Z5867,Z741,Z741⟩,Z1924,Z3074,Z4255⟩,⟨⟨Z1038,(R Z6348 u125 125),Z1038,Z1038⟩,Z2202,Z3372,Z4911⟩⟩⟩,⟨⟨⟨⟨Z158,Z5028,Z158,Z158⟩,⟨(R u118 Z1141 118),(R (R Z6603 u37 37) u101 101),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2235,Z3433⟩,⟨⟨Z330,Z5368,Z330,Z330⟩,⟨(R u32 Z1426 32),(R (R (R Z7148 u37 37) u101 101) u119 119),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2408 48),Z3710⟩,⟨⟨(R Z614 u74 74),Z5706,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1654 96),(R (R Z7797 u37 37) u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2797,Z3979⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6022,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2028 u119 119),Z3177,Z4615⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5107,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1209 32),(R Z6692 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2269 112),Z3489⟩,⟨⟨Z357,Z5423,Z357,Z357⟩,⟨(R u21 Z1486 21),(R Z7281 u74 74),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2465 48),Z3765⟩,⟨⟨Z664,Z5764,Z664,Z664⟩,Z1765,Z2984,Z4067⟩,⟨⟨Z941,(R Z6104 u74 74),Z941,Z941⟩,(R u112 Z2067 112),(R u48 (R u32 Z3280 32) 48),Z4738⟩⟩,⟨⟨⟨Z262,Z5211,Z262,Z262⟩,⟨(R u96 Z1247 96),(R (R Z6861 u37 37) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2334,Z3522⟩,⟨⟨Z404,Z5534,Z404,Z404⟩,⟨(R u96 Z1559 96),(R Z7396 u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2487 112),Z3832⟩,⟨⟨Z706,Z5832,Z706,Z706⟩,(R u98 Z1846 98),Z3035,Z4151⟩,⟨⟨Z1017,(R Z6212 u74 74),Z1017,Z1017⟩,Z2146,Z3328,Z4837⟩⟩,⟨⟨⟨Z296,Z5297,Z296,Z296⟩,⟨Z1380,(R (R Z7009 u37 37) u101 101),Z1380,Z1380⟩,(R u112 Z2376 112),Z3653⟩,⟨⟨Z544,Z5585,Z544,Z544⟩,⟨(R u96 Z1607 96),(R (R Z7543 u37 37) u101 101),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R (R Z2677 u114 114) u115 115),Z3864⟩,⟨⟨Z747,Z5879,Z747,Z747⟩,(R (R Z1950 u34 34) u54 54),Z3080,Z4283⟩,⟨⟨(R u21 Z1044 21),Z6392,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2208,Z3384,Z4916⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5043,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 Z1161 21),(R (R (R Z6614 u37 37) u101 101) u119 119),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2240,Z3439⟩,⟨⟨Z340,Z5377,Z340,Z340⟩,⟨(R u96 Z1440 96),(R Z7154 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2429 112),Z3733⟩,⟨⟨Z621,Z5724,Z621,Z621⟩,⟨(R u96 Z1658 96),(R (R (R Z7802 u37 37) u101 101) u125 125),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2840,Z4015⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6034 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2035 48),(R u118 Z3201 118),Z4647⟩⟩,⟨⟨⟨Z194,Z5143,Z194,Z194⟩,⟨(R u32 Z1218 32),Z6724,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2279 112),Z3496⟩,⟨⟨Z375,Z5459,Z375,Z375⟩,⟨(R u32 Z1522 32),(R (R Z7324 u37 37) u101 101),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2474 112),Z3773⟩,⟨⟨(R Z669 u73 73),Z5780,(R Z669 u73 73),(R Z669 u73 73)⟩,(R (R Z1791 u3 3) u51 51),(R (R Z2993 u114 114) u121 121),Z4087⟩,⟨⟨Z967,Z6142,Z967,Z967⟩,(R u112 Z2074 112),(R u112 (R u96 Z3306 96) 112),Z4744⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5231,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6872,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,(R (R Z2345 u101 101) u125 125),Z3613⟩,⟨⟨Z475,Z5548,Z475,Z475⟩,⟨(R u32 Z1577 32),(R (R Z7461 u37 37) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2646,Z3848⟩,⟨⟨(R Z723 u74 74),Z5851,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1852,(R (R Z3049 u115 115) u121 121),Z4175⟩,⟨⟨Z1022,Z6240,Z1022,Z1022⟩,Z2165,Z3337,Z4867⟩⟩,⟨⟨⟨Z300,Z5305,Z300,Z300⟩,⟨Z1394,(R (R Z7014 u37 37) u101 101),Z1394,Z1394⟩,(R u112 Z2386 112),Z3660⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5624,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1638 32),(R (R Z7606 u37 37) u101 101),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u118 (R u117 Z2763 117) 118),Z3870⟩,⟨⟨Z765,Z5956,Z765,Z765⟩,(R u98 Z1968 98),Z3099,Z4303⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z6440,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2218,Z3395,Z4923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20038 ok20038)
