import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38733 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9371657637358869921808) (lf 1099005860212736104) (lf 90117)) (node (lf 127005875364007) (lf 9298140884738121613342) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 693629118063001608) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052578913616040) (lf 747674506507763724) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 95118293082253) (lf 9297915701458217795608) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015105872015) (lf 9371756731943835041836) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448841) (lf 141297579147286) (lf 5436448841) (lf 5436448841)) (node (lf 69277219209270) (lf 8559982882616152113166) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 12147990681) (lf 9372026936926361485336) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 9372062981116543303732) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1157536166049300518) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 1044943972181000214) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12684861595) (lf 6420223629252828135454) (lf 12684861595) (lf 12684861595)) (node (lf 12819292335) (lf 9371900864724097204300) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 9076437670186895654920) (lf 14966972575) (lf 14966972575)) (node (lf 3539273) (lf 8560181053094384680996) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13745036271621) (lf 9371864802941729341456) (lf 13745036271621) (lf 13745036271621)) (node (lf 89464347826477860678582280) (lf 7379508369780556333096) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 43435877294091) (lf 1157562552315494408) (lf 43435877294091) (lf 43435877294091)) (node (lf 8456355886) (lf 6125057699778824273932) (lf 8456355886) (lf 8456355886))) (node (node (lf 25840603750411) (lf 8855220865286147522584) (lf 25840603750411) (lf 25840603750411)) (node (lf 11879686289) (lf 9372026947921477763116) (lf 11879686289) (lf 11879686289)) (node (lf 6040502356) (lf 10805411862) (lf 6040502356) (lf 6040502356)) (node (lf 2039929) (lf 747675610717143054) (lf 2039929) (lf 2039929))) (node (node (lf 47282624118807) (lf 9297870667660967264284) (lf 47282624118807) (lf 47282624118807)) (node (lf 4094124059) (lf 9371873831031705026614) (lf 4094124059) (lf 4094124059)) (node (lf 138003542139083) (lf 141300532609094) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105585) (lf 137447141638166) (lf 2105585) (lf 2105585))) (node (node (lf 86441664369572614550798350) (lf 6715398556030482104350) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 9371909873022863589454) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 693629116653715464) (lf 2105565) (lf 2105565)) (node (lf 3514795) (lf 1125990074984267812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001391241) (lf 7895909108658213191704) (lf 92919001391241) (lf 92919001391241)) (node (lf 6789194545579406164104) (lf 7600896320263237877800) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432139) (lf 88520082161676) (lf 14027432139) (lf 14027432139)) (node (lf 16846332147) (lf 891789699281633292) (lf 16846332147) (lf 16846332147))) (node (node (lf 113811198697607) (lf 9150404799263056248856) (lf 113811198697607) (lf 113811198697607)) (node (lf 11363716799950966136868) (lf 9150485876150976970798) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6376054855) (lf 891801247240732698) (lf 6376054855) (lf 6376054855)) (node (lf 2056315) (lf 9003056021156922195982) (lf 2056315) (lf 2056315))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107771) (lf 8043681238323460374586) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 1108013062487457896) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 9002758790178584969242) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 9150404802561591132190) (lf 1319071) (lf 1319071)) (node (lf 15369674957) (lf 9298140915524447191126) (lf 15369674957) (lf 15369674957)) (node (lf 16443547813) (lf 9224119709167897591816) (lf 16443547813) (lf 16443547813)) (node (lf 3441021) (lf 9076843010646034153510) (lf 3441021) (lf 3441021)))) (node (node (node (lf 15944059559947) (lf 9150296712871999160344) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686285) (lf 7822347321140702724136) (lf 11879686285) (lf 11879686285)) (node (lf 5302181903) (lf 1157516373229092878) (lf 5302181903) (lf 5302181903)) (node (lf 136905641074869) (lf 9076897039547911536652) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316511015053) (lf 9371864807339775852568) (lf 97316511015053) (lf 97316511015053)) (node (lf 65425170161687) (lf 7379517383576880857140) (lf 65425170161687) (lf 65425170161687)) (node (lf 135254830145734) (lf 1157536165915082788) (lf 135254830145734) (lf 135254830145734)) (node (lf 2072701) (lf 747687700647411734) (lf 2072701) (lf 2072701))) (node (node (lf 120409073901723) (lf 9297996768450533867548) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091037) (lf 9372026955618059157562) (lf 16980091037) (lf 16980091037)) (node (lf 6376087639) (lf 6124949611188743929864) (lf 6376087639) (lf 6376087639)) (node (lf 3440941) (lf 9076843004048964386842) (lf 3440941) (lf 3440941))) (node (node (lf 125355869667493) (lf 8043681222930297585694) (lf 125355869667493) (lf 125355869667493)) (node (lf 118210990497927) (lf 9372081032898448162936) (lf 118210990497927) (lf 118210990497927)) (node (lf 61579698176040) (lf 1107960283043561480) (lf 61579698176040) (lf 61579698176040)) (node (lf 9297843639466133225488) (lf 9224416980828165046342) (lf 9297843639466133225488) (lf 9297843639466133225488))))) (node (node (node (node (lf 872488965) (lf 9371720687753653223440) (lf 9224480049914646020200) (lf 872488965)) (node (lf 1035923583082487942) (lf 9298275992726942973982) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128107132035271) (lf 891801246032773128) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 76973061881868) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 94568470151309) (lf 7600833261072361553944) (lf 94568470151309) (lf 94568470151309)) (node (lf 7583703087) (lf 9371783753541599313964) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 141298250317846) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672215) (lf 9224065669270903930894) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 98966516727954) (lf 6346391615862070296604) (lf 98966516727954) (lf 98966516727954)) (node (lf 8120639513) (lf 9297996782744185028662) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 141298385125414) (lf 14564270233) (lf 14564270233)) (node (lf 1153061709118619838) (lf 1126008766681628694) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14832607389) (lf 7379454321087469649950) (lf 14832607389) (lf 14832607389)) (node (lf 17114325167) (lf 9150566957436944203852) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 891787497707847688) (lf 761937) (lf 761937)) (node (lf 3391829) (lf 9224263839749136498724) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852209157) (lf 9371927853336512643088) (lf 40133852209157) (lf 40133852209157)) (node (lf 92919941079177) (lf 8043591156435308150824) (lf 92919941079177) (lf 92919941079177)) (node (lf 49483124137994) (lf 88520081457164) (lf 49483124137994) (lf 49483124137994)) (node (lf 7584194609) (lf 9002749775282748817420) (lf 7584194609) (lf 7584194609))) (node (node (lf 207182076607324170) (lf 6715425574329711493144) (lf 207182076607324170) (lf 207182076607324170)) (node (lf 16174686353) (lf 7600878309163263246382) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 134151224066070) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 7453376396575170412558) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774806) (lf 6641584557038233780252) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8254873627) (lf 9150548930943806783542) (lf 8254873627) (lf 8254873627)) (node (lf 138003676356763) (lf 1157560357452955718) (lf 138003676356763) (lf 138003676356763)) (node (lf 3482023) (lf 6125057707475405668378) (lf 3482023) (lf 3482023))) (node (node (lf 122608365592731) (lf 6715425577628246376478) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548449) (lf 9150666037728258162766) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 6125057697579801018376) (lf 1777825) (lf 1777825)) (node (lf 3457393) (lf 8560181054193896308774) (lf 3457393) (lf 3457393)))) (node (node (node (lf 756688309946753158) (lf 6346391613663047041048) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12550791341) (lf 7527172394363048755240) (lf 12550791341) (lf 12550791341)) (node (lf 121509793849485) (lf 1107962482066202636) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867093) (lf 8560199054298754662412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837190414786694) (lf 7600896311467144855576) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12685058213) (lf 8043708253324154880046) (lf 12685058213) (lf 12685058213)) (node (lf 5839052823) (lf 1157552657918656538) (lf 5839052823) (lf 5839052823)) (node (lf 69827243499579) (lf 1107963581578444814) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 261225272941174794) (lf 8855247889082935050268) (lf 261225272941174794) (lf 261225272941174794)) (node (lf 4094009373) (lf 7896134307331279798330) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 134151224066156) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 8560181047596826542106) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 7600896314765679738910) (lf 1351717) (lf 1351717)) (node (lf 15302557896) (lf 9372026971011221946454) (lf 15302557896) (lf 15302557896)) (node (lf 15638257831) (lf 9002902895471056437256) (lf 15638257831) (lf 15638257831)) (node (lf 3359103) (lf 1125991174495895590) (lf 3359103) (lf 3359103)))) (node (node (node (lf 15944059559941) (lf 6420223625954293252120) (lf 15944059559941) (lf 15944059559941)) (node (lf 97318390243469) (lf 7896161319033439420456) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 1157536164438687758) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040563618513108) (lf 747675606019391502) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114908697043081) (lf 8855364980474223640600) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802505322663) (lf 7822320306140008218676) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901719) (lf 1098968479837356068) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 90167201529878) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 981886983952629915) (lf 9150485866255372320796) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228341791) (lf 8855365006862502707272) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 630578721870413832) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 1125984577426128922) (lf 3424565) (lf 3424565))) (node (node (lf 30239724216359) (lf 8043699237328807100446) (lf 30239724216359) (lf 30239724216359)) (node (lf 963883583378350214) (lf 141303753916449) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 128108608430249) (lf 639588114377064460) (lf 128108608430249) (lf 128108608430249)) (node (lf 8043483056850111528976) (lf 9076897071433748742214) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 9597689991) (lf 7379517363785671557136) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663461) (lf 6641611585233067819048) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638077641) (lf 1044923633363648520) (lf 15638077641) (lf 15638077641)) (node (lf 68177036410924) (lf 6051225687487578062860) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 112161730035853) (lf 6715398552731947221016) (lf 112161730035853) (lf 112161730035853)) (node (lf 3288670225) (lf 9371846803936382615596) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 141298384551958) (lf 16174948559) (lf 16174948559)) (node (lf 140204310323415) (lf 8560027918612425900046) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 116560313417880) (lf 7379409283991684235292) (lf 116560313417880) (lf 116560313417880)) (node (lf 16711622839) (lf 8043681236124437119030) (lf 16711622839) (lf 16711622839)) (node (lf 6241869851) (lf 1157560355305472038) (lf 6241869851) (lf 6241869851)) (node (lf 2105473) (lf 1107996566926999574) (lf 2105473) (lf 2105473))) (node (node (lf 34636696870935) (lf 8043537107742221467678) (lf 34636696870935) (lf 34636696870935)) (node (lf 516153) (lf 9372026965513663807564) (lf 516153) (lf 516153)) (node (lf 106390194915959185433296928) (lf 1098953083653898248) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359063) (lf 9076707901557701165092) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40134926082057) (lf 9372080975723843518480) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 7600878305864728363048) (lf 128105521160359) (lf 128105521160359)) (node (lf 13826097355) (lf 1157509776025010188) (lf 13826097355) (lf 13826097355)) (node (lf 62129722499121) (lf 7453232280287582666764) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87420906365063) (lf 6863008534118911098904) (lf 87420906365063) (lf 87420906365063)) (node (lf 475188) (lf 9297996778346138517550) (lf 475188) (lf 475188)) (node (lf 16443449557) (lf 141303753916438) (lf 16443449557) (lf 16443449557)) (node (lf 136905775554777) (lf 9076689875064563744782) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14563877001) (lf 7600815248872875294748) (lf 14563877001) (lf 14563877001)) (node (lf 12819325083) (lf 9298140897932261146678) (lf 12819325083) (lf 12819325083)) (node (lf 1126021967399051418) (lf 1098989370558283850) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3375377) (lf 738675008532152346) (lf 3375377) (lf 3375377))) (node (node (lf 999903581619609754) (lf 7896017198347805163550) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 2105529) (lf 9372062995410194464846) (lf 2105529) (lf 2105529)) (node (lf 1892581) (lf 9076536749378697986056) (lf 1892581) (lf 1892581)) (node (lf 3424633) (lf 9224263840848648126502) (lf 3424633) (lf 3424633)))) (node (node (node (lf 900812294652559497) (lf 6862900447727854010392) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1523886) (lf 8043681228427855724584) (lf 1523886) (lf 1523886)) (node (lf 1695823) (lf 88520215674894) (lf 1695823) (lf 1695823)) (node (lf 68177774944340) (lf 9224281840953506480140) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 9346855575561) (lf 7822320290746845429784) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9371909855430677545006) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 1157559254988521498) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067032763) (lf 747682203089190934) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 87421711769747) (lf 8043600157037493141532) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107373) (lf 8043735281518988918842) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 137449758998636) (lf 16980353243) (lf 16980353243)) (node (lf 3490077) (lf 9224263834251578359834) (lf 3490077) (lf 3490077))) (node (node (lf 24191940468740) (lf 8855274911780210950174) (lf 24191940468740) (lf 24191940468740)) (node (lf 47284235075655) (lf 9150666044325327929434) (lf 47284235075655) (lf 47284235075655)) (node (lf 1108013067185733798) (lf 909801898767892488) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3539327) (lf 8560199086184591867974) (lf 3539327) (lf 3539327)))) (node (node (node (lf 42334217707533) (lf 7379454317788934766616) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 9371909852132142661672) (lf 3288719399) (lf 3288719399)) (node (lf 999913480378728646) (lf 141296774512654) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 9298262528114529304756) (lf 78072573509646) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7674638256168252833928) (lf 7896161310237346398232) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135252279746726) (lf 9371864822732938641460) (lf 135252279746726) (lf 135252279746726)) (node (lf 5973385241) (lf 1107975676944629796) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 891803990382395414) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537051025421) (lf 8855419025868775440412) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341879) (lf 9150666034429723279432) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 5682236760618164142088) (lf 14967070935) (lf 14967070935)) (node (lf 3408193) (lf 7305658340891777351716) (lf 3408193) (lf 3408193))) (node (node (lf 3624206375) (lf 8043708244528061857822) (lf 3624206375) (lf 3624206375)) (node (lf 1646665) (lf 639585916092006408) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 7305550241306580729868) (lf 136905372803241) (lf 136905372803241)) (node (lf 6715326490739862650896) (lf 9003056054142271029322) (lf 6715326490739862650896) (lf 6715326490739862650896))))) (node (node (node (node (lf 13355835527) (lf 9371765723749927010320) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 7895990182247599030312) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012041) (lf 1157559253780561928) (lf 15638012041) (lf 15638012041)) (node (lf 8523472943) (lf 8559982881516640485388) (lf 8523472943) (lf 8523472943))) (node (node (lf 43431850270731) (lf 7600842268271616311320) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879702697) (lf 8043735273822407524396) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 141300800765974) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957968232630) (lf 9224110705267177717774) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 47832447049751) (lf 7895918118056491204636) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416524441) (lf 9371864823832450269238) (lf 12416524441) (lf 12416524441)) (node (lf 6107521051) (lf 1157536168196784198) (lf 6107521051) (lf 6107521051)) (node (lf 1056881) (lf 1108013059601661974) (lf 1056881) (lf 1056881))) (node (node (lf 52231030431771) (lf 7379472335485979164702) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 8043744299713359953998) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 6125012661583527231496) (lf 2105567) (lf 2105567)) (node (lf 3408225) (lf 9076843009546522525732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110510650499207) (lf 6715317487938654404632) (lf 110510650499207) (lf 110510650499207)) (node (lf 101716168319113) (lf 8855256902879259574312) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162635) (lf 747686058225090572) (lf 59928820162635) (lf 59928820162635)) (node (lf 140753663295664) (lf 9076545758776975998988) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 113810124972175) (lf 7822239225953552613400) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852204085) (lf 7822320302841473335342) (lf 7852204085) (lf 7852204085)) (node (lf 2007253) (lf 1157515274522755098) (lf 2007253) (lf 2007253)) (node (lf 136905641238745) (lf 9002920913168100835342) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 17044376608779) (lf 9150341751067296202780) (lf 17044376608779) (lf 17044376608779)) (node (lf 1548349) (lf 9372062982216054931510) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1157562556744679498) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 7305658335394219212826) (lf 3490065) (lf 3490065))) (node (node (lf 270367) (lf 7600878300367170224158) (lf 270367) (lf 270367)) (node (lf 9445588753034933305504) (lf 9298239993616737894484) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443580645) (lf 8560036922513145774088) (lf 16443580645) (lf 16443580645)) (node (lf 3539321) (lf 9076707902657212792870) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1812062219) (lf 7822131139562495524888) (lf 1812062219) (lf 1812062219)) (node (lf 11068316686594672459788) (lf 9371846801737359360040) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5302214727) (lf 738678859104550926) (lf 5302214727) (lf 5302214727)) (node (lf 136905641320629) (lf 9224416948942327840780) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82209907429036952849072140) (lf 9150485864056349065240) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309015) (lf 9372026949020989390894) (lf 4228309015) (lf 4228309015)) (node (lf 122060287959238) (lf 1157562553523453978) (lf 122060287959238) (lf 122060287959238)) (node (lf 1144052860663513274) (lf 84669643309078) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 120407060603027) (lf 7896044218846057807900) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058205) (lf 8855419042361449857082) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1126035157578367094) (lf 16980353229) (lf 16980353229)) (node (lf 3457321) (lf 9076707896060143026202) (lf 3457321) (lf 3457321))) (node (node (lf 125905692598437) (lf 7527172388865490616350) (lf 125905692598437) (lf 125905692598437)) (node (lf 118211393167559) (lf 9372081016405773746266) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129453998121) (lf 9003056017858387312648) (lf 62129453998121) (lf 62129453998121)) (node (lf 7895891089861657165840) (lf 9224281872839343685702) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 2804031208790383738884) (lf 7895963151853741735960) (lf 2804031208790383738884) (lf 2804031208790383738884)) (node (lf 11879702671) (lf 9372026945722454507560) (lf 11879702671) (lf 11879702671)) (node (lf 999913480378695822) (lf 1157560353694859278) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511223) (lf 6051225688587089690638) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295441555) (lf 9371909843336049639448) (lf 14295441555) (lf 14295441555)) (node (lf 3825655861) (lf 9298140896832749518900) (lf 3825655861) (lf 3825655861)) (node (lf 14564384981) (lf 891803996489564198) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 1098969576328445974) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020239958042) (lf 9372026939125384740892) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325111) (lf 9372062992111659581512) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 7453124191697502322696) (lf 14967038159) (lf 14967038159)) (node (lf 3522881) (lf 9002758795676143108132) (lf 3522881) (lf 3522881))) (node (node (lf 127005338443943) (lf 8855401012569777553438) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 88519813021704) (lf 57730333745161) (lf 57730333745161)) (node (lf 9150666052579048063144) (lf 9002650696090946486284) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 7600770206279531741200) (lf 1126010965705195594) (lf 7600770206279531741200) (lf 7600770206279531741200)))))) (node (node (node (node (node (lf 81924) (lf 6641584550441164013584) (lf 1108013059601694824) (lf 81924)) (node (lf 127005338427527) (lf 9371927861033094037534) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564270279) (lf 738678858701897736) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930637) (lf 891789696731103244) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479126669) (lf 9371702677753190219800) (lf 112710479126669) (lf 112710479126669)) (node (lf 855780697969049742) (lf 9371765739143089799212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965261) (lf 90162369667094) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672243) (lf 693632415188598798) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14295474329) (lf 9372062965723380514840) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 9372080995515052818484) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 1044926383820439590) (lf 16711885013) (lf 16711885013)) (node (lf 140204578889951) (lf 108858899480598) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 14832345243) (lf 6641584558137745408030) (lf 14832345243) (lf 14832345243)) (node (lf 12819292319) (lf 9298122895628379537484) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 693629111150755848) (lf 17114587295) (lf 17114587295)) (node (lf 3391821) (lf 891802893421166628) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541129293829) (lf 7896134284241535614992) (lf 22541129293829) (lf 22541129293829)) (node (lf 89464347826477860678565896) (lf 7600869298665473605672) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081278475) (lf 725157614727577612) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 7305649320498383061004) (lf 1974385) (lf 1974385))) (node (node (lf 43432789794827) (lf 9150368770466037219352) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686381) (lf 9298276000423524368428) (lf 16174686381) (lf 16174686381)) (node (lf 704596) (lf 8657928214) (lf 704596) (lf 704596)) (node (lf 66528440393833) (lf 9002758783581515202574) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 8254890043) (lf 9371900852629469298742) (lf 8254890043) (lf 8254890043)) (node (lf 121510733373595) (lf 1098987171535028294) (lf 121510733373595) (lf 121510733373595)) (node (lf 3416479) (lf 1108019656671526934) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550765582) (lf 6862972508620426952734) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 8855419053356566134862) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 9002704737087451774984) (lf 1810593) (lf 1810593)) (node (lf 3539297) (lf 9076897052742051069988) (lf 3539297) (lf 3539297)))) (node (node (node (lf 110511187435657) (lf 8043483061248158040088) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034123428) (lf 7822257249148155150376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 141296640294924) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846348531) (lf 9002902897670079692812) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198828687) (lf 9297978751853001097240) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622757) (lf 9298077843139431333934) (lf 12416622757) (lf 12416622757)) (node (lf 7986733143) (lf 909815645750247450) (lf 7986733143) (lf 7986733143)) (node (lf 69827377979483) (lf 9076842997451894620174) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 50029859659787) (lf 9371720694350722990108) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094074925) (lf 9150485882748046737466) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 1157560359734657128) (lf 8389369941) (lf 8389369941)) (node (lf 3473689) (lf 9076545766473557393434) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 9371765731446508404766) (lf 1319069) (lf 1319069)) (node (lf 125358554317000) (lf 9371927891819419615318) (lf 125358554317000) (lf 125358554317000)) (node (lf 1876133) (lf 7453376393276635529224) (lf 1876133) (lf 1876133)) (node (lf 3473789) (lf 9224416963235979001894) (lf 3473789) (lf 3473789)))) (node (node (node (lf 24740152582155) (lf 9297870665461944008728) (lf 24740152582155) (lf 24740152582155)) (node (lf 12684992677) (lf 7896134297435675148328) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 891801246435426318) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104664461525) (lf 9224479999337111142412) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114908697059469) (lf 7822347312344609701912) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 7896026217641687826484) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1044925284308811812) (lf 1777753) (lf 1777753)) (node (lf 68727732084845) (lf 891802890870751254) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120409073868947) (lf 9371783744745506291740) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 9372080998813587701818) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 7305541231908302716936) (lf 6376087631) (lf 6376087631)) (node (lf 3457325) (lf 9224416956638909235226) (lf 3457325) (lf 3457325))) (node (node (lf 125356406538405) (lf 9150485867354883948574) (lf 125356406538405) (lf 125356406538405)) (node (lf 127007083520135) (lf 141302814277665) (lf 127007083520135) (lf 127007083520135)) (node (lf 65977744687144) (lf 1125974681821478920) (lf 65977744687144) (lf 65977744687144)) (node (lf 9371630615761105649680) (lf 1098987168515063878) (lf 9371630615761105649680) (lf 9371630615761105649680))))) (node (node (node (node (lf 2483101701) (lf 6715398548333900709904) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999046) (lf 9372080983420424912926) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107668906183) (lf 1157533965012746248) (lf 128107668906183) (lf 128107668906183)) (node (lf 68177238007884) (lf 1098955282677153804) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 112160656195725) (lf 7895981166252251250712) (lf 112160656195725) (lf 112160656195725)) (node (lf 3288703017) (lf 7822320301741961707564) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 91262015512598) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672183) (lf 6125057700878335901710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 116558702772370) (lf 6641539521041959993372) (lf 116558702772370) (lf 116558702772370)) (node (lf 12416639157) (lf 9371783759039157452854) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 1098969579348983846) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099733975230) (lf 1044946171204288534) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117414157133615939724) (lf 7600815249972386922526) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325151) (lf 9371927886321861476428) (lf 17114325151) (lf 17114325151)) (node (lf 1056861) (lf 909801896485765128) (lf 1056861) (lf 1056861)) (node (lf 3424597) (lf 8560199067492894195748) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 9150666003643397701648) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 8855247895680004816936) (lf 128104447402149) (lf 128104447402149)) (node (lf 49483258355722) (lf 141296639590412) (lf 49483258355722) (lf 49483258355722)) (node (lf 7584161841) (lf 9076536751577721241612) (lf 7584161841) (lf 7584161841))) (node (node (lf 351297264683180042) (lf 7379508360984463310872) (lf 351297264683180042) (lf 351297264683180042)) (node (lf 3959873589) (lf 7896026214343152943150) (lf 3959873589) (lf 3959873589)) (node (lf 7852466261) (lf 134149076582422) (lf 7852466261) (lf 7852466261)) (node (lf 113643749955258445145505848) (lf 8560181040999756775438) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107210760) (lf 6715371533333206204444) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11585104751533025091610) (lf 9298122883533751631926) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003407790235) (lf 1157562556476244038) (lf 138003407790235) (lf 138003407790235)) (node (lf 3514795) (lf 7305649328194964455450) (lf 3514795) (lf 3514795))) (node (node (lf 122608365592719) (lf 6862999530218191224862) (lf 122608365592719) (lf 122608365592719)) (node (lf 2105533) (lf 9298239990318203011150) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 7305649318299359805448) (lf 2105553) (lf 2105553)) (node (lf 3482023) (lf 891803992932794406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900803498022609030) (lf 6420178589958019465240) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12483674284) (lf 7600959370658021179432) (lf 12483674284) (lf 12483674284)) (node (lf 14027432077) (lf 1107974028415385612) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867061) (lf 909804097791148044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354318991) (lf 7896044216647034552344) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443220149) (lf 9150512897748741242926) (lf 16443220149) (lf 16443220149)) (node (lf 7986667543) (lf 88521021685786) (lf 7986667543) (lf 7986667543)) (node (lf 69277555056730) (lf 1125977980356362254) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 405340461017030666) (lf 6863008536317934354460) (lf 405340461017030666) (lf 405340461017030666)) (node (lf 8389107757) (lf 8043708259921224646714) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 141303619682412) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 891797395863027738) (lf 3391773) (lf 3391773))) (node (node (lf 29139809902597) (lf 7822257243650597011486) (lf 29139809902597) (lf 29139809902597)) (node (lf 15302557900) (lf 9298276023513268551766) (lf 15302557900) (lf 15302557900)) (node (lf 16577781959) (lf 9076689871766028861448) (lf 16577781959) (lf 16577781959)) (node (lf 3383707) (lf 9076897053841562697766) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42332338626565) (lf 6641584554839210524696) (lf 42332338626565) (lf 42332338626565)) (node (lf 103915460010125) (lf 8855392010868080934952) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813078204559) (lf 1044923633766301710) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298276040563618513076) (lf 891790796242731022) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6493974569610265067656) (lf 9150512885654113337368) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 104465954168998) (lf 7896107282434980642868) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973401625) (lf 1157559255659610148) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658419772) (lf 1098968476816801814) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 981886983818403986) (lf 9371846795140289593372) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341883) (lf 9150512912042392404040) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 9002641686692668473352) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 9076897047244492931098) (lf 3359031) (lf 3359031))) (node (node (lf 29689901285415) (lf 9298077834343338311710) (lf 29689901285415) (lf 29689901285415)) (node (lf 1035941177416278150) (lf 141304022384673) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835899593) (lf 5682236762817187397644) (lf 136904835899593) (lf 136904835899593)) (node (lf 8855139796094808195088) (lf 9224471024023693590598) (lf 8855139796094808195088) (lf 8855139796094808195088))))) (node (node (node (node (lf 11208302727) (lf 7527091316375616405520) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 6715398561528040243240) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 1157552656710696968) (lf 14027399305) (lf 14027399305)) (node (lf 8523751503) (lf 6125012663782550487052) (lf 8523751503) (lf 8523751503))) (node (node (lf 918828892453732493) (lf 6862972505321892069400) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703081) (lf 9371864818334892130348) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 108862456250390) (lf 14027448465) (lf 14027448465)) (node (lf 140204310323383) (lf 738668411462385678) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30238650343447) (lf 7526983236581629083676) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 8855337975369133785142) (lf 12416622761) (lf 12416622761)) (node (lf 67626206978123) (lf 1125991177113255974) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056895) (lf 1126010965704917014) (lf 1056895) (lf 1056895))) (node (node (lf 52228882915351) (lf 9150341752166807830558) (lf 52228882915351) (lf 52228882915351)) (node (lf 516145) (lf 9298276018015710412876) (lf 516145) (lf 516145)) (node (lf 1827037) (lf 1107960283042856968) (lf 1827037) (lf 1827037)) (node (lf 3359067) (lf 9224281854147646013476) (lf 3359067) (lf 3359067)))) (node (node (node (lf 324281164477046788) (lf 5829873772398985314328) (lf 324281164477046788) (lf 324281164477046788)) (node (lf 128104447402121) (lf 7822239234749645635624) (lf 128104447402121) (lf 128104447402121)) (node (lf 14631403723) (lf 738678858970333196) (lf 14631403723) (lf 14631403723)) (node (lf 111225898279994892218925104) (lf 8560036924712169029644) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 96216999387271) (lf 7379517368183718068248) (lf 96216999387271) (lf 96216999387271)) (node (lf 475190) (lf 9371783754641110941742) (lf 475190) (lf 475190)) (node (lf 1777877) (lf 137449758998550) (lf 1777877) (lf 1777877)) (node (lf 136905775456473) (lf 9224263827654508593166) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119309428007049) (lf 7895963154052764991516) (lf 119309428007049) (lf 119309428007049)) (node (lf 16845889723) (lf 9150666024534118629430) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029609626) (lf 1098989368410800202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408145) (lf 9002749782979330211866) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627843104910) (lf 8043591150937750011934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 9372081009808703979598) (lf 1450145) (lf 1450145)) (node (lf 1990885) (lf 9224110701968642834440) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 8560199068592405823526) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006739467) (lf 7379409281792660979736) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 8855337967672552390696) (lf 1417261) (lf 1417261)) (node (lf 44535523139655) (lf 141296773808142) (lf 44535523139655) (lf 44535523139655)) (node (lf 68177774944308) (lf 1044912086612508684) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 26939175854089) (lf 7896107267041817853976) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655847) (lf 8855419035764380090414) (lf 3825655847) (lf 3825655847)) (node (lf 135804250415303) (lf 1107974029354909722) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578660539) (lf 891797393312530454) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 102815008792731) (lf 9371765730346996776988) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107357) (lf 8043744288718243676218) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 141304022384748) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 8560199061995336056858) (lf 3359007) (lf 3359007))) (node (node (lf 28589986979844) (lf 9150422816960100646942) (lf 28589986979844) (lf 28589986979844)) (node (lf 5235081287) (lf 9298239996915272777818) (lf 5235081287) (lf 5235081287)) (node (lf 1908841) (lf 9002920909869565952008) (lf 1908841) (lf 1908841)) (node (lf 5829855753602429288464) (lf 909835983628353606) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 24740957888517) (lf 7527028270378879615000) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228243495) (lf 8855419032465845207080) (lf 4228243495) (lf 4228243495)) (node (lf 8191291231262545068174) (lf 1098966829294845966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298276040562678857908) (lf 1098956382188781582) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269907) (lf 8043744270026546003992) (lf 1269907) (lf 1269907)) (node (lf 1107989974287311014) (lf 8855364995867386429492) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120901705) (lf 1157560355171254308) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 909818389160312854) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129237069837) (lf 9150566931048665137180) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 9298239987019668127816) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 6051171642093026263048) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 7453232293481722200100) (lf 3440961) (lf 3440961))) (node (node (lf 3624255527) (lf 8043735266125826129950) (lf 3624255527) (lf 3624255527)) (node (lf 57729796874311) (lf 725157614459142152) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789159081) (lf 7453124193896525578252) (lf 132506789159081) (lf 132506789159081)) (node (lf 6862900443329807499280) (lf 9076843030437243453514) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 13356032135) (lf 8043618164838932889616) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 8855220874082240544808) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 1107974028146950152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8456634446) (lf 693631315676971020) (lf 8456634446) (lf 8456634446))) (node (node (lf 25840603766799) (lf 7822203197156533583896) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 9371900847131911159852) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 127554154201110) (lf 16174948553) (lf 16174948553)) (node (lf 9150697582724241866934) (lf 7305658328797149446158) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29688827412503) (lf 8043492070646436053020) (lf 29688827412503) (lf 29688827412503)) (node (lf 16711622825) (lf 7896134305132256542774) (lf 16711622825) (lf 16711622825)) (node (lf 8255135771) (lf 1044943976006484038) (lf 8255135771) (lf 8255135771)) (node (lf 2105599) (lf 1126027458379579414) (lf 2105599) (lf 2105599))) (node (node (lf 34636696838159) (lf 8043555122140730982430) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 8855401038958056620110) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 7305604282303086018568) (lf 1826977) (lf 1826977)) (node (lf 3440993) (lf 9224416962136467374116) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92919001325703) (lf 6862891440528599253016) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 9150404808059149271080) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625469003) (lf 891801246301208588) (lf 59929625469003) (lf 59929625469003)) (node (lf 1153054011328954544) (lf 9224119711366920847372) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 113811198713999) (lf 7896026202248525037592) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094074917) (lf 7896107279136445759534) (lf 4094074917) (lf 4094074917)) (node (lf 1761367) (lf 747686059164614682) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812229816) (lf 9076707889463073259534) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 32437673631771) (lf 9297915703657241051164) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 9372080996614564446262) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 141302814310504) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 7453232287984164061210) (lf 3522833) (lf 3522833))) (node (node (lf 270365) (lf 7896026205547059920926) (lf 270365) (lf 270365)) (node (lf 14295867593) (lf 9372026969911710318676) (lf 14295867593) (lf 14295867593)) (node (lf 1908965) (lf 747672312182259720) (lf 1908965) (lf 1908965)) (node (lf 3375485) (lf 9224281855247157641254) (lf 3375485) (lf 3375485)))) (node (node (node (lf 5033287691) (lf 7895918115857467949080) (lf 5033287691) (lf 5033287691)) (node (lf 11068532865973856010252) (lf 8855355982071061905448) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 43435743043599) (lf 738668412871671822) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664576213) (lf 1098955282677858316) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 9298059816646293913624) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3691307031) (lf 9298276001523035996206) (lf 3691307031) (lf 3691307031)) (node (lf 135254830153943) (lf 747687708901818404) (lf 135254830153943) (lf 135254830153943)) (node (lf 1144052860663316666) (lf 1098962979258581014) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 120409073885339) (lf 8043618171436002656284) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091061) (lf 9150566947541339553850) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1157562559697469558) (lf 14832738461) (lf 14832738461)) (node (lf 3506473) (lf 9224281848650087874586) (lf 3506473) (lf 3506473))) (node (node (lf 125906229469349) (lf 7600959365160463040542) (lf 125906229469349) (lf 125906229469349)) (node (lf 127007486189767) (lf 9298276037806919712880) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 9076842994153359736840) (lf 66527500509225) (lf 66527500509225)) (node (lf 8043465042451602014224) (lf 1044943972449714246) (lf 8043465042451602014224) (lf 8043465042451602014224)))) (node (node (node (lf 2804103266384421666820) (lf 8043537104443686584344) (lf 2804103266384421666820) (lf 2804103266384421666820)) (node (lf 12819226791) (lf 9298275998224501112872) (lf 12819226791) (lf 12819226791)) (node (lf 999912930287337614) (lf 1125988427059118094) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440148023) (lf 6125012664882062114830) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147990675) (lf 9150566928849641881624) (lf 12147990675) (lf 12147990675)) (node (lf 3825655849) (lf 9150666023434607001652) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 891803994342080550) (lf 14564384969) (lf 14564384969)) (node (lf 8523833463) (lf 1107976775717404694) (lf 8523833463) (lf 8523833463))) (node (node (lf 85837127663781805736280076) (lf 9372062967922403770396) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 9372081006510169096264) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 8559928836122088685576) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 9076545771971115532324) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 9371909846634584522782) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532535098593321030) (lf 141296371154952) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8855486620552901755048) (lf 9224011624975863758860) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 7895918111459421437968) (lf 9076897073632771997770) (lf 7895918111459421437968) (lf 7895918111459421437968)))))) (node (node (node (node (node (lf 1204359) (lf 6715371526736136437776) (lf 1126027458379612264) (lf 1204359)) (node (lf 819750800968704134) (lf 9150666011339979096094) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15638012103) (lf 747686057956655112) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930605) (lf 909804095509020684) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552868493) (lf 6420241640352802766872) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 7379535393577343860780) (lf 3288719405) (lf 3288719405)) (node (lf 5436448785) (lf 90170758299670) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538391) (lf 9002704740385986658318) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295670937) (lf 9372080980121890029592) (lf 14295670937) (lf 14295670937)) (node (lf 3825541145) (lf 7379535399074901999670) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 1157552658723962918) (lf 14564368537) (lf 14564368537)) (node (lf 140204578889919) (lf 1098987168514752534) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12684861581) (lf 6715371534432717832222) (lf 12684861581) (lf 12684861581)) (node (lf 17114325175) (lf 9371909871923351961676) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 738665108095549448) (lf 778329) (lf 778329)) (node (lf 3457357) (lf 9002902910864219226148) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133315338245) (lf 8043708236831480463376) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318121824421) (lf 7822230227550390878248) (lf 97318121824421) (lf 97318121824421)) (node (lf 49483258363979) (lf 1157503178955145228) (lf 49483258363979) (lf 49483258363979)) (node (lf 7584194665) (lf 8560027917512914272268) (lf 7584194665) (lf 7584194665))) (node (node (lf 43433863536651) (lf 9297942723055982067736) (lf 43433863536651) (lf 43433863536651)) (node (lf 11879653521) (lf 9372080991117006307372) (lf 11879653521) (lf 11879653521)) (node (lf 737364) (lf 17247862806) (lf 737364) (lf 737364)) (node (lf 66528305946681) (lf 9076545759876487626766) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31337759301641) (lf 6346436651858344083484) (lf 31337759301641) (lf 31337759301641)) (node (lf 4228341787) (lf 8043744286519220420662) (lf 4228341787) (lf 4228341787)) (node (lf 138003676356811) (lf 1157559257941311558) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424517) (lf 1126034055449444374) (lf 3424517) (lf 3424517))) (node (node (lf 105014032031887) (lf 7379481342685233922078) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 9298140911126400680014) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 9076491713382424199176) (lf 1777873) (lf 1777873)) (node (lf 3408241) (lf 9224471005331995918372) (lf 3408241) (lf 3408241)))) (node (node (node (lf 110512261177481) (lf 9371648634557661675544) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034123400) (lf 7896044225443127574568) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832738507) (lf 1098966829160628236) (lf 14832738507) (lf 14832738507)) (node (lf 137455464251635) (lf 9076689873965052117004) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 783713206245908614) (lf 9371765728147973521432) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025317) (lf 9371864819434403758126) (lf 134702591025317) (lf 134702591025317)) (node (lf 6376054807) (lf 1157536165243994138) (lf 6376054807) (lf 6376054807)) (node (lf 69827377979451) (lf 9224416950041839468558) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50031738740763) (lf 6862972507520915324956) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 8043699252721969889338) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1126027460996972648) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 9224119719063502241818) (lf 3490073) (lf 3490073))) (node (node (lf 1319065) (lf 7379535385880762466334) (lf 1319065) (lf 1319065)) (node (lf 14228750536) (lf 9150666042126304673878) (lf 14228750536) (lf 14228750536)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375)) (node (lf 3506557) (lf 1098969576329019430) (lf 3506557) (lf 3506557)))) (node (node (node (lf 24740957888523) (lf 9371657641756916432920) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611185293) (lf 8855364989270316662824) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 1157533965415399438) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461493) (lf 693632409685639182) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 97316511015049) (lf 7896134288639582126104) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407757334) (lf 9371765743541136310324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 1157552658589745188) (lf 5973401685) (lf 5973401685)) (node (lf 68727732084829) (lf 909817289648668694) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 837756402579759250) (lf 7896107269240841109532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341815) (lf 9298077857433082495048) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 7453115184498247565320) (lf 8523604059) (lf 8523604059)) (node (lf 3506477) (lf 1098962979259252762) (lf 3506477) (lf 3506477))) (node (node (lf 125356406571173) (lf 9298059819944828796958) (lf 125356406571173) (lf 125356406571173)) (node (lf 118211393151111) (lf 17247862817) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789404873) (lf 9076897037348888281096) (lf 132506789404873) (lf 132506789404873)) (node (lf 5829873768000938803216) (lf 1107994367904022598) (lf 5829873768000938803216) (lf 5829873768000938803216))))) (node (node (node (node (lf 2483134469) (lf 7600842263873569800208) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981531652230) (lf 7379472340983537303592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 909815644542287880) (lf 119310502125705) (lf 119310502125705)) (node (lf 68177238007852) (lf 1107962482066112524) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 112161729937549) (lf 9371720692151699734552) (lf 112161729937549) (lf 112161729937549)) (node (lf 3288702993) (lf 7896107278036934131756) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 91270269943830) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 7305649321597894688782) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 116560313385106) (lf 6715326497336932417564) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416639145) (lf 7822320307239519846454) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 1157559255793827878) (lf 1794139) (lf 1794139)) (node (lf 1153061709118423230) (lf 111057922768918) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1302559) (lf 7822176178857304195102) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 9150666036628746534988) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056857) (lf 1044909887320145928) (lf 1056857) (lf 1056857)) (node (lf 3473749) (lf 909817291930681380) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40133852274697) (lf 9372026932528314974224) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 9150395800859894513704) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410416455883) (lf 725164211797442572) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722695761) (lf 9224110704167666089996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 351306060776202250) (lf 7600869289869380583448) (lf 351306060776202250) (lf 351306060776202250)) (node (lf 3892756532) (lf 9371765740242601426990) (lf 3892756532) (lf 3892756532)) (node (lf 7852499029) (lf 141303619682326) (lf 7852499029) (lf 7852499029)) (node (lf 113643749955257345633878072) (lf 891790798793261070) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774792) (lf 6862945485923151052828) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107355) (lf 9371909859828724056118) (lf 12685107355) (lf 12685107355)) (node (lf 1126021967399051466) (lf 1157552661139882058) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3547567) (lf 7453223280784909303834) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802187406) (lf 7379508364282998194206) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1515697) (lf 9372026966613175435342) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 7453223270889304653832) (lf 1712289) (lf 1712289)) (node (lf 3375481) (lf 9002902911963730853926) (lf 3375481) (lf 3375481)))) (node (node (node (lf 900812294115631238) (lf 6641539518842936737816) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1425580) (lf 7822320299542938452008) (lf 1425580) (lf 1425580)) (node (lf 14832738445) (lf 1157560353560641548) (lf 14832738445) (lf 14832738445)) (node (lf 66528305913909) (lf 9002920912068589207564) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354310790) (lf 8043618169236979400728) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16443154597) (lf 9298086850338686091310) (lf 16443154597) (lf 16443154597)) (node (lf 65427317907479) (lf 141297579819034) (lf 65427317907479) (lf 65427317907479)) (node (lf 68177976049722) (lf 9224470993237368012814) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 405355854179819530) (lf 7379517370382741323804) (lf 405355854179819530) (lf 405355854179819530)) (node (lf 8389107741) (lf 9298086856935755857978) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 135250735710316) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 9002902905366661087258) (lf 3440925) (lf 3440925))) (node (node (lf 29140078338053) (lf 7896044219945569435678) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 9372062999808240975958) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9224263824355973709832) (lf 16577781927) (lf 16577781927)) (node (lf 3441023) (lf 9224471006431507546150) (lf 3441023) (lf 3441023)))) (node (node (node (lf 24740957921293) (lf 6715371531134182948888) (lf 24740957921293) (lf 24740957921293)) (node (lf 846773498580074636) (lf 8043744278822639026216) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439694991) (lf 1157552657113350158) (lf 122609439694991) (lf 122609439694991)) (node (lf 9298276040563618382004) (lf 909805195020648462) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7674638256168252850316) (lf 9298086838244058185752) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 8043681235024925491252) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973385289) (lf 1107975676205760545) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672658288700) (lf 1107975676205760534) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 981886983952621714) (lf 8043699236229295472668) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228309039) (lf 9298113886230101524552) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 9224002615577585745928) (lf 6375989279) (lf 6375989279)) (node (lf 3506491) (lf 9224470999834437779482) (lf 3506491) (lf 3506491))) (node (node (lf 29689901285415) (lf 9371864810638310735902) (lf 29689901285415) (lf 29689901285415)) (node (lf 1035945575462789254) (lf 725156514947497992) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474212521) (lf 6051171644292049518604) (lf 128108474212521) (lf 128108474212521)) (node (lf 9371648630159615164432) (lf 9224480031222948347974) (lf 9371648630159615164432) (lf 9371648630159615164432))))) (node (node (node (node (lf 13355786375) (lf 7896026197850478526480) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 7379481348182792060968) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638143177) (lf 141296371859464) (lf 15638143177) (lf 15638143177)) (node (lf 8523751471) (lf 7305604284502109274124) (lf 8523751471) (lf 8523751471))) (node (node (lf 1171471) (lf 7379481339386699038744) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 7896134299634698403884) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 141300532297750) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363734) (lf 9002749776382260445198) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 47830836387863) (lf 7600770212876601507868) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 9150485880549023481910) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 1157562554328760358) (lf 6376087579) (lf 6376087579)) (node (lf 1056893) (lf 127550597431318) (lf 1056893) (lf 1056893))) (node (node (lf 34636696870927) (lf 9297915704756752678942) (lf 34636696870927) (lf 34636696870927)) (node (lf 499769) (lf 9372062994310682837068) (lf 499769) (lf 499769)) (node (lf 1827033) (lf 1125974681820774408) (lf 1827033) (lf 1827033)) (node (lf 3490139) (lf 1044925280752042020) (lf 3490139) (lf 3490139)))) (node (node (node (lf 324281165013917700) (lf 6198808653873847435288) (lf 324281165013917700) (lf 324281165013917700)) (node (lf 97318121808009) (lf 7896026211044618059816) (lf 97318121808009) (lf 97318121808009)) (node (lf 14631420107) (lf 738667313360044044) (lf 14631420107) (lf 14631420107)) (node (lf 140753663492304) (lf 747674511205515276) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 113809185431687) (lf 7527091320773662916632) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 7527172397661583638574) (lf 1482805) (lf 1482805)) (node (lf 16443482325) (lf 141304022384662) (lf 16443482325) (lf 16443482325)) (node (lf 136905775456441) (lf 8560199055398266290190) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 972878685320454280) (lf 8043537106642709839900) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845856923) (lf 9298239977124063477814) (lf 16845856923) (lf 16845856923)) (node (lf 1126020867820175514) (lf 1157559258209747018) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3440913) (lf 9076536759274302636058) (lf 3440913) (lf 3440913))) (node (node (lf 999903581619609742) (lf 6863008537417445982238) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105521) (lf 8855419056655101018196) (lf 2105521) (lf 2105521)) (node (lf 1990887) (lf 7305658325498614562824) (lf 1990887) (lf 1990887)) (node (lf 3473785) (lf 909818391442309158) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1812045835) (lf 7526983234382605828120) (lf 1812045835) (lf 1812045835)) (node (lf 59927477723173) (lf 9150485872852442087464) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465227) (lf 725164211931660302) (lf 5436465227) (lf 5436465227)) (node (lf 65978550091828) (lf 9003056020057410568204) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 44531361898505) (lf 8043681219631762702360) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825655831) (lf 9150666020136072118318) (lf 3825655831) (lf 3825655831)) (node (lf 135804653068487) (lf 1157560354500165658) (lf 135804653068487) (lf 135804653068487)) (node (lf 138005018534075) (lf 909811792090447894) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 120407194837147) (lf 7379535384781250838556) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091067) (lf 9298122885732774887482) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 1157560360539963508) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 909811794372542490) (lf 3490079) (lf 3490079))) (node (node (lf 28590255415300) (lf 9297996769550045495326) (lf 28590255415300) (lf 28590255415300)) (node (lf 5771952199) (lf 9372026973210245202010) (lf 5771952199) (lf 5771952199)) (node (lf 66528037642313) (lf 9076707886164538376200) (lf 66528037642313) (lf 66528037642313)) (node (lf 6715299469142098378768) (lf 9002920943954426413126) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 42333143932933) (lf 7600815246673852039192) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154436111) (lf 9150666016837537234984) (lf 3154436111) (lf 3154436111)) (node (lf 936862535504150670) (lf 1157559254183215118) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 1107963581577740302) (lf 2023543) (lf 2023543))) (node (node (lf 10537345171) (lf 8855401009271242670104) (lf 10537345171) (lf 10537345171)) (node (lf 135252682399910) (lf 9298086853637220974644) (lf 135252682399910) (lf 135252682399910)) (node (lf 5973286937) (lf 1125990077601628196) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606779068) (lf 1044926379994693654) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10478020867438799962124) (lf 9298140883638609985564) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8523341871) (lf 9372026963314640552008) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 6124958618387998687240) (lf 17114587355) (lf 17114587355)) (node (lf 3473729) (lf 8560036937906308562980) (lf 3473729) (lf 3473729))) (node (node (lf 100617059377319) (lf 9371900839435329765406) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745223) (lf 639585922534457352) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835670185) (lf 8559928838321111941132) (lf 136904835670185) (lf 136904835670185)) (node (lf 7379409277394614468624) (lf 9224416983027188301898) (lf 7379409277394614468624) (lf 7379409277394614468624))))) (node (node (node (node (lf 891803995215036551) (lf 7896107262643771342864) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 57727112224777) (lf 9150368779262130241576) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 1157560353292206088) (lf 1663051) (lf 1663051)) (node (lf 8456634414) (lf 9002704739286475030540) (lf 8456634414) (lf 8456634414))) (node (node (lf 43432789811215) (lf 7895990173451506008088) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 9371909854331165917228) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 141302814277654) (lf 14027399313) (lf 14027399313)) (node (lf 9372063017957162926262) (lf 7453232281387094294542) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 47281013456919) (lf 8855148809891132719132) (lf 47281013456919) (lf 47281013456919)) (node (lf 16711622809) (lf 8855364996966898057270) (lf 16711622809) (lf 16711622809)) (node (lf 67626072629275) (lf 1157552660871446598) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105597) (lf 134148204101654) (lf 2105597) (lf 2105597))) (node (node (lf 52228882882575) (lf 9371720695450234617886) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564857) (lf 9150548944137946316878) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 7453178234893030866952) (lf 1810649) (lf 1810649)) (node (lf 3473761) (lf 1098968476817391652) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187370119) (lf 7379400274593406222360) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 9371765736944066543656) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710733) (lf 1044923633632083980) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011328954544) (lf 7453376395475658784780) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 96217938911367) (lf 8043600154838469885976) (lf 96217938911367) (lf 96217938911367)) (node (lf 7852236853) (lf 8043681231726390607918) (lf 7852236853) (lf 7852236853)) (node (lf 5973401671) (lf 1157516374034399258) (lf 5973401671) (lf 5973401671)) (node (lf 9445854497302006923448) (lf 9224281842053018107918) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 50029859676187) (lf 9371702679952213475356) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 7822320309438543102010) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 1099005863232700520) (lf 8389369947) (lf 8389369947)) (node (lf 3375385) (lf 8560036932408750424090) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 8043600158137004769310) (lf 270361) (lf 270361)) (node (lf 15369609417) (lf 9372081013107238862932) (lf 15369609417) (lf 15369609417)) (node (lf 15638241445) (lf 9002758780282980319240) (lf 15638241445) (lf 15638241445)) (node (lf 3391869) (lf 1044926380263669798) (lf 3391869) (lf 3391869)))) (node (node (node (lf 5033385995) (lf 8043492068447412797464) (lf 5033385995) (lf 5033385995)) (node (lf 90673421238059478307602444) (lf 9298077839840896450600) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989323) (lf 1157515273717448718) (lf 6375989323) (lf 6375989323)) (node (lf 139104933028053) (lf 1107962482066817036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849055752) (lf 9371846792941266337816) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7986405415) (lf 9372062977818008420398) (lf 7986405415) (lf 7986405415)) (node (lf 135254427492550) (lf 891802896977936420) (lf 135254427492550) (lf 135254427492550)) (node (lf 1135045111048782010) (lf 1107970178647539734) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 102815008776339) (lf 8855274910680699322396) (lf 102815008776339) (lf 102815008776339)) (node (lf 12684992669) (lf 9298140900131284402234) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 5239505895649074839560) (lf 16980353181) (lf 16980353181)) (node (lf 3522857) (lf 1044919783193903130) (lf 3522857) (lf 3522857))) (node (node (lf 125906229502117) (lf 7822320294045380313118) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986823) (lf 9372063014101892137072) (lf 113812943986823) (lf 113812943986823)) (node (lf 65978214719560) (lf 9224416946743304585224) (lf 65978214719560) (lf 65978214719560)) (node (lf 8855121781696298680336) (lf 9003056051943247773766) (lf 8855121781696298680336) (lf 8855121781696298680336)))) (node (node (node (lf 2804103272981692784650) (lf 8855193843688383250456) (lf 2804103272981692784650) (lf 2804103272981692784650)) (node (lf 11745419407) (lf 9372062974519473537064) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 1157562552718147598) (lf 5436465229) (lf 5436465229)) (node (lf 69826975031351) (lf 7305604285601620901902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474323) (lf 9371927857734559154200) (lf 14295474323) (lf 14295474323)) (node (lf 3825655833) (lf 9298239976024551850036) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 1157533967026012198) (lf 16711885015) (lf 16711885015)) (node (lf 8523833439) (lf 1125991174495322134) (lf 8523833439) (lf 8523833439))) (node (node (lf 10478164998020239958028) (lf 9372080982320913285148) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12819325087) (lf 9298086866831360507980) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 639585921125171208) (lf 14967038111) (lf 14967038111)) (node (lf 3424585) (lf 9224119724561060380708) (lf 3424585) (lf 3424585))) (node (node (lf 127004935774343) (lf 8855419026968287068190) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 693629111620550664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150634525732254580904) (lf 693631310174011404) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 8043492064049366286352) (lf 9224471026222716846154) (lf 8043492064049366286352) (lf 8043492064049366286352)))))) (node (node (node (node (node (lf 1196166) (lf 7895963147455695224848) (lf 9224471042715391262824) (lf 1196166)) (node (lf 1035927981531660455) (lf 9372026940224896368670) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13490512009) (lf 1157516372826439688) (lf 13490512009) (lf 13490512009)) (node (lf 62129722466349) (lf 1044912086343401484) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552966797) (lf 7379472332187444281368) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 8043618180232095678508) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 90168610816022) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672231) (lf 9076491716680959082510) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14295670941) (lf 6198817663272125448220) (lf 14295670941) (lf 14295670941)) (node (lf 8120639529) (lf 8043618185729653817398) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 91270270517286) (lf 16711885001) (lf 16711885001)) (node (lf 140204578693311) (lf 1107994367903711254) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 14832345229) (lf 6862945487022662680606) (lf 14832345229) (lf 14832345229)) (node (lf 12819226783) (lf 8855419052257054507084) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 747672307484508168) (lf 761945) (lf 761945)) (node (lf 3490125) (lf 9076689887159191650340) (lf 3490125) (lf 3490125)))) (node (node (node (lf 22541666164741) (lf 9371909838938003128336) (lf 22541666164741) (lf 22541666164741)) (node (lf 101716168335525) (lf 7896017203845363302440) (lf 101716168335525) (lf 101716168335525)) (node (lf 42886054371338) (lf 76968028717068) (lf 42886054371338) (lf 42886054371338)) (node (lf 7584194641) (lf 738667311950757900) (lf 7584194641) (lf 7584194641))) (node (node (lf 43433863667727) (lf 9371729699350954491928) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 7379508373079091216430) (lf 16174686377) (lf 16174686377)) (node (lf 737366) (lf 134148203487254) (lf 737366) (lf 737366)) (node (lf 113643749955258445950943320) (lf 9224119712466432475150) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 48929945346057) (lf 6420223628153316507676) (lf 48929945346057) (lf 48929945346057)) (node (lf 8254906427) (lf 8855401025763917086774) (lf 8254906427) (lf 8254906427)) (node (lf 122610245001371) (lf 1107994370789785670) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 1126035154961088534) (lf 3449251) (lf 3449251))) (node (node (lf 122606218076303) (lf 8043564129339985739806) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548465) (lf 9371927887421373104206) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 9224065665972369047560) (lf 2105561) (lf 2105561)) (node (lf 3441009) (lf 7453376409769309945894) (lf 3441009) (lf 3441009)))) (node (node (node (lf 110512261243017) (lf 6198817661073102192664) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034107016) (lf 8043618178033072422952) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13758980237) (lf 1157559254048997388) (lf 13758980237) (lf 13758980237)) (node (lf 2007157) (lf 9224263826554996965388) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764486) (lf 7379535382582227583000) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443187381) (lf 7896134300734210031662) (lf 16443187381) (lf 16443187381)) (node (lf 7986667591) (lf 1044923634571608090) (lf 7986667591) (lf 7986667591)) (node (lf 68727731871803) (lf 1098956382189486094) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 50031738707979) (lf 7600842270470639566876) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107765) (lf 9371864826031473524794) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1157562558757945448) (lf 8389369933) (lf 8389369933)) (node (lf 3522841) (lf 7453376403172240179226) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 7527109338470707314718) (lf 1319057) (lf 1319057)) (node (lf 15302492360) (lf 9298239994716249522262) (lf 15302492360) (lf 15302492360)) (node (lf 15638257863) (lf 891787500258377736) (lf 15638257863) (lf 15638257863)) (node (lf 3539325) (lf 1107976775717978150) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42333143932939) (lf 6346436649659320827928) (lf 42333143932939) (lf 42333143932939)) (node (lf 12684992653) (lf 9150512894450206359592) (lf 12684992653) (lf 12684992653)) (node (lf 114912858267791) (lf 909815644944941070) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664330421) (lf 738668406630432782) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059465) (lf 8043708241229526974488) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 8043618184630142189620) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401673) (lf 141298250907684) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 1044925280483049494) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 981871590655615122) (lf 8043681221830785957916) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228341807) (lf 9371864833728054919240) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 8559919828922833928200) (lf 6376087583) (lf 6376087583)) (node (lf 3391797) (lf 1107970178648211482) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 9371846796239801221150) (lf 1368103) (lf 1368103)) (node (lf 1035945575865450695) (lf 141303619682337) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136904835915977) (lf 9224479997138087886856) (lf 136904835915977) (lf 136904835915977)) (node (lf 6862891436130552741904) (lf 1126008766681940038) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 1170955695131000837) (lf 8043564121643404345360) (lf 1170955695131000837) (lf 1170955695131000837)) (node (lf 1384489) (lf 7600833269868454576168) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 1157536164036034568) (lf 128106595147913) (lf 128106595147913)) (node (lf 61579966644268) (lf 1125976880844029964) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 918828892453732493) (lf 6641611576436974796824) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7583703085) (lf 9150485875051465343020) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 91268122460182) (lf 14027448521) (lf 14027448521)) (node (lf 135805995245751) (lf 7453223274187839537166) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 116560313417874) (lf 6862900449926877265948) (lf 116560313417874) (lf 116560313417874)) (node (lf 12416639129) (lf 7896107283534492270646) (lf 12416639129) (lf 12416639129)) (node (lf 6241869899) (lf 1107976778603741222) (lf 6241869899) (lf 6241869899)) (node (lf 1153061708849987774) (lf 1098989367538040854) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 17044242358287) (lf 7895963155152276619294) (lf 17044242358287) (lf 17044242358287)) (node (lf 516157) (lf 9298239989218691383372) (lf 516157) (lf 516157)) (node (lf 729121) (lf 74774038626312) (lf 729121) (lf 729121)) (node (lf 3539285) (lf 9002920925262728740900) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40134926016521) (lf 9298275985030361579536) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716168335497) (lf 7379517376979811090472) (lf 101716168335497) (lf 101716168335497)) (node (lf 119860593524939) (lf 693631317086257164) (lf 119860593524939) (lf 119860593524939)) (node (lf 62129722695729) (lf 7305658327697637818380) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 351306061715726346) (lf 7896017195049270280216) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 442420) (lf 8043618181331607306286) (lf 442420) (lf 442420)) (node (lf 1531287651155116117) (lf 135250735710230) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 136905775554793) (lf 9002902898769591320590) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416393353) (lf 7379454319987958022172) (lf 12416393353) (lf 12416393353)) (node (lf 16845873339) (lf 8855419040162426601526) (lf 16845873339) (lf 16845873339)) (node (lf 999920078253801626) (lf 141300801044554) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 8560027925209495666714) (lf 3383707) (lf 3383707))) (node (node (lf 999887088878043278) (lf 7600869293167915466782) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1515681) (lf 9298276019115222040654) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 8560027915313891016712) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408249) (lf 9076689888258703278118) (lf 3408249) (lf 3408249)))) (node (node (node (lf 900812294652502150) (lf 6715326495137909162008) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1523884) (lf 7896107275837910876200) (lf 1523884) (lf 1523884)) (node (lf 990906280989769868) (lf 1157562552583929868) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727329169461) (lf 9076707888363561631756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 7600959361861928157208) (lf 1187857) (lf 1187857)) (node (lf 1098981675520925860) (lf 8855401021365870575662) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426780905495) (lf 1098966830100152346) (lf 65426780905495) (lf 65426780905495)) (node (lf 69277487677498) (lf 738675003700232214) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 405355854314037258) (lf 7896026204447548293148) (lf 405355854314037258) (lf 405355854314037258)) (node (lf 12685107381) (lf 9371873833230728282170) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 141303753916524) (lf 14832853197) (lf 14832853197)) (node (lf 3473693) (lf 9076689881661633511450) (lf 3473693) (lf 3473693))) (node (node (lf 28590255439909) (lf 8043618172535514284062) (lf 28590255439909) (lf 28590255439909)) (node (lf 47834058006599) (lf 9372081014206750490710) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 8560199052099731406856) (lf 15503777959) (lf 15503777959)) (node (lf 3506559) (lf 9224480013630762303526) (lf 3506559) (lf 3506559)))) (node (node (node (lf 42333143965709) (lf 6862945483724127797272) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 9150548923247225389096) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 88520216379406) (lf 122609439662223) (lf 122609439662223)) (node (lf 9150688575524852891828) (lf 1044913185855029262) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252850312) (lf 9371873814539030609944) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135252682408119) (lf 9298059832039456702516) (lf 135252682408119) (lf 135252682408119)) (node (lf 8120901717) (lf 1107975679092113444) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 1125990074983677974) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 9371864809538799108124) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 9150548940839411433544) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 639585915353808904) (lf 8523603999) (lf 8523603999)) (node (lf 3375425) (lf 9224480007033692536858) (lf 3375425) (lf 3375425))) (node (node (lf 3087335463) (lf 7896134291938117009438) (lf 3087335463) (lf 3087335463)) (node (lf 1035945575865442438) (lf 1157502079175065608) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136905372803273) (lf 6124958620587021942796) (lf 136905372803273) (lf 136905372803273)) (node (lf 6641539514444890226704) (lf 1044946171472969802) (lf 6641539514444890226704) (lf 6641539514444890226704))))) (node (node (node (node (lf 11208351879) (lf 9150404794865009737744) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 7600842277067709333544) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564270217) (lf 1098966828892192776) (lf 14564270217) (lf 14564270217)) (node (lf 7583948847) (lf 7453178237092054122508) (lf 7583948847) (lf 7583948847))) (node (node (lf 25839664226315) (lf 7527055291976643887128) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879702701) (lf 9371873825534146887724) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 111061479538710) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968363702) (lf 9076536752677232869390) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 47832447000599) (lf 7822131141761518780444) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622837) (lf 9371846809433940754486) (lf 16711622837) (lf 16711622837)) (node (lf 8255135819) (lf 909835987185123398) (lf 8255135819) (lf 8255135819)) (node (lf 1056889) (lf 1099005860212703254) (lf 1056889) (lf 1056889))) (node (node (lf 52228882915343) (lf 6862963501421172195358) (lf 52228882915343) (lf 52228882915343)) (node (lf 499761) (lf 9372081008709192351820) (lf 499761) (lf 499761)) (node (lf 1827025) (lf 6051225685288554807304) (lf 1827025) (lf 1827025)) (node (lf 3375457) (lf 9003056033251550101540) (lf 3375457) (lf 3375457)))) (node (node (node (lf 84122371432583) (lf 6420169582758764707864) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289445) (lf 8043600163634562908200) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 1157515273583230988) (lf 1679437) (lf 1679437)) (node (lf 140753663492272) (lf 9002758782482003574796) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 96217938927759) (lf 7600878297068635340824) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639461) (lf 7600959373956556062766) (lf 3825639461) (lf 3825639461)) (node (lf 1810645) (lf 738678859909857306) (lf 1810645) (lf 1810645)) (node (lf 136905775325369) (lf 909805197302775822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269787) (lf 8855193845887406506012) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261210) (lf 9372026953419035902006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1126021967331803290) (lf 1157560357721391178) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3457297) (lf 9224110711864247484442) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 7379517371482252951582) (lf 1318945) (lf 1318945)) (node (lf 2105505) (lf 9371927890719907987540) (lf 2105505) (lf 2105505)) (node (lf 16242229476) (lf 7453232278088559411208) (lf 16242229476) (lf 16242229476)) (node (lf 3506553) (lf 9002920926362240368678) (lf 3506553) (lf 3506553)))) (node (node (node (lf 5033271307) (lf 7600770210677578252312) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 9298059825442386935848) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104534087) (lf 738668406630522894) (lf 52232104534087) (lf 52232104534087)) (node (lf 68177573347380) (lf 9076842996352382992396) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 82208726765350394861289480) (lf 8855337958876459368472) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228309031) (lf 9298239972726016966702) (lf 4228309031) (lf 4228309031)) (node (lf 1108007568621101254) (lf 1125988427864424474) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052860663513306) (lf 1044919782924828694) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 102814874558611) (lf 7822257242551085383708) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685058221) (lf 9371909862027747311674) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1157562559563251828) (lf 14832803997) (lf 14832803997)) (node (lf 3424553) (lf 9002920919765170602010) (lf 3424553) (lf 3424553))) (node (node (lf 99517413531813) (lf 9371783745845017919518) (lf 99517413531813) (lf 99517413531813)) (node (lf 5772001351) (lf 9298276025712291807322) (lf 5772001351) (lf 5772001351)) (node (lf 66528037642281) (lf 9224281838754483224584) (lf 66528037642281) (lf 66528037642281)) (node (lf 7379382255796850196496) (lf 9076707920249398837318) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 42334217674757) (lf 7822176175558769311768) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879702695) (lf 9298239969427482083368) (lf 11879702695) (lf 11879702695)) (node (lf 999913480378728590) (lf 1107974028549603342) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827109511255) (lf 1125977980355657742) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147957907) (lf 9150548914451132366872) (lf 12147957907) (lf 12147957907)) (node (lf 1515577) (lf 8855419039062914973748) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 1157562554194542628) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204125884) (lf 91266713174038) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10478164982626875817996) (lf 9371927859933582409756) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8523341855) (lf 9298276015816687157320) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 7305550239107557474312) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 747687705345048612) (lf 3506497) (lf 3506497))) (node (node (lf 96218610196615) (lf 8043744273325080887326) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259986953) (lf 1157503178686709768) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 639588120148426764) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 7526983229984559317008) (lf 1107996566927278154) (lf 7526983229984559317008) (lf 7526983229984559317008))))) (node (node (node (node (lf 1122313) (lf 9150485859658302554128) (lf 1122313) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 6715425583125804515368) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 50033081294923) (lf 1125988426656464904) (lf 50033081294923) (lf 50033081294923)) (node (lf 7516831790) (lf 9076491715581447454732) (lf 7516831790) (lf 7516831790))) (node (node (lf 43433863553039) (lf 8043564126041450856472) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 9371927868729675431980) (lf 11879686313) (lf 11879686313)) (node (lf 6107619413) (lf 7248027670) (lf 6107619413) (lf 6107619413)) (node (lf 9372058511608756486326) (lf 8560036925811680657422) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47282624069655) (lf 9150296715071022415900) (lf 47282624069655) (lf 47282624069655)) (node (lf 1531963) (lf 9150512902146787754038) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 108862456561734) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 135247849947158) (lf 2105593) (lf 2105593))) (node (node (lf 52231030431767) (lf 6641611579735509680158) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564849) (lf 9298122896727891165262) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 8559982879317617229832) (lf 1810641) (lf 1810641)) (node (lf 3490145) (lf 1107975676206350372) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110512261111943) (lf 7600761203478323494936) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160329) (lf 7379535391378320605224) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285802504204) (lf 1157552656979132428) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16577896691) (lf 8560181039900245147660) (lf 16577896691) (lf 16577896691))) (node (node (lf 113810124955783) (lf 8855256894083166552088) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852171301) (lf 8855337970971087274030) (lf 7852171301) (lf 7852171301)) (node (lf 5973401623) (lf 891797393312587802) (lf 5973401623) (lf 5973401623)) (node (lf 9445854496202495295672) (lf 1044913186124136462) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029725442059) (lf 7379472334386467536924) (lf 50029725442059) (lf 50029725442059)) (node (lf 4094124061) (lf 7896107285733515526202) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 1157559260223012968) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 747682207786909722) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 8855256897381701435422) (lf 270353) (lf 270353)) (node (lf 15369674953) (lf 9150566962934502342742) (lf 15369674953) (lf 15369674953)) (node (lf 2007269) (lf 9076545756577952743432) (lf 2007269) (lf 2007269)) (node (lf 3416479) (lf 9003056034351061729318) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 8855148807692109463576) (lf 1155085) (lf 1155085)) (node (lf 11879686309) (lf 9371864816135868874792) (lf 11879686309) (lf 11879686309)) (node (lf 5302214671) (lf 747686058359308302) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028021) (lf 1125976880844734476) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 79724190736521) (lf 7600977376260437671960) (lf 79724190736521) (lf 79724190736521)) (node (lf 7986405399) (lf 9372080992216517935150) (lf 7986405399) (lf 7986405399)) (node (lf 1108007568621101254) (lf 1157533966891794468) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1144052310303523002) (lf 1125984577425457174) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 120407194820755) (lf 9150422815860589019164) (lf 120407194820755) (lf 120407194820755)) (node (lf 16980091053) (lf 9371927876426256826426) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 630578716099051528) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 9003056027753991962650) (lf 3391789) (lf 3391789))) (node (node (lf 98967590600869) (lf 7896107270340352737310) (lf 98967590600869) (lf 98967590600869)) (node (lf 127008023060679) (lf 9372081028500401651824) (lf 127008023060679) (lf 127008023060679)) (node (lf 65978214719528) (lf 1098953083654602760) (lf 65978214719528) (lf 65978214719528)) (node (lf 9150269686876188377104) (lf 9076843028238220197958) (lf 9150269686876188377104) (lf 9150269686876188377104)))) (node (node (node (lf 2804103272981491433476) (lf 9150341748868272947224) (lf 2804103272981491433476) (lf 2804103272981491433476)) (node (lf 12819226767) (lf 9372080988917983051816) (lf 12819226767) (lf 12819226767)) (node (lf 5436465169) (lf 88521021014038) (lf 5436465169) (lf 5436465169)) (node (lf 65978684325942) (lf 7453178238191565750286) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 14295670931) (lf 9150666008041444212760) (lf 14295670931) (lf 14295670931)) (node (lf 8120639543) (lf 9372026952319524274228) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 909818394999078950) (lf 14564384921) (lf 14564384921)) (node (lf 8523800671) (lf 909835981346619414) (lf 8523800671) (lf 8523800671))) (node (node (lf 10537361549) (lf 6346436652957855711262) (lf 10537361549) (lf 10537361549)) (node (lf 17114325179) (lf 8855392030659290234956) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 9002650693891923230728) (lf 17114587343) (lf 17114587343)) (node (lf 3457353) (lf 7453376408669798318116) (lf 3457353) (lf 3457353))) (node (node (lf 100617059360903) (lf 9150566932148176764958) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593320968) (lf 725164211529007112) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 9150666052579047833768) (lf 738667307118805004) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 8855148803294062952464) (lf 9224480033421971603530) (lf 8855148803294062952464) (lf 8855148803294062952464)))))))
set_option maxRecDepth 524288 in
private def p38733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425c7108249040e428616f85cd1c55425e2e181e2a12707f4827816f031e0094010802301a603540df80090016007c83a909307360e7c1d190a120d2211c42990af1092425c858c34901fe21642a2817d0e9a1d3c39387290f161d8c12e90b1048e0b3c2fa864710c242ce27784aea163076c16690b304560f2c24a8a570c7a42c2859c245079617cc52b90b190be181443150afa162075c71690af1c4142c60c79069215a214a857c33304f60942856c84d068a0e8c1cf839b215705bc08890a9896e0eec25c88550a9205f43a787290f0a10fc37b88630c06429642f849b0be618f2850c01f001600240df80d501a6008c0108025209e07f483a909307460e6c0c78cf510a642840b7810902164294853c4b9059d429642482cd21470d2425b83bb10aa15240be874f0e521d8c12e86090dee218a850c021003e41d40c78023001600240df80d5004a07f4069904f212633d4423816f2142042c25c9084a143007c0109075031e002c00481bf01aa008c01281fd01a6413c8498cf502de042267ac16f20b21414284850b09fe043c4c489df13ba278c2a28717214226641a48cf4a1430e7c1cd909b83ae09b2849c18f212641a4423909b21334264424509d8e9e1ca43b18258a12f212484a824702220eec2f99096a1330d2442982590ec61ca43a7817d0a8a152484c8858a13741a4429816f212221341a2909b213a0d7c43187150a9605f43a8872b0f8a1bb4323864f0c9621644308501213f17d435f509da122426c426829f0772168c2d48c39186608ac08884b90dee311435f88630c96218284dc84d0e3a1c7c43188610222192c25c8c46a12705bc83c8847212621241a4885302de042c12c87630e521d3c0be854921330eec42a509790aa217c3038e26a12b170c0f250938212424614f835703ae30de61b8c33077141e60b7905920f21414284850b09fe26644ef89dd13c60d242a2871719eb05f42c5c74b0e461e6426241fd82de063c09b80250042008c06981bf019e0254004800b003e07f4044808b19ea0bdc1ce83a5076241cc848884706260c34426884f068a0aac836824910960db482a858b10c60b043238a56a1230bdc18a8319061e0c7483e8987132626144c18249068a26041b680f90b16263432682c099eb033c0b7808b011200140df809520ea33d41cf9069108e0994120824704f61724106908d86f20942834d059211a03dc2848345135933d60b7813704c2099c13290690482091c2e4908f10a617b467a85b70c8242141dd811099eb33d467b83b8a11f071482c85a70771423682c80f701f2142428589ad13ba278c18185450c9a421e0be82c10e9a1ecc3b441fd82de063c09b80250042008c06980cf012a002400f808b03fa0e7483990872101422e32185b6a10f05bc18a831913120eec08741fd82de033c044826504ce09840458137037e025483a908d06c60e8c843884710a6001c12082470bda17d40fd81fd10c2213c17f90552116218a843c16f011209941309059210e1414284810f131242140038241048e16e40fe85b6a11b05bc8348241048e172483c8853000e17b42fa81fb03ee2184427906105fe0db482a88630e3a422e2ac8a570dea422632085b6a0eb04dc04a81c1035a04dc838814120e9421e2d990590a0a14241e4508583ae420e1ab82cea103211c83fc313021141f618a8319061e260c1558984a0f717242db5079838a41642d385050a12043c4c4907786ae0a7c1dc5075874202540d783870b2a15dc2c09059113e027c4735073838206b2838c3a1012a06bc1be83870b2a160482c906f9192027c449506d930e0c64428506b8ea20e64395877694af156437b48819102416c52b5069a0ce06b41dc88470b4e4162833c1c1038a211a832c2c3044e078a831c10920ba043a830c9a520b6212a82fc5cf041941762829058a0b707142848134a0b3071409a5057803a001a827c021031e413a82ac34d20a5131626284bf0b21414e38a854b073205f43b890518f7e1d2a827c2db0235053e000814e83d70b6c0f5504d880a0f9a825c265011141262e085b6a08f111c0455045859a0792821c5cb0d35162e3b387690e461c9c3b8874d0732162c0be4ac58e421c7438d8adf15b2180c56250418b560edc1da808501d940fe00880c6a07b063c0a7503b88b610aa81cc4c9196140de2658c94a06b1c8438f85d90bb62cca80fc4c707ad01c638e871b00e21b6c36b8643203d40ce13281e4a03f407c818c31f056540be0d889c2a05b111c1e55021841e0782038c50d0e3a1c6c81085b50db20c7c03890198b6a16c438f871d094e129425d84a90cd20acc38f871b05a20b7434c8d549547192c15840718b620e8c18f85a10b3214bc28681e70e421c7c38e871b076a0ac480b9027205a2f6c5f086150c262b6c5d78249050602ec2168aa3105e2e4c038860718864064673502d8c9a1292813c64f0949408681086430daa409a815c28304a140a6390871f0e362ce45998613163d409e80f8251204b09bc0f950218e3a1c6c36c831f2041408e13a81f2a043079c38f871b07620e8c17586970566407e16e901d85b632c280dc2dd056540661da83a304ca02340f2824d01220a0c05980fb000d405e15f82b0a02b19ec5d8501399c2085469650118032001a807c011000d403626c8694a0170ed41d881f50485) (ReplayFast.packedGroup 6 0x25a44aa871305fe42040eb893f067a13161cc82590ee21efc3af4395873e0e540ba874b0e9e1c8c39487990ec642040eb87650a8a09645468a8f0e2e13123b2c25915150e561cd8395067e0d2459e8b3f16862a142a284cd03ae42d20fec5530aae217424f8858835b06fc06980230042063c0fe81ad012a04dc1ce90730eca211c0008313109a0c3442782ab029138a604a850101fa001c124884b013e215c24783dd219608c420d476585ee002c000831506320c3c18e8907130a260c4c98103131a193427790d305c31c5c16087670e461dc43d7839905c21aa20d6d0cf1c520e8c1cf839b031e008400f800b001206fc06a80d30046009409b81fd133206b441981c310a6211c083885921b6212486688550eca0d2c87088630aba062a3b2c7652149438606790cd003e002c0048021004a06fc06a80d3004604dc0c781fd133206b441988471c520e6c1cf90cf21b60232866c18f0042007c0058009037e03540698023004a04dc0fe8999035a20cc4238e29219e03ec4298095092a001c870885707ba432c0fd81f7219a0c7c1c6857f08f143861cf8853013e41841c481f710ca09142f990df8c26217a86ec49f10b9436e083818f10a604dc0eb82470bda0f2c86cc1c30ab6021c0c550cf803e002c00481bf01aa034c0118021004a04dc0c781fd133206b4426818f004206b400f800b001206fc06a80d30046009409b81fd133238a486890cd063e433c1c682d10235435e3cc90d58f7e1e22867c385219d1e7e395879f0b2143461bd90d110a1434e19d8148a1a30e04867c2ab109d43360008148a19313247c34e29831e008400f800b001206fc06a80d30046009409b81fd133206b44198e2910a6211c0838859218e21243b090c88ecb15043038764a1970f7400e50c9803e00840128023108e20cc1ac81c307720a64005800910a6041c863824c8ec31c7438f872110c6218442f8543069619242778605095e09743c587b30ec1431e14f909103ae021c12390bd8bda0f2a714c18f0042007c0058009037e03540698023004a04dc0fe8999035a21344298847106642f419c83a706ba0d840c2884910c61e1c42a83bb077a21640f2864f048e38a42fa8672a18b138c27d85070a02216c4308859060619342a184cc8f0f151c304876584ba10fc3b287a10f0d42f60df80d30042063c0fe801f0016002406a8023004a04dc4cc81ad109a42f441981c310a6211c06783b9053e0a9c14c884910be41841a18719013e215c86290bf031614e42ab855b0aba216442a88630c9e182412e86f10ec61eac3e150bf8386061c85f50c58afe185443250c38ede43063e587c8a17f123c42685af09c613ec283850110b6218442c83030c9a1334046853b10ba10b429750bd80160004388871b0e3a1c7c432886310c20d1c325830305821d9c391877107320dac0a450bb8e221c6c38e871f10ca218c4308375216f0d1c18190718c9633d20d6c01f001600240df80d501a6008c0108025026e063c0fe8999012a07040d681af06fa0e0c1c390710736164c2c08837031641f4155883f217242dc434809f10e942e644a809f119d42de083839f003e42a412385ed0796021c12550b18cf219f447b50ad8a323e4a854c1d704954286453809f11dd41f6448809f116d415e00389d913cb091400d841a93b308ac2029056907f223c04f88ac906f20dc04f883e933302540e2905909c616542ce85a70a0a142428584ff035e26244ef89dd13c6244438b8101135a19341818c35099a15042a189d913ca0d841dc818b06c6021c4cc834319eb0b041cc87670f7e1dc2266c717095e1e2439187990f5e164426686a8986b0a7c4cc834305821da4393876104b107f60c781370042008c04a81fd0d8230d41ce83a520e633d44238313061a213442782ab066e41b283ac249109133d61d2839d063241f419b898692ff09244bf4c3583fa063c01280210046034c06a81bf019e0024005801f20ea33d442390a11869426628386bc986b214c36080090016007c84c839b073e42b48588c35048e42a42e985f510b2218485c90b58c8e0b3a858d0ad07460e7c1cd86c102de075c42490b1216942be1bc837b20bf006c82f50998012002c8579091213142be0b78111095242ae28d84a4a143007c0109075031e00940058009019e06fc06a802303fa33d4429884721560e8c1cf839b02de428485782470ba617cc2fa885f10c21c6485b80ff10b242e40448647210942e62778545095e1e243c587230e4e1ebc3a686ad072a05f285bc6c102de42d608590a987460e7c1cd84b7097242a4379834d10c542ae00f802120ea00944298023108e05bc06790ab215e05bc85a8357011142d6360816f216a0a7c04450b5826e091c2f690b7205a0f2c2268337216942de0b79068a16b14d4428814110b942be0b7904aa157008401288532127033c83cc11120d30eec0454cf582de416483485050a1241e40878989073e33d44ca9081848e413e2dd83c8932b075c04441fda09e063c09b80250042008c06a81bf012a002400581fd21260e741d283ad076241cc4ca9081108e214c18990a1909a0d148555081800a0c5418c830f20fa261c4c290af03be3884850820a932b05bc84083b1074a05bc18a8319061e0c7483e8987132626144c1810f215e077c25b84b91c52192c37b8994a15f)) (q (ReplayFast.packedGroup 6 0x20de54682b511aa0e8c1d08183035a008406780090016042c2808837091e24e470882cd096e427c2d7857f0af22adc586c699214a387a55bc2d1055d24e6834810a906f060c0858a8d11aa0e7c08d81ad0042034c04a80090016007c55b8e1103ae0b3441b892b93b2001c0fb8244906f0e8c1cd81bf106e24e4851809b12552ade08580cf20d12a360c18108948b189430f4a29823222da41fc3a3073e0d8c0df8837107e0d140ba874b0e461dc41cc82f9060641f459e85f50d7a0ba412248d5830606b4012802101a606fc004800b11aa20f40848a25110e075c65c858a91ab060c08d81ad0042002400588d50211276e2478b0d0b5d2356067810b11aa30b46188e11134b0b241dc8299044a384c17582db11bb213c448c09b1121235646a88dd197123562c588d49257027444c48dd83ae23561dd80928b17075c65b90768307007c82c85050a12060c1cf904f0792170c1234183803e416428485050b4e16942ce81c5023606b401280cf0012002c0c180f3021e41dc044858b053213f40b383c5085a113a2c5d0590a0a03cc087858b211d060e82c85090a0a169c0e280cf0305076e079816482a326540a8418383b6060a2c5c34f02c913f627e809f013a269227ec9db01362ada0edd0590a12141407b8153053e42040ec83c88307043c83b808902a1055612082470b9208320a9c089212a38420a8ce1103b60f2208dc1ad0042008c06980d5037e025400481c10236055417b839d20e606d42af85770afa16042c1818302a6054427e888310f621e4437871306d61b242c58311061621fc43586770676231e38090c30731162e43c849f10ee21b4155810710d513f61d6839d012a0c4c1868a29000e0cf60fb8282830702540e0839d036a160c2be8577037e162c04a839d20e603cc83f4155823607040128021004602544958387162205544388869013e21d42c0848f035e05445464155962224ac1c5838707060df41d1836302360704012802101a606fc04a8a450b0206bc0a8815520de2374463889511660e5446a87130d9215940c1909d0b5e138c27e88d90cf20bfc38087c90e5e1dbc3d683990d520cf43239085110d13f628184fd11a2127c469509d8922185446b506f891e2a365768478948b2c44495838b070e0e0c1be83a3073e046c0d6802500420254005801f20fa42e4850906f055620fc54685950b2e15f40d48a4521621a6407d906ba0ae3cd2546c021023624ac1c3800b06fa41bc1c1907d07164284155883f004a42e400f839f16220e8c0e08095001206bc0a88a8d09f6141c858869902fe42a47154a8da14241f4835909d167a2d0c24a867915192d0e34c8b43000d2a36083817f151a38aa84ec1830b5d41ae2fa909f048a1af432c85cd041a1a7c5a1c3e109b12c46495838b07060df41b1811b035a008401180d3037e00245888835110621bc84e886c962324ac1c5838306fa0e8c1b1811b038206b4012802101a606fc04a8009003e2c448668b430b0241ac0d74b4387160e1c1c1837d07460e7c1b18b42a19b20f446e88c711664276389833f02ea1d2c391877105aa0e62835d06b01e64272852c4cb05be22ea84ec501021541ae24785af01e605ac2a6810a968706fc83e90b9214241bc41b8713067e05d43a587230ee20e6417f8b3d0bea091c28382cd213d2cf6475809f11452c46495838707060df408d8021012a28a42c081c115d206ba586c40308e52bb61ee800695d303cc0844a29a0fa41bc155883e9257046c0e080210046025483981b50b3215dc2be8581125605440a98a2915d221ec43c849f020e21da574c359077241dc547c29904951a6634c85b50d3928a6514886b10ea21bc003809f055621a443681ff05d528a65148299107e41bc155907d05d607ec0034a2983020ee2495c095038206d42c1857d0aee046c0d68021004603540df80091256162e41a888310f621e4389853f0b1605da495c00b0012034c01081ad023624ac514809520e607040da857715092a360ed83ca950b03cc0b54a458bea427c20d86bd0cb2290e2e5869e945302540e081b50b0216640df834f07720a7c14c8837127228961a4909d02e924ee32186949273221404f88889257025483980f31255240e3898717120524ce39687a29257046c084492983ea0baa1cac8b311560aac463411b838206340d680250046034c06a81bf012a0024005801f072a0bdc1ce83a507620c5418c830f063a41cc0da855f0b2615dc2be85810b0603cc08d815302061d9449282ab146e28d424f8a32924b2914523849f14851d965148a25093e289a08dc0230eca046c0b547658e261c5c53e411b835a008401180d301aa06fc004800b0eca249408d8175126624a4495893909d20b84325864712760cd4379411b8e961c8c3b8839905b2046a492ca8512520d0c124892495171c9c3d84a85868a28a45168a270a7e13a44b4c177129b16443a587bf0f311d960df8765129a0d140ba874b0e461dc41cc82d9147a0dd4509494d9262027c49347659422027c51143958382416427185950a0a142428584ff035e06d4079837d07060e2c1ca815502021d9449f894d093e2bac1558b0e929b2bb41558b10927f2ba41558b0c8ecb2cf459f849f16810e561b18395147e2954517892f067e1c5c17f8763a0d605d21cac10f073e0d8c1ca894d12d6) (q (ReplayFast.packedGroup 6 0x1d9435e8647113a19d42df8119161a237444f868b114e1c4c24f889b0cba157c45241fd803e002c00480d501a6008c0108025023605440a981ad012a21340fe826f053243443e4884f02a2046c01080010f7602ba3e4c29903ea0a0a3ddc1c3055621441a983b90e361c8486f88648c77070c38f85f5213e0ee412385c106ba07920fec1bf019e02542c581fd20c1157e1a3853d0d8613f638086ed0f921f2c3dd41fd909a42ec0e184fd10c20c0c0fe84e30b2a167427d8501218a216c086885910c603cc32683610316133485f85410a0b436442a41fd8386213485d84fd10c2123c3b2885b0a0a157c0fe85ae8abf0c0c38b855f0ae615fc42e88650cee0dd431d883510a221be19d86c9118d20d60e1835306f20ee23b2c48f038615e41ec85af0836155c2ad90bc8a0b21340e190bb09fa2184181848f10b613a428288590c9a133424f85391c3a2172282c861109e216c33d848f0386155c2d7857f10ca1a64282863b854e185442f450581fa41ac0bf90571c5513f624785070bea427c20d85bf09720f64586885905b3437442d4153837e416482d81010206138c2ca859d0b4a142c27f81530136066c16c82990eca18ec27e850505f20c0c58a463b870224a2282c4fd0a0a18ec38b8b6f02322c523b2c35306f6423a31dc2ab127e0cec58a864d19e914165828119167d13f6570811915d50b660df84fd15722aec5538ac10c9a0c0c266849f0a822af455a842d0a5e05fc2274153a0b213fc28581030202416c0b789df13ba26644d689e30c9a06041818717186a127c84789e106c6056c4e2833b19e9054608d81ad004a008401180d3037e00240a882f702a60b644388989125e0c5418e819b144224e452a42d985ee0c4c18c831b1156214c41e896911b1054e0a882f7023606b4010802301a606fc004800b003e14140a98847106a026c0cd809d10d221d416c8763067e0d24437824910cd0b6624783b1075a1c5c38c887f10fa17bc31d415387620ebc17b81bf019e02542848315061e0c7449382d903360274483848f02a603cc5768167083616ec586415382a6425c708415387620ebc0a98765011524962de81e28ecb123c1de83bb089a078c58685af0afe15e434c89250eca3cd415584cb1469054e1248152920f288c533893912610b664838983132626141a2871702ea1d2c391877105b20e62493c1bf134a026c0cd8a11124e24e450e49a5920e260c4c9898513020d1438b836d0ec525a60cd8939868a1c5c3b1484b813e0274425450582a20c641868313075a0e7408d81ad0042033c04a800900162ba40848111000a0eec0458e11134a089c1414151823606b40128021004603540df8009003e054449c8871131224bc82c819d09c614142858a4d14aa151438b89689273054408d81ad0042008c0df80cf012a0024005801f20b6211c04d819b033a0274434893910e928961bd83b89273416c41a884712722894079810b0a02211c0038aed02ce432c0ff857310da046426c8878944b30b46188e11185e170c0f181e1161a0b2414b887b077214fc1c4837b070205dc441886f10da1d2436482df0e5e1f243804939a0b624e424783a107460e04436811910f213ec2bc83d90b5e106c23985bb096e40b249cc48f20b641e4044808b052e0d5c2238b3d08ed060e124808882a3046c0d680250042034c0df80cf0012002c0c18151156e214c04d819b112a20f40798ae920d224e45129091110d41a6044824902c938762b985ae8b17162c44c4b0d891e15cc0f589db0b5e10b428083ca956f2adc0a88183023600940108095003e2c3400f80f3125518f6390849b0c7924ae14c892b000e07dc1204b0d81e6162c44c816501e6042c04a8b0c967b16642cd83b89623190c1774b0d891e140407981670a9a15cc58683b3076a16ba586c34f091e140425c9057059d2ade0a8818315d12a362b9848f132b10b423b48378e4218f22c5c09f013a41820f5c54d0a9e0f2a0a8c183023606b4012802101a606fc06780090016007c41b81eb10a6026c0cd88950532162c07f81512101162e0a9883f115620f42c58110907f0dec1c083948b170d140ba874b0e461dc449484b7097222cc17c90550732236c388835f0ded07ae41f82b50b160e7c41b80050306046c0d68021019e0254004801f03d6265455b89a507122a3413d8244951b17d420a8405161a15e426c49a5934a23724cac48f073e022404581d7048e1014223847483d720dc41f82b50b1600140c1811b035a008401180090016007c4ca8ab703d641f44d2c2db05be384c70f85cd041926561cf80cf0112022c0eb8241048e10142238f2b1e5a116c13d889990ae026c44c48d58ee20e6241fc58b07460e841b18183035a008406981bf0012044428088d5185e12dc25c8e1d213e20fc24785af0abe15cc2bf8579161a0de455b82b9057a0e643b787710e5e1c8c3e4874b02ea210442288431076132c3648700907f06b400488d50306044461785010b16008401180d3003e20fc0f5c26f03d609ec70948d58306424a2c5c183023606b401080cf0012002c46a89950b1602247088c2d1349265665c8995186123560058009035a033c0a9829f030604441dd808b185a30c47088263077120de0c1811b035a009401080d3037e002446a8363106e214c04d889512730e241bd83812199) (ReplayFast.packedGroup 6 0x2164277864d05c20d0c83a45058636218404a80fd0a0a13a4003885b03ef0f840fb45058aae0c6c430830d109e0c4c42683b1074a0bdc0df80cf067238a44248343066a0b84323864b0de6218a19cc557074a070c0c583bb05b3092404641fd861a07ec04a884b11ba22640fe809b023222543dd889c83fb07ec4258899061a237418d831307620e9417b81bf10a6213443082ab20da07f442c84ef0c9a0b841a1884905b213ec42d849f099a21742a0815b0a090b66247876505f20b620fec84b1132123c18688dd06360ec40e180950aae14042d787650afe216c43286990cfa03f40fe817f1c562bb44ec841a83fb0c4c79a83bf1c5207920fdc3b105ee06fc18a8319061e0c740fd81fd033a027419c8a21145e29541558a3f02062934277864d05c20d0c1248a0c86730c741878319062a0ec417b850902061d8424782f90f0e0ce45138a6f14d229b438b84ef0c9a14ec4504787823228dc50f8a33147614ec277864d09991d8617b8a67144628c453084ef0c9a0aac1708a410686092450741fd863a0c3c18c831505ee260c4c289930556040c836898d09de1934170834312fd07ee0fd8989013628520fdc1fb0a12040c0fe809b1426046419c8a1883fb123c17c898d13220ce424f898e83f707ec04d809d142d07ee4c0809f1315054e0a8811b035a0094010802301a603540df80950012002c00f815303f6211c438809b0336067404e886910ea07f43b087110e3a1c7c440887f020e221443b4761820e0d8427d8879023221b407d80070b1707fc86541fd90d607f4388871d0e3e220485b887e83fb21ac43881c303fa21dc1b084e30b2a167427d850710f221fc24f83030c9a21ec27ec4cd0a8220d4439436190ee123c17c833910f6127c43c41fd90e214040fe4339891e070c2bc83d90b5e106c2ad825d8b760f2a0fec86b10e2123c0e185570b5e15fc2bc888310f21c4c08c886d070207f41dc8297053a077c433887d06860ce443f83030cee13a412e4339867205fc25c86bf080a1324711433989721afc26484051e5507f6438833906ba0d8443388810f0e0eec43941fb837e025482c905b0202040c27185950b4a142c27f89891442293452a8a4f013a1934181849f149613345288541132a29220a9c1510386046c01280210046034c06a81bf012a0024005801f02a607ec429809b0336067404e8895119e0a640fe835909fa0ee41c088b30232234c07d80070abf0f940fbc1f7003913f6388871d0e3e236c46c8107110a23420fec299038622ac41f81fd07721c4438e871f11b642dc46c41fd86a60d7412741fb803e002c00480d501a6008c0108025023605440a981ad012a07f42af84fd09f61d8404d80950b16227408c88dd01f607ea27ec09d033a066c0df8095113613f4388871d0e3e041c3e4888f11d623b4471888589de229a3e4c2990f921c7c38d8699110a22ec47c90b1124d221638f871b0b56046446288c101f619dc483906a90df22e408c88f089fb0a641ac81c307720e241bd838109fa240c442888f11de232445b88eb0cf20bfc08388e309de225c47385530ae216bc24a849b11be23a42a085910f321e6c39187270f061ec4437843e910b0d640e1829907720e241bd838109fa221424782f9020e18ec45d88f711f2232c47888f309de42c444b463b823222e424f88bc89fb17d484f86610c761af4323865f111e19d447688ef1192238c38a84fc9137067404d81bf012a162c3dd889d020e226c272889f0e221c7438f88a51146229e32485431143164486b84ae913f123c17c849f113d157e04a87610abd225e389853b0d9219662c886590e0113f61a086c50a8613f23b0c0fb1255196686087968c770a642fa909f0cb21af412281f90d3d157e04a858b0abe165407d906e8abf123c3dd885b020e216424f885d05f20e8c3b090c7109107ee576800703f6007217cc1c3118507f600f800b0012035406980230042009408d815102a606b40df809503fa066c0ce809d0abe18ec27185a709f6141c2808897110a1f2414c81c3114222ec47b88f105f2193415582e111960ce451248a18232230445c83030c9a127c26688bd0a822a3445a488591ca1f24514463b8532228431d848f110a223c3e481c3114e22ec47b82ab11960d4c1bd83b90e361a6447c8679124d229e08c88c1114e231c38d88c50d3219dc493ccd5120f05fc62648c783860ee41c4837b118a22c433b8855117a230e2a98e1c914f0c0c38b833906c20e6446187710c961c8c449c767058118ee14c81c30f9222dc17c88a70c7623ac38b82ab11920d4c1dc871d112623b2453c37b05562322450c8ad111e225e457811911521f261c087c8911f15e41ec84d8910b123c14c871f0bea427c31d87650d7a106c31f83890702290a2afc09b038606fc04a858b111e157c27185950b3a169c27d85070a022274451889b0606193424f84cd113e150444b8835885a276a2afc48f013606740cd81bf012a157c451871706061eec44e811911ba221441a871d114a224e1a39070906b070c41a85ae910b154c2ab889f093e226a41ac4e906061c5c2b9857f113e229c33b8855112620d414f82a7110a22841a1825d87321dc43b987230e4e1d7c3d8825d10df1894355485586061c5c43747bb891e15e41ec84788abf026c0ce819b0386025438f85f5213e)))) (q (q (ReplayFast.packedGroup 6 0x2dc20d85d30f86212440c82950c661e943918783087e01bc4a9810709722b943258d4a90931c6c3908b3709c6007c2d583b7076a03bc05980b5155a185c59047c38b56138c00f85a7016e106c2e9871b0e422cdc3e48b1909061c7459d86030a8e1c7c59c87111092017c21f87830f0a1c8c39487a50f8618cc1cb86f10c962b9429cc0ff000d02de38d8721166e1c7459d87c91632180c5f284830a8e138c00f871f16721c441da83b1080a212c69d85d7147a091c12285cf041a212402f843f10ce1e0c39187990b2202dc132808c816f1c6c2d583b7076a03bc05d80b70a71212638d87c91632138c00f85ab076e0ed407888491031212e38d8721166e1c7459d87c91632180c271801f0b320edc1da83b107560e8c00c83e1036a423c6528b2d1386045446247c987761c6c3908b370f9228f4271801f0e3a2cec2d383b110d21814541863b103200ac42548698e3a1c6c59d871f16722c8c3248721166e1f2451e85d71a76352c2dc886e8f93138c00f871f0e3a0ed41d887c910d2352c43985d3048e0eec1de82cd0ce521ce3e488691a9634ec2f683bb10df1c6c38f871d0b4e1664334863f1a9e101469084d7098e2cb2434c71b0e3e2ce438e8b3b0c920eec59148678e361c7c59c84e909ee2cb446283e110ab03e4003483f8e3a1c6c59d834d0a961c8459b848b052a06fc38f8b390e220edc35687af0f621c8c393874b0e6a1e6c0bd80d90b2204dc0cb809501aa270a3e4c71b0e3a2cec42a871f16721c441dd8b230c9213bc2a187c90ba61ab43d787230f1212ba3e4c71d0e362cec1dd8b230e3e2ce432483bd0e422cdc271801f0c0a2a0c1da83b1048e075c33986251a7d138e38d871f16721c8459b871d16760ed41d887c90ba6175c51e84e3182a091c30286030b862a0c58c81d707762b94339864b1831138e38d8721166e1c7c59c87c90bae28f438e8b3b107e011c01f8045118a20640de848b09c62c642a386031092017c06e87330e461e0c21f48498e361c8459b871d1676180c621806f10dd138e38d8721166e1c7c59c87c90bae28f40228819008e231401f8849107e219c1dd83bd10d2138c541806d10df254c435c505000d138e38d8721166e1c7c59c85d7147a1c741da83ab04da138c0eb867290d31c7438d8b3b0e3e2ce459186490e422cdc1da83ab1886311c302867321362a0a433c71b0e422cdc245871f167213dc0de805f10c70374430c73510b31c9c3a0812c906b1c7438d8b3b0e2216641db83a30a960d342c8817b0732067c09b902e8f93215441a87c890ab1c6c38f8b390b4e0ec418488491097416446247c98e361c7c59c8b2309de1c7459d86490e422cdc3e48603163218145418711076a0eac35687b10e4e1cd44258c130c76306440c85b9052a19cc33487bb0b6a09b40eb85f890971c6c38f8b39164613bc38e8b3b0c921c4435687b50e521d643d887270e6a1c8459b87c90c062c643028a83076a0eac41f87bb04da0ef420c81c91a7e088c33981d714791eee02f8085103206fc3dd4849860e0c2451e8047118920fe1498295147a011440c48358e361c8459b871d16760eec58c86030f93305420c8d3a8f77122c06e4787802a001a3b2c3470de11d861a6854b0d5a1bc43a3c7af0de71efc3de463b8b560edc1da808501e1138e38e871b16761c7c59c8b230c921c8459b85d5162e175c51e803f09c5162e39687468abf021c282455d8d8e336229ccb210ada270a27ec54b02f9138e27e84e28a0b16841db83ab0a0913f638d85a1076e0eac00384fd12a61416079818a89fb1c6c2cc83b7074613f458580f319a204ec81744fd8e3616641db83a301e633442668cad036234344e185cf031e083413e8c7489c732b438d85a70b32349426c84c9165913361d583a300e20cda1cac05b084d0d8610a8a788687116469542f78e421c7c5c4860317a10b8634b8d4e85b3063c4e741fb85b607ca0fbc71b0afe16ba0d6c29f03ae09020a9c4e90e2e0bfc1b6867b07321aac0a8ca8b0ee5046e4a6817c81ab0e8c2cc81b281a70094010802301a603540df80950012002c00f81ad023605440e1815305ee0ec40fd81f7108e21c404d809d10d221d416c887706c2138c2ca859d09f6141c43c887f0232127c436887b061621ac32684fc85b3123c1d881c30aae14042d7857910f20464436858b03fb03f400341f783f60e9417b81bf019e0254189830d063607f4282819b033a02740fb88b3119e22ac46c811911a60e542af8339099a2344277864d05c20d0c1a3888711b643642ae82d8899b15e41d881c30aae13e416c848d0b5d0ce60ab800685b30e940e182d9031507de18d830d06260ec417b81f70672133429c886f117622bc47b84ef0c9a0b841a1888b06760924465453989f6223a266c31b061a0c4c17b88ad116e23ac47184ef0c9a0aac17088c9068609244444339838612ec08c886f116e22a446084ef0c9a133429c85410c7622d42b9883483ef0c6c18683130762070c2ab85010de607dc247888f0b5e22ec45788f70afe1a6447c82ab0cf20ce446541f791ca03f40fb80068de714042ab831b061a0c4c1d881c30976046445b88a91182123c17c85af117a15fc34c88c50cee2154458833981fa0ce40bf8e2b15da001c113801c8a0b0c6c186831305ee06fc429884d109e2184155906d0a0a) (ReplayFast.packedGroup 6 0x13f2434c1d9076a0ec412382431097004c3ae483f87560ed40ec826d0e36017c00f871f172a1c845c88045008e208447081bf052a122c06e84f70f4b0c24430472d83b21c6c38f8b950e3a2e5c3908b91076a0ec454986051a7617542eb8b6714be00fc12380451042024c4b7808d10d5076638d871f172a1c745cb872117221cb452f85d703b22a4c0f086050b7a34ea0ecc26503b11dc62da866a8e5b076438d871f172a1c745cb872d0c9619245788b8103ae041c048472d83b2017c0e4871f0e362e5438e8b970e5a20843b8896f0122152c1a681d715e20c0c0dd90868ee3076438d871d172e1c845c88081107d1cb638d871d172e1c845c8872d03ae2a4c30282cd1a951cb6390871b1722122c14a81bf03b2017c0e4871f172a1c745cb871115e20d1c181872d11c20b043b387690e461c9c39987710e9a03641cc87a509fa25ba3d2c0950e3e1c7438d83b702fe040c06a828913da0654668472d8e3e1c6c5ca84f706061c745cb83470e422e442458295037e076402f81c90e2216641db83a305821d9c39187330e7e1dc406c8129073202540cd81b513d9076638f871b172a1c845c887a50bae297c396884b03b21c6c3908b91079612e43128d4a807f16ac2d383b5076200fc4f2485980360912425c72d0e361c845c8871d172e20fe54986051a961eee2e090448e5b1c6c38f8b950e422e443d285d516ce175c52f87a910421c745cb864b0c922bc45c081d71526024c39647a98b560edc1da804501e11e9638f871b172a1c745cb872117221ea457888590f4a075c4258a9312de18146a581070c922e023d2c7a510921c6c3d485bd0e3e2e5438e8b970e4217e42da85c5107e0ec41d182ed016e1eec433cd0905ba353a3ddc6490dc6219c3dd8d1090cf1c7438d82dd1ab61b6419a8070907f1e9439085bd0e3e17e441f88598e361ea41668af090971c6c3d48af10f4a1c745cb8721172216ac1db83b503ae08f454980f101262082424c5bd0e421c7c2e4822b0bf11ea63d285bd0e3e1c6c5ca871d172e1c841d883a3056a192c3d48d4b0cd616d431f85f91a9e08ac41ac8351a111ea638f871b0e3a0ad43d285bd0e422e442d583b7076a0ec41d187a90cd616d431f85f90bee08f411580f105da208405b81bf052a1c7438f871b0e422e445cb860515260d1c5ca85a70b320aac5a38249158a054c5c2840509ad1ea63d2871f0e362e5438e8b970c961ea441fc3b1074617242e28d0d1aaa20d6176881985ba02da3d4c71f0e362e5438e8b970c962f9c1a387a50b7a1c845c885ab076e0ed42fc85f7041e08f411583f101e2343441081ef03e20a540a983d5080a34923d2c71b0e3a2e5c69d871f172a1e9469f864b0dc619246a387a90c86350c3ddc2af0cf6128a3d4c71d0e361b643d3c31f05611e9638e871f059a1d8625c82888ebb03cc003472d820e25ba339c71f0e362e5438e8b970c9619245788b81020e04144b788e10376152c1a6817d09ee0c24096866d8e961efc39f463b802e03ba300cb470d8e2e2a049c16f04a618140368093188517fe30085b10bfd18ce2e78d4f05c63422147c7ab0efd0a2633985b30cd907761da83b1201e091205bc7210e3e1c7438d871116762cdc59c80b7162e121c27985d50ec223140de830903ba2a0c14786050c661e9c3938741025a0a2402f871b0ec2231405b8b170b560edc1da801f005a03c440c42898e361c8459b80b7162e121c38f8b390baa1c7459d81dd15061814388828f0c661ea4394879d0eea1e9c39387410f4a1c8c3a5884b1a96192c5728761118a0c240de884909e6041c094883512a5077638d8761118a21243908b370e3e2ce405b8b170baa1c7459d85ab076e0ed41d883ab107e192c572863b1632180c69d81dd04da03fc0838289000e022c00f803101de28f400b81ac83bb1c8438f81dd03ae1802144c71b0e422cdc38e8b3b0c06305438f8b39016e2c5c2ea8d3b0ec2231418484f3090e1c441da83a30e5a18cc1448293052a2ab451e88190466037c141472d837a21643d3463b8e361c7c59c8761118a0c240de80b7162e13cc3908b37090e18ec396805f010e02144a98819052a1eec39987350e6e1c8c39387290e961d043ba879d106a04aa396c63b0e361c7c59c871d167620fc3258ae50ec223141848721166e02dc58b85d509e6121c1da83ab04da07240eb83ff147a1e0414982230e5a1d7241fc71b0e3e2ce43b088c50612212c3908b37016e2c5c2ea84f3090e1c7459d87111a961ab430187b516321ca43bf83ff0c771c6c3b088c5016e2c5c00f802d0c7620623b0c8490e361c8459b871f167202dc58b85d509e61c7459d8711076a0eac433883f020a040c5728953068e0c0c35687610f5e09b439181c9112520fe424871b0e3e2ce438e883f1675219e42588490e361c8459b871f16721c7459d8a830c0a352c41fc64b10cd1d8602f871b0e422cdc38f8b39016e2c5c2ea84f30e3a2cec3888761107e180c40c80851631219e0828ae4909712e4424c71b0e422cdc38f8b39016e2c5c2ea871d16762c8c32487c98792413c2df8d3e8f871c8438f871d0b7219a43c1c5b50bed02de38d871f16721c8459b871d16761f2458c8603016e2c8c3248d4b09c716fc1e540b78e361c8459b87c91632120c38e8b3b0c06151c271801f0e3e2ce438885ab0b4e)) (q (ReplayFast.packedGroup 6 0xec41d18019003606d41228241140e171c2de88e90bee2f245768115175a02746294589852200ac38d871f0e422f7418484f7037a1c442d585a70e821d5c3d8812b090a106c2e982210d56079c33a88ea890b0014390871b0b320edc1d18aed00322eb45fb81b5013a281a1cbc71b0e3e1c845ee88dd12020c2427b805f0e3a2f7c1d58589072e0d341a3834b12f22bfc550817f020e436404081d9105a1214431802d00562dd453c825d007d162638d871f0e422f7446e8901061213dc02f871d17be1c441db88e70b12152c2a1854712f22eec0ec817f020e021c0418aff154220b4325828d0ee2035450388f10d5a174c431802d00562dd401f8a7890c706f443148f38e821ecc39a48f1837a1ec43db87270e561cd43b9874501b20e640cd81288ee31c7438d872117be1c7c5ee810715fe192c48080190022005c1dd88ed16ea1dc40168c1891cf1c6c38f872117ba2374480830909ee1c4447380190022005c47685d311e21aac35686750c8e23ac47148f18e361c7c3908bdd11ba240418484f7037a017c38e8bdf0b320edc1d883a30f5e1edc391872b0e961d1445e812912f205fc437c1b1140e044c43748ef9776041c57f48ed8b56169c1da83b1048a106c43948eb8e421c6c2d3859907620e8c26f82f31792045c05b48e78e361c8446e89010b4e16641db83a3036a281c47388eb022a2f2447484d891d71c6c38f872117ba2374480830909ee06f402f871d17be1c442d08599193204a4471873f0c8e1c8c3a587bd117a1bb44bc86c102fe14cc640851d17a9239e22388e691d31c8438d85ab076e0ed41f2801507c22eb40778b75105a00b404e8bf691cf1c6c390859907460edc0da8a0711ba240427188e3022a2f2421883e51149238e38d871f0e422f7446e8901061213dc0de805f0e3a2f7c65681290c92192c39f8bbb15fe1c8c083874b117a25e2470c5bd0bed237e38e871b0e422f7c38f8bdd0c92192c5dd810515fd1dae3e5876a91bb0ed41d883ab0746423c02f87210e361c745ef871f17ba2374003803b007a22ac01b801114f217fc4438a07105a0c1c5f18c9d18da0a440cd818f20aa33240bf897891bb0edc38e871b0e422f7c38f8bdd0e2216842cc83a301e603e407b80f503622eec57f828912f2281c2a18649068e2f9c45e8cd10ea204f43958bd50f8a236629886c10dd923466928cad0e421c6c2d3859909b2233e2648bc891970c24354812d0f6e23263d087449107176444148c78a72078a461c017000d22f61a6817c8ecb192c3b247639a1a0ec41d187631959222e39581bd0e8a04b23b1c2eb0ec5221e390871b110e175444548878e421c6c4438b748ce7175c33948b9914e1e5a458c7410f661e6a456c7290e6d22ae2d38599076e0ec41d19059002206d2453c7cb0ea522962d3859909b1228e19482b2913f1c7c38d863f0d2a227625d84a291371b646a94899994a0ec41d182ef1a9e225e16f80b6912b11dc1f7487b8e3e1c7416685c10cd51826390871d0e36182443d8bde912719ac29c8668911f001c0798530906b353c1d883a31069222e2ed8a78911317040f148878bae2962442c71f0e3a040c0808288910700bc60948818cf62f2243fc71f0e3a1c6c5f0867b179d21ee3038aa490ef001416685c1021200ec0f146098e421c6c3044875876a0ec41d583a30026423a439c7210e3e17fc38d8bdd120229e45ba85db0062304a434d01d1a21182630186091541076627181d88f871c7c38e80fd01f60a223b8c5b90e421c7c38e87c30bee041c3b844e38972138a41fc3b107460bba27ec33704a1076638f871b172a1c745cb81d907620eac1678af10c9613f441f8b850b760f1c2028d25099232b241fc4fd0b4e16642dd83c7080a1362410c3b10756429a396c419078d024e0ec871b0e3a2e5c3908b91076a0eac1368a930c0a1cb4410809312de1414003883f03b21c8438d8b910e3a2e5c1d583b504da2a4c302872d1042024c4b78505000e310c67383b1182a03446388017048234241098a5e907f0ec41d180131a120bac652876385b602da396c1d90e421c6c5c8871d172e0eac1da826d1526181427e85ab0b320edc1d180f101da0044003850512de03cc66681b113da04ec5a384cd1a121724119863b84fa082227ec83f03b21cb438d83ab076a09b4003871f172a1c845c884fd14be175c5f18293060e017c38e8b970e2216ac1db8869026e05fc4b7808b069a1d8c43980130c7521ce1d883a31a0a0b5c437c2eb016d21a638f871b172a1c845c884fd14be175c66488691a0a01c42668d4706522d1a434c71f0e362e543908b9109fa297c2eb8cc90b320edc1d18017193a06c4636818f13d920fe38f871b172a1c845c884fd14be175c5f18293060e0eac1da81d90e5a09b402f871d172e16641db83a3000a03cc6648c9d036227b40c8905512de020407a882100922384339c02b182513f6434871f0e362e543908b910e5a07641da83b1048e090c009883f16ce17545f1848709e60eac136800700be1c745cb87110b320edc1d184fd01ee03fc07d804b170225bc64e81b101be15141a6811b13da067463644fd83b20eac1da872d04da017c1d88247003e19cc38f871b172a1c845c88243002620fc5b385d51a7e2f8c27980070e3a2e5c3888af105120d1c18186ad0f5e03f4391896f0e96) (q (ReplayFast.packedGroup 6 0x10638d872101ae1c745ef871f17ba0ed41d5804104da2a840ee825915fe192c6758257188d07761a6854b0e2216842cc864711b1010638e871b0e422f7c1a6854b0e3e2f7438883b107561d9437890b515fd00e602087230e961ec4652871b0e42035c1d583b5007209b45508257191100e60ee80410e461e2438e871b0e422f7c2a5871f17ba00e41dd8821177500e638d87210e3a2f7c38f8bdd0aba192c57f886f03ba010439188e303b21d2c2a581bb117a01bc07f882d0072001a2aec86f03ba010439188e3077e07643de874b0e3a1c6c3908bdf069a152c06b87110dda1574037882d0f5200e4463455d8d821c7438d872117be0d342a581bb07560e8c0bd81370ab9238e38e871b0e422f7c38f8bdd1776192427787890a9612ba0eec1dd11bb170c1e44767889e18240ec41dd90de072402087230ece1d2c38e871b0e422f7c1a6854b0376035c38f8bdd0b560edc1da88bd05822bfc46e882d01da00444718229047a03fc0ee48e3820a013a46ec7210e36033c03688dd15410b063258303058123760eb8881820a0142437c0410e461d2c38e871b0e422f7c2a581bb01ae1c7c5ee85ab076e0ed4078882d10de2eec440864b15fe22f40368aa103ae2374082887291bb035c38d87210b560ed41db80f1105a1c745ef854b03760104391874b117a01bc049886f07762eea440c7210e36010439187bd0e961c745ef834d0a961c4437686c10e361c8438e8bdf069a152c0dd85a10b3205e409b85310a362f52437c71b0e421e2438e8bdf0a961c7c5ee88218c9242ca3d8c71b0e421c745ef875f869a0e5e2a581bb02f9010638d872103761c7c5ee873f0082240427b83090251010638d8721072e2bfc3d7871f17ba0ed41d883ab0746423c07b88df020a32b45dd82cd09de01041838a790076001a020c3b111be035c61583b507460eac847871b0e3e1c845ee87110d5a0104416806d04da2a82020c0410086221a2a1cbc90cf602da1cbc71d0e361c845ef871f17ba192c15a87611959035e38e871b0e422f7c38f8bdd00be237448081bd09ee0c242a1875f0a861c7438d872117be1c7c5ee80d715fe192c1cb80070f8632b22a1c71d0e361c845ef871f17ba035c57f864b10de281c46e8901061213dc02f871107620e8c08980b705de19d435487af0e461d2c3d8897902fe150a3d8c1bd0a9622f22a1c71b0e3e1c845ee88dd12020c2427b87110e3a2f7c06b8aff0c9621bc5038113016e0ec41d182ef0cea1aa43d787230f7a0d1c1cb83ab000e1f0c07e8cd11776150c37686c10abb0ca4139425b827a157210fccc90d46335206bc0d70e421c7c1d883ab04b6087c42485c911ce0b3a10fc25b07620eac10f82cf0a8f170c394421f872e035c390871b04b616ac44085a7043e106c2e7820b10de281c38f8bdd11ba240418484f7037a1c745ef871107620e8c32385bf05de19d431f86950d5219a41ec87b107762eb439381d90ada11f43cd85468eb31eac3ac421f803e208410f472984ca078210fc71b0e42096c53c80d703ce1c7c5ee88dd12020c2427b81bd07620eac16781c9025a1d0c132872915421d64145821e91030e5c46e804f10e5131638e871b0e422f7c2a5854312f2041c5dd425b8e361c841d88821210a2a841d582cf039221bc50388dd12021c745ef88811776150c47184c504b522061cb853890430b3438d872110de281c46e89010e3e1c741d883a30b7e2084334863f05de02dc089871b0e3e1c845ee85a70b3232c426d8880898b1c7438d872117be0d2c4378a0701ae1c7c5ee88dd12020c240de805f0e2207d456c8373050a13123a0c7b30e81239e2dc85f890df0e5c00380f3050d1d7e4bc854b117a19b409443618ee60e62143c599076e0e8c0d84273866e2d8206bc3970e361c8446e890101ae001c390871b0b320edc1d883a301e621ba12dc113016d09661d883ab059d085e6868ceb0426306206bc3b50746096406b8282832f16ec2fb40d7872e065c38d871f0e422f7446e8901061213dc0de805f076a0ec404a8217003e037c095882d0092012c3a0840f0e4e090c39a826501ae0a345504217832e1c8438f88e7042e171c2de84050bed085e5fd8c910e421c6c1da83b1193a091410b425999221c6c38f872117ba23744808309037a017c38e8bdf0e222b6413a827304e2314c14388e703920994550834b0989085e10c8a78832f0e5c38d871f0e422f7446e8901061213dc0de871d17be1c44474801f0256001c3a2872b0f6e065c2e986ad0c92192c5dd80ff15fd065e38d871f0e422f7446e8901061213dc0de88e9003e04ac3a087270f361cfc391875f0e9616641d183b711e206d45038c53192a32441da83b1193a065c12183611911065e38d871f0e422f7446e890109ee06f402f871d17be1c440e4826515420d2c12c825b051a085c304882d14f20764022808316ea25e41f9854b02f6065c2c848e9874623c41da828311d123c664888dd11e209bc48188ed11ce16f413288f703c1240e1cb88dd01be012447bc20f03dd23c638d872115b20a1c474415182a20e62143c0950e361c7c3908bdd11ba240418484f7037a017c00f80df025620b43a082870e4e1cd406b48e991ce099412648e797f63244390871b076a0ec41208c89042629e22a3c5470b211dc600287210e361c7c2cc83b7076a) (ReplayFast.packedGroup 6 0x1c3e1808903620d2c5528943069a06ec2a5817d0ea21cac3e286ed0d820cdc298804086970e8c2cc83b70362035c02f80390e3a1c6c1a5860512fa282c393863f0d4d1c9e38e871b0e3e2f842d3859907620e8c26d82ef179e02dc33d811919611a9e38e871b074616641db81b100721814505871f17c2035c02f85cb0d2a12ec353472384fa0332353c675069206ec32387110e4e05d43a587230f5e09cc2e986a709de227a1a5c3a30b320edc0d8871f0e3a1c6c44c8ccd0c7e172c34a84bb069625f45058727827a129a1a5c34b0c8e1c7c38e871111322f9431f85cb10f61c9c3b085b90e5d1d8638f871b12f600e41da83b11a76175c2ea893d12d6011412347278a9622f439386f081af1d7406b4749880e0f1a242c71d0e3621fc2428bce8e5f227c25486688e4f1f14336c7a10ea1182631f85b68b131c8438f85c70bf1150e203804e898b21fc5e78905090b045c65840d787560e8c06b8337007201c432082870583173c2e38d050c4a3422143c5bf0b6d035e2d083ab076e062c38e871b02f2035c143803f19b20b044be89770d8e258a01fc03f12ee258c0a28922858305e406b84e304a2093c01c871b0b5616841db83b507560e8c227826d012603541418849007e09cc666403f807e275c09e8b5e84e71894664425b876a0eac2e0826c82f31c7438d86410db1035e2d085990a61024e235843480831c7438d8aa5133a2a7c12d8a88807f050409d8a028077341416e8d4280731c8438d80d7007225e4282803f0f0e035c38d8721007225e428280070e361c7c3908bdd007225e401d8041110a24040de803f003e1c4427b88cb0cea169c2cc83b10746004c17984df0a85010601f803b0082004c3b1404181ae1c6c390803910d625e201fc03b01ae010401f8c4680831c7438f87610e361c8401c897901ae22142828041000e1c6c39089010b560ed41db80d701e220b43b88a7910e600ac24240418e421c6c01c8979020e2eec262871f17ba2214480830909ee00ec38885ab0b4e16fc25783c90f12106c39185d30f5e1ab201fc71b0e4216ac1da83b701ae03c4416803b1832034463a871b0e42035c01d803912f2141400380170ec500ee38d8721007225e438e8bdf0e3e2f74324864b11dd00e606b871d0e361c845ef871f17ba16ac1db83b507620eac1d1803b01e2423c4168901007207640378bef005629e42718c470c962bfc01f8609188500fe1da83ab213500e62d580d700721684227403b8e3a1c6c3908bdf069a152c38f8bdd003e00fc5dd80410126240427b803a8127010401c871d0e361c845ef834d0a9606ec06b871f17ba1c442d585a1076a0eac46f810515fe05e43a687510e4e1cac3b487c505821bc40e4826d0ecd010601c87210e3616842cc83b70746010201fc0390e361c842d08599076e0e8c01f8041826e06c4503813d0a5e2f5201fc71b0e3e1c845ee84ef0b1100e602080f3007100ee0dd8309025a19b40bc40398e361c7c3908bdd00722eec277871d17be192401f8041026e0d342a581bb02de1c440bc800702161d2c01d803d0e4629e444387af060e1ab201cc03f008200e407987210e36169c2cc83b70746001c0088015036a13645038bc9022a240446f84b911a100fe02080f3007200fc3a48006807f1c8438d8041026e1e4c5dd80930e421c6c02081370f262eec397871f17ba0ed41d183ab0762423c480830909ee16ac1db80d701e220b41398bd50a561c745ef834d0a9606ec388802b02f229e43a587230f5e00fc2e986ad0d56191c33a8644807f00fc00347938e361c7c3908bdd076a0e8c1d583b1211e240427b85898e3a2f7c1a6854b037619240bc85890e991cbe38d8721076a0e8c1d583b10072423c48085ab076e035c078882d0b4e16640038749012600ac53c803f0ee217a426c872f1792045450340938e361c842d583b5076e035c078882d17de01bc1dd80928e931c6c39083b507460eac1d8908f120216ac1db80d701e220b42d3859916ea21cc016877109b2233c60542738a1a09ca397c59907460edc0da87210e3e1c6c2d388ab0032005c48084d90d2a23aa139c04102de16641db83a3086a03cc0b381b5017e001a0eec3b107460bac2e682ee80831074390871b00822f5438d8721074616641db81b1140e159c09e871d17be0d342a581bb075605e43a4872f0f26147c36086c704e5010638e871b0e422f7c1a6854b037601043d8890111be05e466887510e561f140ee47b180721c6c39083a30b320edc0d88a07022a1e2e28684a680831e2c02080068e8f0d342a586ed0e8e1aa23c5c71b0e420e8c2cc8039076e06c4503813b16c21c745ef834d0a961c7c5ee87110b4e0eac19b86c10f162eec07f80f915fe2404325830309ee04543768bc90f7a136c39186750f5e1aa23c5c71d0e361c845ef834d0a961c7c5ee87110c9213bc37687c10b131c9c3c584ae80831c6c39083a30b320edc0d88a07008200e42c487210e3600e409c85ab076a0edc06b80ed105a063c612876580d2000a2c4c7210e360ed41d883ab0746004400c8017211e24044768115022623ac2de8bc9016e171434785b680831c6c39083a30b3200e41db81b1140e04e40c780d70b560ed41d883ab00821f0439387650022005c078908f048220b44808a790b1221ca3b2c0d7184a31742aec00d0005))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7438d83b70b320e8c0218831036a3274505818f013a33245d980f315d90c0e19e801f06050cf612d871d0e361c7c5f08039076e16ac1da83b101de091c262430383fa101c609410183fa0f3438e871b0e3e2f8401c8b7b090e1754279850507fa1dfc3d587430ad62f8c0808905061204b2080c71b0e3a0c0c58180390e3e2f845bd85d50a0a15ac5f1848709e607f41e683fd0efa1ecc3cd8711076e16641d18105020206d464e8bbd12fa282c0ce85450b210c0e28280390e3a1c6c38f8be116f617542b58be3008234fc24384f303fa0f341fe877f0f561d0c19e83030c9a04b45de8855120915ae38f872103fa171c0cb45058e3a1c6c5bd83b70b56169c1da83b1003e03bc418802d069704d4482425b84b61c6c38e85ab076a0edc1a580ef106206fc0fe83cd0b4e16641d883a3026a06d44828a0b005a00ac5bd8a7f09a20f645d98739013a314c08989291675134638e871b0e3e2f8427b830900820ec41d18bcf022a15ac65681290e7a1f2c3c884d10cea1a8c43f8c9d16762124179425b80720d2c12d86251829096e1a581fd1826101412d434b8696101c0fe4485860e088a1a5c1fd067a1c7438d871f17c200e41da83a316f6175412d8c6d069601341148d0504ea17a21a5c33d076e16ac1da80ed0b8623741e380850a72079212dc7210e3e171c47041fd8e421c6c38e85ab076a0edc0fe80ef106214141a585bb0e3e12142e485f90b4e16641d884790e7207d445281350d32096c48245058e361c742d583b703fa0cf42d385990746141420d88490eba06cc3b045058a0a1c6c38e85ab076a0edc0fe80ef10621c7c5f0803916f6175439b8c6d1826034461f473790921212282c33d0e3a1c6c1db85990746141439b8a0a8a0b14142d583b5076e07f407790470e3a1c6c2d583b5076e07f407788310b3211cc5d9809d18d21164632473b89ee122c14a81bf0baa00b406e83ff0e761dec3c04505867a141400347378eba06ca282c71d0e3614141db8599074605fc39b81b314151cde01c871d0e361c7c5f08b7b0baa1c8407a88a5120a1d2c393856d0e6e16cc2fb4505867a1c7438d800701ea241438d871d0b560ed41db81fd01de20c402f8039052a122c38f8be109ee169c1848863005629fc1d1859902fe06cc505841b0b7603f44528751205a1c9c34c81f508e61ce20fec71d0e361c7c5f08039003e1d4c2ea85d716f629fc1498047008a2414418830909ee122c431871b0e3a00e438f8be10ea6175c53f81fd045212120fec05f00721c6c38e871f17c21d4c2ea8b7b0bae29fc0228831008e0cf402081fd04b20434282811083fb1c7438d83bb172e01bc0fe897c8ea71d4c20c874a852700e438e871b05260a5453f8045106112162d58599076a0e8c24247618ea2282a3a9c71d0e3616641d183b7036a282c390871f0e9617fc11987518e3e1c6c1d883a3114a0bac34c87268e971c7438d859907460edc0da8a0b067a31b464e818f0eba332219ec59907460cf400980150b560ed4242c47905061ce219ec71d0e3612145bd83b70b56169c2cc83b507620e8c0778831067a006c09a81b5120a282c0168bf7013617a61418ade867b00e438e871b0e3e2f842428b7b0baa16ac2cc833d18da34742f48d2d08e6116c5d9433d8b560ed424287210e3e16641d185ff08f20cf439cc71d0e362ecc01c861715bd17a638d871d0b560ed41db80ef106200e438f8be1090a2dec2ea8c6d18260d2c06885c3078e111c61f44858bd21c7438d848517651cc63d08738890b001438e871b00721c7c2d38599076a0e8c30b8adf050621d40ff801b120a2cec5a184848bd316ac2cc83dd08f1162614a848b01b115b638f871b0b8a1a5212dc71d0e360ec41d1825a890b137c24244c5906219cc53f425b85de1cc2020c5bf008105d664e84c9179d035e25c83c8808305d406b80410e361c7438f85a70b42166425c8bbd0cd2190431f84d7179e223c24f8bd881af05d438e871b076e16ac1da83b10f76096c00d8019002a0904077883101ae16e42c4425b8e36131438f85a70b32096c26c869903ba1a52262c63f04b716642d3825b09ae1c7438d83b10746131212dc71d0e360edc2cc83a30ad905d638f871d0e360edc2cc83a302ea096c2f484b90cd218fc2b6871d0e36169c2cc83b10746135c262c72705de282c59d88ab09891cde38f871d0e36169c2cc84d903ba1cce59d869909091cc62428b3a8adb0064393856c8bd305d412d871d0e361c7c1db85990746224c31f85e88e5f001c395c0f3066d1a9e07b80068bd31c9c505800701e606c20bac4e3088e05d20d0c63f0b7217142db41778bd216da0bac0390e361c7427180851062122c14a808712fa017c1db8599074605dc09b875d01e606841c78bb302ea15b60da8a0a871f16ac2cc847683430edc2d383b1002204d425c810a82eb06fc04e856d01b21cc439b87cb0f561d4c3a781a1071e05d20bbc71d0e361a9c5ec83b70b320e8c0bb81b114151a9e2d085990a5d05de01c848b052a06fc38e871b0b56166429f813d02ee33143a587bf0e66036422f809508ee2eca1a5c0390e3a1c6c2d585a7076a0ec4123841b14fe220c5bd40d78e3a1c6c38f8be100720edc2d383b50762006c00a8243026a29fc33989048083191c06b875d00be1c7438d87110b4216641db83ab0746) (ReplayFast.packedGroup 6 0x131c67e486b8bae34ea434c45f08c23462410c9e31582026c40f463380ba10aa160c6330e3616d438e88210582173463c85cf18ca1b5c286876290430b042e683b107460bbc160827d002e08142e7871b0b6a1c7431986d9066a1b5c12685990b4214bc2d385c90b620edc2d583b5104208a4132841b01e2032421683c690430b0438d85b50e3a18cc36c83350b3217241db83b507620e8c12381b1058209f41268017076a0eac06280df04d918ce16086331042230a319c2c10b9a1724319482185820eac1d1827d0e560942319cc7d18da31e437d863300710b062da871d0e3607742e582c10db21da618f882085831da40ee8869058221aa434c1dd0ed2172c43442c183ba1bec160486f98da18ce3128c708583172c1d883a305e600e42e380b705820b8c3198625193921ae8088c7c90d3404463c477f8a36145c662476983ba172c3bf8769000a16842cc888e8f5f16842cc852c8ed3024c3d746738ce6198c3b447af8b960e8c1d882ed0b8e1d4c05b87af1a2a1bec68847af87460ec41768753016e16642d384db0e3e21a46a38d5b196a132c3c88b290c2a175c3d78a3490d302dc39086fb1a6e145c3e08b2e905b146c5af47698e3a02dc33986c5166118ce2e58633194907763b481dd1059218625d84a690630c7c3b3482d8e3616d438e86d9066a01c467e86d70a1a1d8c68848218ea60aca40cc64914d5203e37186cc8f97189469047c18c2a07ca3dfc71d0e362e7c5d086c317311bbe38e871b0dde198c5ab86c316a90d0e3df83431a711efe80f8d5a8f7b180c0ec46ef8e3a1c6c3778b528ed307743b447af91ee34520eec71f0e36169c2cc81dc8f031c8438f87808efb0b6c65a47698e42169c2cc83b107460bb43be84d70ea61ebc05b8b270ed21bec30a81f31a291da61d183b105da356c68881f3016e1c8438f871d04de18541288b3516660c7c36187688efb0e8c1d882ed1a5634a43be8cfc8f631ebc81b8d288f5f131c81c47a58ece1a623cdcbb1159618545d447238e421c6c3918ac68eff1dfc63e41dd83ba136434c4793963619e45ce47918e421c7c5e28679164d1d4e3a98c9105be21a2353c7210e3e1c7435347398e3e1c6c01c88870e7217645bc47898bae1764560478195aa286c2ed8abe8eff0e8c1d882ed18c231e43bec6fb10311cb63968d428ee31c7c38d8039179a175c5384769954640623b3c2d105651d8e26384a68ea31c8438f8751206a2c4c2eb8b148ec30b740f9475385ba21a23a8c7210e3e28e451d85d5145d1d2e5938a350bae2ca23a2cd371a321c6c2d385991932137c2678ad08e7b299453385d514951ce638f871b110e29f239bc6fb0c411cce69585a70b32137c65a84cf05be2c6a396cc9d0e4f1bec44b4723974218545cd403b87620e8c176803b016d1bbe5e086c517851a9e5ed8a770bb62dca339c71d016e2c1c3618b088cc71b2436380408cb715ac5d386c5174917a617b8bd68adb16c41e3456b8e3a1c6c5a58b4f0d862d322a4c6190c2e00e2282c5050ffa029c4074505813a027c4d344ef831e02ba268c1bb060a04b2266c65b0cc616da262c2a101d9121e24a854f0b5d120e24e80ec87fb1c7418b865f0d750d2e1a686ee867b16ec39642938b26165c22741fd89f615e424785ae82fb164445c81a282eb06fc037854902f904d618484f70b2222c409440438c861b62020c175000e1c6c38e83b70762010c2d38011026a241400b8041032e174c38f8be10b320e8c1758b3b03fa045c26c8bce83fb13dc18481bd0e2204a4648874505ba1e843db86aa82eb01040cb85bb0e3a1c6c390871f076e16641d883ab074603cc45281b114161c9c2e2856d0d3217e4321892909f9010602180950e3a1c6c38f8be1007216ac2d3804103fa2ef427781750baa175c5bd8a7f08360114023801f052620c448281bf09161e9406d4175808205d20fec04103fa05d668e871d0e3622940ba41fd8082010c04a871d0e361c7c5f080390b56169c2ea85d716f629fc20d83bb008a007c1498047172e20c44828483037e0c2427b886101b5010601c871d0e361c7c5f081fd16f6175402180190082170c3ae80390e3a1c6c38f8be116f61754021801907620eac1d1833d099a0cdc68285cf04fa16dc588820c867b3324021871d0e362d8c1948d4700e2341412dc27d04a107f638e871b0e3e2f8401c840703fa096c2eb8a7f008600643ae83b1076a09140218019079a1c7438d83b70b4e16641d181b1026a282c48281b909a20f64391425b8086006420381fd0e3a1c6c12d8a7f008600641d88be30e3a1c6c1db85a70b320e8c3ae81b1193a0d2c38e871b1416010c00c83cd07620e8c08984d116760f6449480cc84b707f42e1871d0e361c7c5f08039076e16ac1da820f03c6078435389050ce620c40788085000e03fc1e541fd8e3a1c6c38f8be100720ed41d8824714fe175c02040438e3a1c6c38f8be100720ed41d881fd04b6010c0cb8c6d0baa175c5bd8a7f0607101c12341978e421c7c2e38101880a065a021c1fd02021014080825b03fa1c7438d871f17c200e41db8599076a0ec41d180430bae29fc1238045008e20c448281b51416026c04e8adf1766402c1ec87328087040438e871b076e169c1d88303120a010c09a4041808234fc672871d0e360ec41d582cf057e2c0a021c10103fa)) (q (ReplayFast.packedGroup 6 0x1c742d5859907620eac3938d2b076e1a744248cdf0e6611e40d08d25059e348415f86e300822bf43098af48e671d1434ec69d076f1c9c695871b076e16ac2d38599074634a426b86fb008200e43e0873311a211e463284311a4218143d881b5153a2e844fd9041013a209a399c7271a5634a437d85a70b32135c38d85a11a3214b428b87b117851c9e2d585990e4e1ccc3a2847910d610c4101884901aa1c8438f871b0b4e16641da83b107560e8c26c86950d3216cc2fc8929088e09b4126486b8b321c9c399874504060354390871f0e36169c26c86950b6617dc1f888cf07a51d1610188490b5616641da83ab074609f400b825b049a0cdc3a2847104da111c003816308651d1600b888f0f7d1cce34e87278b5616641d883a310fe11e43e0874505de1c9c6ad8c7d08c21cca393c5990b5611e42d384d707620e8c17787b111c221bc2308c790e4e314a3a2c5990b5611e42d384d707620e8c467874510d6356a3a2c5a10b3214b42d384d70e8921fe46887c18b4e166426b872107620e8c17688eb1a2a356c43f82dd016e1f0459348eb87460ec417685a70b32135c38e87530f6202dc59586c3094d21a618f856b84a6093a101c0d50e3e1c6c2d3859904061c8c101856b11d631942cc85ab08f2169c69484d70f4a1f2e21a850d0f62129a3d2c71d0e363464434805b0f120b44159831f0db6143421542038ad623ac63285990b5611e41018cfd0e3e1c6c2d08d2b0f9623b421a850d0a62129c25d86990f4a0c7c12881ff0eb923b668c88690a2e239a3e5c56b0f9523ae101856b19fa21ce06a88e88f7f09f400b80cc8ad71efc06a871f0e36169c2cc856b0e47190c806456b8b4e166426c87bf10e623ac391856a914b132446c47238f7e1c7c38d80d50d2a16642d5847908621a6416885b3076a0eac159831f04a2093c0fa82af056a111c0f1826c8ad71c6c38f86990b3216ac23c85a10a5a233c3b3831f0ad632d426488a50e451e9638f871b0f4923ae06a887311d309f4465883104a1198e06a871f0e361a5c1688662911f057400348738d3a1efe3df888f086a143443988df91be11843b18c7891bf1ec41eb487391a21efc44784350a1a080c43984a6911f16642d5847908a22344101888e90d70bbc3c447bf84061efc3c985ab0b3211c438e871b0b4e135c46888cf11be21ac19a86db0a1a20fc3c48d3718f2239e02d842a90d7080c3c988d1119e21ac69b8c7919aa016c43dc519085521ae3df85ab0b3211c4101879311a2233c46f871b0e3a168429786db0b4e135c3c484c70e421c7c5ce8723173607d41248a6310f621aa471c5990b4214bc2d384d707620e8c17787b10f122e6469b851919a9237e2d3859909ae1c8438f8d5b1a8e21fc3c48b9d0e462e6c2eb81f514c522960fa88a48f2716ac2cc84710b4e0ec41d18d111a02116417684d70f131e2438f871b0f25233e434845918d121be38e871b173e2d243628ba08f7f1ec446787bf0b4e166426b85ab11c2094413e847911be1c6c01c8ba108c221ba470c5990b560c7c4688479086a143436788df8df631e446cc46107ad234606a83b107460bbc46548cf8406344437d803a8f7f169c2cc84d70d82080c2d585a108e214b446787458f6216ac2cc84710f7e21a42a4845918d234dc13e86fb0e89233e2d085990d8214b42d384d710e6340422c87be919709f400b820c918f208c03848b9866a09421a1c0710685198e1598663094d22c6141824c91571bec367420383ce1a74101465b80e2010e19a871d0e36010a2b5c56b0cc6196a41ac6e31a7d196e38e871b0cb500ee01c803b0c4a20d23e5cd291a3a34ac3e586fb0071080e0f383a307620bb42d3859909ae1c843a987b1040602dc30a8b26913f1c7438d852b0c861b5a34ec0d50e3e1c6c2d3859907620e8c175869c912f0cd436d488f99fa21cc1eb48878c9e2f2a411c71d0e360cd40ee86da903f0afc0e7469d89b21a723bec77d1a29205e4dd809d10291e2638f871b0f12405405b47898cee19f458f47718026001a3b4c9c1013a205a39ec6a30cfd1bbe4f1809d103d0b06390873d0582176c2eb8b6885831c8438f8ba90bb22daa101c75303e50356160809501aa173c1d183b5050609442e5876883f30edc2cc83a303690776295807081ab169c2cc81dd0b9a135c16080950b6a1c7438d83b70b42080c36c86d7066a14bc06a87b10b3216ac160809508f210c42e685c90dde08040fc8249113e1e243b884610c261e44694478988c23472377c2c1012a09343c49041110e27bc04d8822840707742e687b103ba225c12882030402169c2cc85cd09ae168444786ee914b1c8438f871d0e362d245cd8ba1173a2e7c53185d70d8a351a377c5990b560b0404a84790e3e1c6c21a86ef10d2356c3c9c7931741225e0ee85cd0f620eac1d183370b4e16640ee85cd09ae16ac160809508f2225c10082030492227c434843502c6001a44fc71f0e362e845ce8b1b10f619e46a7489787560e8c19b85a70b3207742e684d70b560b0404a8479049a1c8c4348431086a41040b08789110f027c05387fa8f031c7c3c0473d8e421c7c39e474b8e421c7c3a548858a561b5a43fcd2b098e356a439c8731a2121ee390871d17362e7c3028a9490eb1b0c6ab47898e421c6c5638acf0c262b423c0c7810f1228742ea8a1490e7) (q (ReplayFast.packedGroup 6 0x1c7c2d085990a5a2f4258aca6119492c4658883f10baa077406a85ab0b321e6c23b801916270fb4584c4bb15951e6e06a8b090f352ae606a845116122ae2588c6251a5d2bee15f8afa961708540f74b0995c20faa582c22903c12c0e15f81d4808716842cc852d008614ba57fcae1000d2bd638f871d17ae1b145ad4af188a22bae1f784bb15cb1e2c21a4ae1876a0e8c00c801b05052b7e13a81ee95bb01640014ad9802a0fb256bc0f3201d2b56128871d0e3616842cc83ab07460cdc29786d695a31bcc3bb4acf886e12a4437479b95721c8438f871b0f352b2e28b84a6958f184c56b468f8d1e20fa562c42d0a592b0665682db1a1922fe45f8115137d2afe16d82b28f53035423580c90f520faa03dc05300f5225606284db11292af66a386fb1a852a8e3628aa2957708a455b488b91160e6255cc5490e421c7c38d8ad50c262b7255bc01304111e063c0854905812ad655a8c13042a301a55ac213043a34120bccd3f02f2351a556c18b06b20432553c29d0c712a9600d820c9543100c1e44a9f8c4a183a54ac6f90c352a4e35185de951b0fc42fd4a89819a031c541c29b01e129fe26584a694fb11642134a79993a326c1dc4a718dda1bcc46a4a6f8996128a536c2d1041528962de823d081e28940f083eb05462792534c2dd03e11e5617181f08edb1e543b64a6784a64082530c2df0565297e0d880cc94b30d5c14b83b894271b7c36c85511425295e16e81ec94ab0b741574a51854618e2526c2dd149707c41078a499406078a51dc5c91475290e374853d0e65266626589989483131c1ea4a3f8aaa113a51ec49107d528ee115820894730c4c12242c584760b144444a37895228ce28684a4945312642624a2781e63d02512c5bd047a103c2fd4a21886e0f2a50ec01b00323a2a50dc6a10cd128662d883ea82ab05541024a178832413a50ac6df0dae0d5437b4a1386b61bda435c3110d750bd622d886a85e30bd41ce82f090d721ac1e94a11828a02ba507c21903e128362dd8405078d282e18d86ba940f08546b340e181c20222501c2b5055d27b624b863893cb124431c49e38f161b6a4eec6250bc1276e35d85fe93b319042dc85b693af0b7c45e49ad895212924d2c01b12f526661718120932b101c1e4499388020faa4c6c5c7080a0faa478c21311e125ee2e3897a931711641eb49818016000a4bfc2e303e51d563aa839892fb0fc4254904e8f9b2a2c3e6497b880a0fb24bcc43712df12a41e5496b801a38ba4b4c3f112c712a41e44953842607ba4a6c6f90db124fe33f85db03e124f61fb83d48cab1a8c32a4939878e0fc41ea4933861a0bba498c2c5044e2222495c49901dd24a616481e4924f11341e549078952241615a866e9207131c2658ee292030874478c00b03a123be10781ce91db12ec22883ee91d714641f588e388a210aa470c35f0ded237e1f8845107d5234621b88cf89520f1203dc0d1001201ea45ec2bf055d223e107826f041121fe00681d0850f1904143487382fe0242437c5c3079521ae213884987e2208e21b83c68f971904824472381e61c8a3e0c4070f67005402547b18a32129a3d5c45b07ad1e9634084a70df2143436f411b8376046a3a3c7150e8d04d60de81348f4706ec82947a183764152268c4f109a10d2e38a834a8f3b06ec45e4799862641da3cbc71f213d1ab638b86ac8d571c5c355417b837605ea380c7130e011aa638b86a88dd71c5437540dd837e037206cc1bf01b104b60de812c825306f4094412b837a04aa376c7150dd91bc638a86f08f2b1e843ca47558f421d523c2c7ab0f09003e3d9800e8b231e8c2c847938f3a16423bbc7990b211dd63cb859087331ddc1cc47258eea0e62007c725001d036e0df80da834706e40d147918e3e4262262c1c70989120e0e384828b1306fc2c441ad862606b23bdc71d14ad1de6189908481e3071c07840eb838e03aa077c1c701dd03b60e380ec8317070c0c541b5838206d20d8c1c1036118e639086388c6f1c8431b46358e4218d237bc71d0ded1afe38f86be8e1f1c6c38746bd8e3e1af235dc71f0d7506be0e081ae836707040d9470d8e361c32385c71b0e151c2638d87088deb1c7437a477386ba43623b7c22107321dcc3abc7b30ead1d1637086dc8e670e642c889330ef11c8e0bf816a8d3b1dbc1cc44ef87321dec3bc447b81e605b223ac47b0b2e11d21dbc05909dd0d0e02d903a840709bc12841dd81aa1c7c38d85a70b320edc39185ab0b32080c0ee84790f95077643981dc84070edc0ee82031a52169c2cc84d70b5611c446887a518c9080e2d585990686080c23c84350a1a237a101c343076e080c0ee80d504fa096c126869d0daa1c9e2dd85b68d3b21241da83ab0866111c13643438406077442485a70b32135c1db80d50e421c7c38e871b0b56168423888d1119e0d0c29783350db205e4128824f0b66094c2fc820f03ea1e246aa881f19e50d0e0ee83b711a2233c2d5859908e21c7438d86db066a238a0eec5a70b32135c1db85ab07620e8c17681dd1a5233f416e8071016e208c23887892052184c33b879083bb0d0c1db83a307620bb42d3859909ae1c843d88753016e2c9c34e81dd1a22184c80f469d8e3a1c6c81886da86870edc360820301aa1c8438f871d0e361e4c1a183350db216cc2fc820f0ea607c21dbc2030e42) (ReplayFast.packedGroup 6 0x13cc35587b5051e0bdc5c785bf043d0bde24083fa85db16ac17085990e3a1c840218217175611dc0ee85c30b7e1c743908a770e3e2f6c02085bb05da0efc20383d917722f1c57e867719e6087460e42ed8b76006402085b30e3a1c6c3538abd000e2cfc36b421f8e421c741de83c10b761a9c57e8bb88087077441185c305c21c8438f85bb0b7e0bdc0218ce11a5a34d43718d39043e34dc3518a7520262c641768d00843f1c6c38e85b30dae143406a8b3680870bdc01c85bf042e010c10f8d570e361c742d986d70a1a1b64215833500ba334210fc5b301aa1c7c38d86fb0d86226c6aa40438b86208c0ee82170b7616fc17b854905c21c842d585990dc6010c67b8a45043e005400d8019156a11dc532421f84de0354390871f0412345410a8a750c92192c53585391455010e2df85bb0e361c742d986d70a1a1b6417083b107560cd402182cf0c661c8438f821f15f632e22a4c2e10b660354390871d0e360ec41d58ce51a7e1b8c6a386d9066a0b3c03882bf1a0a2bcc00d8b3a85ef16fc2dd821710460b842d9871d0e3618943018d2d1a7e1b8c6a386d70a1a109210bc1dd104603542288b1508be16ec56382170c4a1ef463683bd1545085e56385bf162a152422881dd1046170c06a881900320fac1de83bf080e296c57f85b30e421c7438d86d70cc6107c17b8ad304fa085c3248bb48cc700e4390866310ea2e1a52dc72114b6107c5398aff967e001a40ccac70b7e16ec58a845f08a207742e187210e3e31746368c750f020efc203881917ed2b1e58a854908a2077406a87210e3a0104563861315c20fac1de8b8f083e2f4c57f8b3f85c216cc38e871b0b4216643d7852f02c61b6257ec71d0e3e1c845ed8d3f0c9a096457e4b158a9211440ee85c305c20354390871d19c22c540208ac70c262b8453b83eb16330b842dd84071a5a08746074b1585c2170c670845103ba208c390871f0b7616fc6968d350c4a1e041df8407181e206610e881914e91e0606a83eb15c21e023dec6130f79208e58c8d4f10462c546a94b3b96460822411c82316330b8469785b301aa1c7c38d869509762c645658d52963316cc38e871b16312c562d9871d0e361b6418f8b14913f006c10540f581ea022a442c71b0e3a16cc36b850d0f17184c21246638e421c7c5c6864916fd0b863c58253110a0b843318625113e182c59cc437049e10cc18f850d0d99227e44282e10cc6189401c86fb0dc6227c2df8d54959b1144522489f8c4a00e4361889e8cc716ec3314ac780821c8438e8ac715992c86137824c8cc71e2c44282e11642010437d8d430b66035438d871f0d2a12ec3314b218b66035438f871b0c0a00e437d86c31136350a3c5c88505c21e2c5904b3382fe03cc087478b96661e2c44282e1113e1b0c3084b378e3e226a3c5c5b301aa1c6c38f8b330d2a12ec21b878b08652cce44282e116662cd437d85bf1aaa1b8c2dd8d430c4a183259ac0390c060102599c8990df62c862dd85bf106b00e402086251069226654f8d430c2216e43718d54910b170c442871b0e3a16cc36b8cf7110a10cc21b871b0e3a16cc36b82e11132095c2238c4e91332a7c2dd8d46910b226428682e10b661c7438d85a10b32221429886d9063e2c842dd82b305621c8438f871d094e12945998625007219f46aa90270c9a2f6a599cd3f1a86409c33e804096431c7c38e8ab985620ad44d68288910b226428688851ab6129c2658cb4913f16cc06a871f0e36226e430869491331c7c06a871b0b661a5425d878a85c3329444f82e0910b16cc38e871b11090b866a785b30e3a1c6c1708899063e1bec44d489f964233342d98ab9113e198c6a94b218b662ae438e871b1622354c58cc78b0dad2c4628d84a685c316cc17082b29573035438f871b0976132c34a8d4e85c3035438f871b05a20b7c1704a57832e351a411cd4f0df622623cdc05920791df60bf81668cff111c21841e983d20772335c6251719176e00d83ec83d3208c0f485db07e2035433582d10efa006c5528b2307d519ae1578cb5056a1c7c38e867f1aae0a2433584a90c7e128c2658d5a8cff0ad46a982bf19ee078c10786250bbd0bb606a85ab0b32006c1f683eb097611dc39e82d1119507a60f482ed0bb60fc42d5859915721e6c23b80190e421c7c31280d50b42166452285df04de083c45c820900e214bc65e851917a107a617685db07e203542d585990c4a2ae43cd847700320fb425d85b70c8634dc52285df0cfe09bc10781e904123402418c0d50b6d0b062e9885905810bb61f880d505da006c41883ea90cf0b7c33f483181aa16ac2cc8b2308ee096c418820c85db0ec41d18d0900e2196c45c8d4f10ce0bb4137903514ad176e5908b110a1a175401c8b1910462c842ed8d150efa07c2598c4370e912c6606a871d0e3616dc36d8643063e0cd458c80711a212cbe32184da96430fc40ee801b01aa0fac5908aa5164716ac2cc827d08ed2c861f881dd003603541f6868f0b6d2c5e0098b16963319e41594b178452013a42cc0d5076a0ec41f5801510b12c461f88b1690470fc4588803910461b0c58bc9ad07912a8e00c83ea90472c441f88aa31046182a551cb110e421c746978aa3162e145c5e94b178d821eba551cb1100721b0c58b86fb1a9e1b1438f871d15460ac46a582b50c7e19aa58bc6c10e42)))) (q (q (ReplayFast.packedGroup 6 0x1c6c0ce81d90db6001c19c8081063e010c0ab80fb0f86079466890171971076616085a10b32001c0ac852e833b095402e81dd0582010c06a85a70b3216dc3218548810316841d5818b03ba0b0402180d50e3a1c6c2d585a70b32020429786db0b6e0924321889481fb010c2d083ab016e062c0ce8087077e03f41e5419d8b42166405b8533060e33640ce83bf060e0954021871d01f61f0c0f28d570a3233dc15f8af8833b06742d08599016e14cc1838cd905c2095430283bf0f8603f46ab85190c922a620cec5a10b3202dc299830719b20954390871d033a14645e9419d860e095439083bf01f61f0c6ab85190c962bda0bdc599074605ea0cdc0df0095057e19a824e81071c7438d815f02ba1b6a01cc5990746020c01c817b836202de160875c810707741608043076a0ec41d583a3211e101c42a83c8807316ac2d082e103b2113c02f803900821814183871b0e22144c04180b710ca211444681b9069a152c0bd80850e9e19b482887e3115a1f1414a848b0b121bb40cd819d07321a943bb40b78106144c2d585a105c20764227805f0072010430283070e361c440de830909ee02dc303819b033a18cc32d834d0a9605ec3369051073218c43bb465b928602143f6463384aa016c1708b35013a109a303c05f133a248c042834d0a9620040bd873b0cda279c3e283bb0dda19244fa40b78106144c2d585a105c20764227805f00720104302871b016e26744918085069a152c400819f82f61624456874e816f13dc18481bd0b56168417081d9089e017c01c80410e22044c08a80b70c0e021431982950916162439a88ad1516067c3548675107d067e37486e70e4a067c3c946338e36209c34784e88c0f16ac2d082e103b2113c02f80390082181418382c10e36250c1a6854b02f619b43e286ed0c92192c54d85391501020e2d585a105c20764227805f0072010430281dd0582010c38f871d0e36021c041899d111a202408981150e7602dc54e8a910d1e0f641dd8669152e031c54d809d0c9231d2289c5ab0b420b840ec844f00be00e4020860505821c6c38881370a261dcc041899d111a202400381b9031e064418482950b1203ec3988a81068e0e62289c137008216842cc852f0c0e144c324825500ba0b840ec81dd0582035438d88eb0a320eec5db460784aa01740ee82c101aa169c2cc86750a93136c1f7845110f5144e2d081370b3214bc020830704aa1c6c28c897711fa0c2427b874689d3010c41842e1860e354c12a871d0e360b843d88ccd066a278a170c2e11a9e132c65243e5841e178a170c30705c2354a0eccb3503b10efe1608006871f08640f7430785820c1c3ae877e860f0774160825501aa129425384bb07de11442128437008625ba160c1dd060e010c06a87210e3e006c160825907ca0f842fb83bf1a090b06183801b003231842d583b5002a03bc2cc83a3036a010c06a87210e3e0ec41798d11071e0f941f085f710b234140f482c10e721d4433c86ee871f0c1c00d8d1107620e8c179801918c209541c7845f0f110c1e18383fb832e0772183c1dd03ce09542d585a70b320ed41d883a3002a006482c81b501de091418383f107ba0f8412c82f307f613a46298bf718f2086417184f3930a28d408a886c89d30ec41d181e704b20bcc274874b09e6086460e82e317f513ce4c78a63013a201a274c3b10746079c17985a720b213a42798bfb1962086433d85e289e70b8c08c8117183a086442344e98e421c7c22f8b1d1462175c58f43fb87620e8c0f3825905e616640da871f076a0eac6368a791a861e2417180b7102e19dc3b4430783ce0954183825909760fec32d8acb1a8d0fee0f3830704b20f941dfc3b5076200541228780860f0ed41d881e7002a091400c83a305e60c1c3a98750860f0ed41d883ab074631b453c8d4305c6408a17bc2db055d0bb61f883d284ab077412a804301aa16ac2d0859900360bb4203874907d60f24227847701be001c07c804a85db065c696804303d234bc12a801b01aa303c4ee820f043a082c67082d114910b8602186431061096638f871b07620e8c175869884ab340412a8d3900e2196c45c8d3704de1d8212ac6c11a0216842cc83b10746326417582db0a5a40c4339421f96ba04ec4ba40438b86087c02183b1076a17b4123840703b9087e2dd85c300860ed41d88243048e004c17085b303ba2164591875d15a9085e28c84a480871c8438f85c31046010c10f8625042e10dc12a85ff19ca16fc69f83c509520afc32b42559046087c10b86070c4a07742e185bb19ca16fc2038d3f1826002c5814217843e208c31282e1042e16ec69642178086010410f861510461894314821703ba170c17085b301aa1c7c38e871b0e2216ac2cc8259077a2df45618a5d172611dc1ec80c3060e1a545c189eb0cee13a42b481b906ee33cc35587ad0f724304277870104aa226212cc0430082087c30a821703ba0b84390871f0e3a16ac2cc85ff04b22ebc53d8adb16ee11dc57080bb009a220c41742598e421c7c2ff8043043e208c31285c30e3a0bb45b283c10b7e1f245b682590c9a2bba176c823043e18945f180430082189c10b81dd079a1c4427983fb051e22146a384250dfa144c3c9421f8086085c0ee83cd0b8616cc06a87210e3e1c7438d8bdb175629dc18382ed0cea1a541ec8b730d4e) (q (ReplayFast.packedGroup 6 0x276437b43758a161afa19dc131082e012a17cc24d06f6093a16cc09101160a84077410f821e042c18a905884e702bc476812084b308c4173820a807300e452c41fd8072121a0eec03903f9065e01c8b0c82f300e417c40d580721e62041c0390b5d010e01c83b88077131c1e840398076035402185b70c82190c0418d4f1aaa0fec6a18625007212a41e584370792182c1f886490bb900e606a8043007200ec2db80830c86231c6888d4f03ba0fec6a186250c82355400d871d0e36128c25284bb0a1a0fb436d843307e20c7c21b80b9202e33ca041c03b01aa010c2db864103ba1b040418d4b04b21b54127825104a609bc139819702f109ce01c8a9f086e2b3421842598076035402180390b6e19046a584350866114421b83fb1a7e06ce54f8253049a055e1378a448107055c18f82d904b212b4255871d00761c6c36d850d03ba0944570826f049e09cc06a80430b6e1c7c3888599076a0e8c25380830976130c0d9828307de0dd4228833b0572409c326861f0c422824313862906d606e439943758076190406a871f0e360abc168867d0cf6082c3bc8b0084b300e401d8273118e16641d1825885b31c7401d871b02ae0c7c51986da84b3342412d81b318e209cc666803b01aa010c2db864307620e8c12c82ef194a132c1ba4157807609640ab83a3076200ec06a8043007216dc32182ef05b21b540ee843508a2231c2658c91154a09bc159867d0c410dd60c782df13750b6601d81dd04a22b8406a82d904b20fba16cc71d00761c6c36d850d04a209bc22882b30c4219f42534273807600e438e871b0a56225a0abc71f0e3a0ac4251864d110d00ee0ab803b1a1209cc811808318e109ce16d8ca4807707740cb803a8107077401c80d5008311ac00c8aea807713a4020864502ae020c01c871f0e3a00ec55e862504e61b143618ab8808313a431f81570106010437182d9106a1b1456082b285b3055c68681dd0072010c06a87210e3e0ed41d885f90bee103c107824103de09bc13a824d18ea099400c87a88083010c06a87210e3e0dd42fc820f05b201040ab8083007234340f7861504e50dd6041803905b234fc183c62504e50b660ab808303ba00e41da83a305b2094c3088437086610c4286846b101e0a0c170c31f04a10b660ab81dd0072020c1da83a3049e093418f8283101e11ac286843484e7183430582531671055e0ee83ab0746006c0ab872f04a1055e0ee801b02ae001a0fcc21f1401055e0ab81f90106077401c85a10b320ec41d583a301e60cdc29882ef049e10cc1298437032e2a7c39641f984fa07e40ab84e9010616842cc83ab074618fc13986e318ea03cc19b8cd10a6232b428d832905b10b0612b81d484e7055c01c85a10b320eac1d180f3066e14c4127843304a610dc3084255827a25820abc27d03ba006c00381f907560e8c395824f04aa129427480830e3a16842cc80f3199a14c40ab832915ea2d7437d86491a9e18fc6a54255810600e4286851b086633342af816883b3014c0014157810633341948ccd01061c6c2d085990a6220b205dcab115661b0c55740b98bc2299c30740b7888e0cf2041c3fb1a8e077401c8083086e10c42358c7d08a2354c06a8a4504de09d41288d15063e006c3b3820c8107077452b8d5303ba020c5708a9f04a60932041cd530072077406a8a9f04a60934038c26f15e2291201cc307007232d41df80f30072077416080d507620e8c038825919220fbc05b82ef02ad00e638f871d007202e405d808304b22f2a041c0bb01720b8404180390e421c7c3018259178903662b783770cb102ee041843700720b8418382c104aa1c7c38e85a10b321d7466c85330a3217a205cc4cb097e0c1c25d81d903ba0b0406a83ef05c2020c59a856904aa10ec21e843900721c7c38e87110b5616643cf87930f9e22b4380839306ee0dd423b809501b202e43018adb017620ba05cc7210e3e281405c882a83b32fac5f480b781aa1c7c38d893a810707742d0819703b200e412a82e10e3e166427e8259016e09cc29780830a322efa041c2e103ba16840cb84fd016e09cc2d383b1058203540ec825907da101c82c80830072095438f85990a5e146447d811513fd13f616081d9010600e4390871f140a096401c81dd05820354390871f0b4e0ec41f68bc5080e045482c88fe84b3010c06a85a70b3207a659785b6810716641d181b10106001a0ecc30703ba065c6a3803905c21c8438f85ab0b420764227866a83b307740218307032e351c0f481d905c21ca410789dc83b30774160804301aa169c2cc83b10746001c28981dd032e0c1c160804304b2083c0ec84070a860c0e07c83c884b3010c0ee8197060e351c0f4803905c21c8438f83b50762189453a830316e107666a38c21043a33da0bdc91902262102040c90d022a20e201cc04301aa00e4845803905821d74183825519b2146443081dd058203541d583a307de096459184fc80730ec41d182ef058216642d384db010205ec01c830703b21ebc6ad84cb0cf2253c4dd8b25027a1d7466c41d983ba0b0406a85990b4e136c1f781570eba0762289c5b70c86136c17783ef02ae03cc0ecc1dd058203542cc85a709b60fbc228825500e232f40cec05d10f5055e16080d51646083207ec96d13d204ec5a240fb9212266c0a08996810303f40bd82c10e3a) (ReplayFast.packedGroup 6 0xebc0e381c10766004447f85430485019e12b887e80cb019403380a3012e248c00d875c8147071c0e0854280cf018c216850a80cb018c21681c703860294418806500c610b441883a1075e071c0e081c3038a143428582eb0146308c62882db094e135c040811500ce01843fb44d78386071445a806710710296031842d0a1633e4031842d075e071c0e081c3074207142868c3b05d6324c16d84a70102019c03088128147014c13a80a303e5025e04b805300b230b204bcc2300aa3152032cc5f00a6022c61c4063838e070c82387eb00ca16a403188fb0b36071c0e080c709b20ecc48480a5075e005c12285ad083623f43fc84d7180a025c64647f997fe31fc04bc3f70992025a26bc063121202940e381c1018e005c47d87eb0b52166c26c83b3075e091400280cb04de070c1d0850d0a56059438682eb0492135c34c86bf0c7e1a7c2d881e11252231c0f747eb80c6071c0e080c7002e032c13788fb0ff233e204bc1c70386071440e88d312ca293c030888480cb018c1d780a507520e841d98a7911f6346c286892880c702940e381c300c631ac02990471879018e2188437014a071c0e185ad0766411c41b8097184631bc3128a9f00ca018c3f5409984de0b8204bc0a50b5a0ecc41b81c70386411c029809701323102051c2db185102660e381c10c4a291405180990ffd02960e381c3014a411c40b48f58382071459389f9022623d2479c1c1038a2cb44fd811311f1215e0e081c510ae045c4f74817838e0704286896d0b52166c1d781c703820e8447980531896136c1778c2909960b7c40b48f3984631dc2d4859b075e071c0e183a109b6314417784cb05be23ca4c4c5c7209925b62a188fb09af25b41d083af05e616a42cd84d7038e070c61d8d27192633e426582e311e525b62538943898e132465740a583421714393850d0b46166c321853111da029249dc2cf022124be3718656814b02942e284a709764132052c1c1014a1efc491892f0143014c050492f924624a461449239876014c63140a5838e07040528c3b19f2014c63180cb04de1fe60fd8c92814b02944948c8c814b190c491892f012e02864948c50812f071c0e080a1014a025c3fc492f83e60b6c614805318a1248e0e381c10386031c0028165063e248c494c4c9094d248e6598ca9101e3282484c1c7038240fa47fc1c7038a012247ec055187230ec61e85a9075e07040e185ad07662fb4122841b04320fdc4978139131123ee0e381c1003211ac06348f3902a01844a748ed838e070c8234817902e2c6a472c2db18a1231e5fc82131909226e16d8cf891331b8c3084897875e0ecc123801304852256094874106c122361a686ec910f2a2c39a4885838e0714107802b00a22fb2441c4a9022121c60e081c51312044c438487b838e071451788b300562042187c30f041521d6189830b04152196131892890c3103c00a83ea89c31fec08987d882570c2427b812b11e6036a26ec4e10b2a137242cc09b06e6068a42ac30d053207d4122484786121aa22c1c58303692106223856c907f140427c83ec906b164c2cf847684d7154c298426984d209ac021483188d610c231ec3d90ea20f1c2aa88dc89d318f451e8836853b0a74274863d098520be2e6908a905b1324251482b82fe0592413c497154d1a961058381061600e2241c01309060c5418786a503c5208e132824e890701242418b169033419402148098b864192103c25f040d2006127825104c6097c3f6c27b00851f2611585bd062e078a103c2630b9208ac2de8249040e0de40f1830b00851c7e132871e8f87124431a47bd8b7a1ed62e2908a8f5f0dfc386471f849a093c17c871e86ab15641aa437f87120dfc12847a98a0e140c46e4799870242323cbc3890ce51e2636d87818dbe190437b477f8b861c821aac3b106aa1bd23b3c74f08611d4e2b8808309f613e446e475183ba15e446e84f901051d3e2e1886f08660f1c28085730a9a123c041474b886210d41f583ef03fb15c40fe471f84ca1ca437e871f03c91cee56886ec8e73145c2524721849e09340f081e50e3a0d3c390472f8b8e0054512472d8c7e1af238fc34f0e3d02e631280b88e570cd40b54725849e0934390c37b0e3f0a64021471d83ca0c4c0f042398472078238dc2c30e2308e40f146fd84ca1ca418981e48987006c26146d584521b52377c55501051b560f0835703c51a9e00d83ee86ab0d5412746a58b62082a347c48d08ed19ce2bf870e8cd7145c21546638b92276232dc25106a2093232cc57f0e190606196818102c918ce0c781208c631bec34041fd89f607f2314c32f049d189e22284030105181e2e7801b0c0d18861268379061a1682303c209061a09441bc85a78b4e09422f6c581036917a622f842a8bcb0df40da45af84ce093a2d5c26f0495169e12685a1853e0d440214599a11a08122c7c25f0499150e00b85428afb32145fc855f838e07140098229009115260e381c10a8709f4062451389920f5a285c1c70386022a27ec1c70382071447287d9013a216a274c491053a20da261c5cf07d5126e24d8634897f15f40d7448786fa15dc0b081b088730b6c0f843fb81e20f4614d824c877f161c2c6858f0d8a0dac53843b986361e5a1dac251049a0d44150826c87630d7c37a43ab8432178a0bbc5ed02ed0e8e41b86f50bca))) (q (ReplayFast.packedGroup 6 0x1c0433a86bb0c8e197433641758b360e84344870e81fb07040e1836506d626f41b3803e80db0704146813b038e1ff419f81f9036e070c07e899100560a441828175007e21444fe871909160e441b289bd06ce27fc2eb8863060a0a4401581c103860ea41d9805f00da03ec096826d0e8607243ac848487230c143dc417583f20c140e381c102761ff419f81b70e260dac3dc40fd83820a3409d81c70ffa07e405d81b703860ea42d1817501fa0e4417e8309060226f44ff89b301b627f42458367007e0ff433a868d13ee15a438087cf0f3e17c4345c65f0ded0ff60e081c302760d9c01f81c70ffa122c19f85a9036e0ff443585f114021b6c3238d590dda1f1437f879e86cf166c1d0868b0e1d03f6146813b0382070c07e836706ca0dac4d389bd007e07d60fa864b8b360e8432541f583ea166c1d783a90b460ecc1d086f50dee1a0c121870f0d261f2a325c70f126a1c3207ec28d0276071c0e087fd0b5a0ecc07e82950c7227f207ec28d027605d40e381c10ffa0cfc0fc80bb0b5206dc27783610f8e1d041d189e101fa26cc32589ff0772191c32f85f10cdb1bb4500464b851a04ec0e080fd136607e40e387fd036e05d419f83610e820e8c4f085f313fa13bc3c787c70752168c32586f70c8e199c4f98545095d03f60db828d027605d419f83610e8207e407e812c8c970a3419f813b017607040e185f114020d2c376864b0c0a191c4d9877901f517ce2d683b30be620da1d1c02d025905d60e087190e2e27f406d89fe81fb0704146813b038e1ff40fc83a90b5a168c1d9802d13c203f438c871513fa0e8c50040fd851a070409d81f9038e1ff401689e1056a0cfc0db81c3073219b40ba80fd0dd60eec4f946eb83860714441428d83860ea42d181c5051a25d437b86eb0cbe197408847b980560a4444546eb8b460ea40e1828d12ea1bdc0e0891b06d207e42d683b312e61bac41b897110760c840e181c70fd20a5427b83090e2e191c2cd81b7074213bc3dc88429077070c14689750b460ea43c0c7810de91c2e32086de8dd7168c1d486f50dee190436f86838b360e840d0870e851b07040e1891b06d2071c3f481f90b5a0d043418973061213dc38586eb0ba60a3437086db09ee0c2438a859b036e0e8427787b910751bae370830909ee1c2c36d87150386071c3f4859b036e16b41d983a1106e25c414a84ef07321ee446486eb107720ec35546eb8f8e1b8436d80bb10ba1bac3518d4d126b190c36e485d83860ecc2d6883712e21ee40e387e9091613dc18487150382246c0db885d0b2222b60c9812890bb13dc2cd83a10dce210e423883b8cea1c3a385c1c3038202ec2cd85ad07660e846a8883b0e1600fc42e85d3106e210a42ec1c10386246c2b78715038e1fa40db885112e20a5424584ef0e661ee437386ac90a316b41d9863890771c540e181c70fd206dc2d686751076174c35587b909de0a361468295128229444b8483b817635440e185ad07662142341c6e1038607e405d85ad07661a0c36d8d511076214641b8d45108718944b8483b8176070c0e387e90382246c3b58c1f005a00ac4b385f512691dae3b5876f8832071c0e2804a8ed7004463d818f19651a0e37085a90b360ebc1d086830e161aec32086dc8d071b840e081c3123607e405d86830d16254408986dd196502ee2cd83a10d821c3405d4755838e07043f9829513a11bc60e081c313a604f44af42558382070c12a469d8382070c0e2883b027a21422f8c13b0a9628020fcc1c10386071442e813b1085036e2d683b30be220da05dc5a307521b0437a81c1038600fc0fc899d12b62d742a5834d139e15bc1bb81c5119a071c40d87130b3606dc2d683b30c722d6430a82950916184c05d8b4b0d3a11c423b80950de21e4c3ba8733115a229c06d812503451bc627584f516a60f645a0469d8b460ea436086f503f226742d683b30c722d6430981c710360a5430a86fb0382273c0e1895b16ba152c1a6856f06ee07144668713036e0e844f186470eaa0a0c0f386f1148e07d4583811305fa0b9634e876b05c91bc614a802b060a13bc3b787c70c4a1bc23aac1c7103616b41d9863916b20a540e1895b069a071446681c1139e06dc04a827d0eaa279c31281f31a06068468749e38b460ea436086f503f226745a581c7103616b41d9863916b20a540e089cf0386256c5ae834d0ade0ddc0e288cd0e26166c0db89e308f2025413e875513ce1b8c0f98d0a93cf07cc683475582260bf43aa81a293c711ac4f186e318de063c65049e398e6063c65441f98382070c36486c503f126760e081c30d86095612a89d49337071c0e183a90766022c1364997998630b421e8cca92db111c33f84331062065c1e34965907e020a491c3890506173438741bd852e09b20dcc1bd0372132408e443f801a10fa47ec3170cc21afa47cc2a101e112d625884b5010522d61f6848f07dd2216219848d086921fe2a7844e9073101c56c481784fe09e40214813888e10ba3ffc1d50ff321a4158474f885a1d3a3f5c05309af034405641db8b8a1c9a052c12f0091028e1cd833306fe1e22050c5c7080a16ec2fd406380c6168c2cd852f0a5a070c0e08065866a076a031c50d135a01940318451038e070c82380a107ae132461440a180c610b44378065079a16a42d6850d078a0f2c2dd841b0142) (q (ReplayFast.packedGroup 6 0xea42d1803f0f120dac37a8d511242189429e83410dda35143e385c909de344c18282fd03e1036603785b501b6070c036802b028a071c0e081410fca214448e848b052a1c640e28833017616a41d783a90b461bdc06c89210dba00fc29e83411aa20dac31280dd1a8a13dc2e286bb123d01be06d81c300da00ac0a281c7038205043f28851123a122c14a8719038a20cc05d85a9075e0ea42d1806f0dee248429e834101b200fc36d836b1aa218946a280dd09d613d427b89191222247c35d85eb0d0a16da06ec1c1038a070c41985a9036e1dd439990c105fa0c24380890d123e19d443540d98b460ea437b864a80df036c0e1806d005605140e381c102821f94428891d09160a5438c81c5106602ec0db864700de248429e83410dda1f143cf84f109d613dc48b8919123e19840ba890b007e0c041df406f8752168c37a864100de19942db406f8386071426681108057071c0e085ad076603643f9802b091618e44e8402b80da1a7401586f109ee0c2403781c103860364487813f0a7e071c3f981b701b6164406e80fb8042000a06ec58b0259036e28a806c805701bc0e080d900da070c07e802b01b615842b289cd02ea00fa037c1c101b2070c1d485ad0b460ecc38c87130e2a274401f89d5106e1a0c37b402b838203640e1890f00da1a7405d85a9075e13c427584f5139627344e28175007e03ec3aa806f00561af435f88fd0d1a19744d589b504aa0d1c18083710f4500ae07d8755038227440ba80fd038e1fcc1d485a307660e840e285d30bea261c015830501ba1cd43ab822103ce185430989a313920a0c06087890092307a037c1c1038e1fcc0e1890f00de0eec4e340fb8b5a0ecc07d40fd8382071c3f985ad0766122c24489d1138a03ee2f7883681b701b40e081c301b2243c29f81c70fe61a740db85ad07661e7c3bb85910f8a1d6c82890d50b1603ec4e8883701b617bc4c389c5060a0e8a07dc06d0382070c06c890f0a7e071c3f9869d017616a41d783a90b46188c14a80fd0c8e1bdc35f86bb04aa174c2e2834b0c0618144e380fb0252272c09589ab06020e8c1dd89c4825707040e1890f069a04ac02f839682570ea41d9826d0b7a075c1dd85fa825307040e387f30386243c1d483b30c9e1e744d5805f04da07240eb898700560c1411140fd8382070c48783a90b4622344ea86f70cba12bc4e540d981fa168c1d48781038e070c036813d0fce21444ae848b052a070407e803f0e2603642b3869d017606dc12a86db0a7a35443128d4502521bc418484f70e661e7c37487b70d5904a60e381c30fce1dac60f802d005625542fa892c81fb070c036813d0b5a0ecc07e863912b903f6036813d038604d44a280d9038e1f9c2b3869d0b360ea42d183a10e1e1c3409486750c861bc427b812b0a7a258437b864701fa211c34886930f5a25644a588a70232216209ac0d900da159c09e869d0b36070c1d485a307660e84387870d0cea190c09486f109ee04ac29e89610dee191c07e88470d22248c34987ad12b202544a588a70232068a095c06d0d3a13dc18481c7038604f43f3848b0e32159c0db83a90b461e7c3db86a90c8e1bdc36e41298b360e8438781c7038604f43f3848b052a1c642b3869d075e06dc1d485a307660d9c0ba894b12b2044c17e8ca109d6189453c86af0dee32a4521825481fb070c1d485a30a7a14ec4b08957099a1bda06cc1c7038601b409e87e70d3a07041c98377032a06441b9836f007e25144a5885106ce2574378848b025600ac0fa892c80db01b42d683b30276071403688cd01b22d6c27b830903f2070c4ad81c7103607044e783af036e0ea42d183b3052a122c07e821f0dea1bdc320813502520d141a4817115ce2a1c4318665003e00ac52381d7035a41ec1234135838a23340e3881b0382273c0e18377032a06441b9836f007e04ac5578b070d06007c0158855148d04a609a848b052a1ccc1cc81730e6223242c4818f025104d614a813481fb0a5427b8309069a03f409ac1990326225207ec34d0a96122c14a84f706121ccc0c8813481b307e403681c5119a070c4ad81c7103607044e780bb0b520ebc0db83a90b460a4407e830505fa0c045238b0715ce036c1b38b59007e122c2b7828d0dee1aec1dc821f0cea2d042a584f501b10a360e288cd0386256c0e089cf036e191c330865f16a2087c2a284f10e7507e603685ad07661c6409dc63916b103f60368391052203f40e288cd0386256c0e3881b0382273c05d85a9075e06dc1d485a307660e6446a83610e6223240fc86f30eae2d041468a47005613445a8813b0dee1afc10f85d30bde152c1a5822316b20724245860501ba2a1c02f826c851b01b41c8829101fa071c40d80bb01b60a342458b58872307044e781c306ee0dbc01f8367160d0a460e1806d12b607044e783a90b460d141a68ae70d16087a146c1c5119a070c4ad81c7103607044e785a9036e0e6446a88c90de607e45a083b902762d442a284f1115a1cca0fcc8c909ea0e8a09dc6470cba087c2a586ec81fb071c40d8291052a291c06d8b5880db02ec0e381c1036e070c0fc828d02760cfc3fe806d0b0a16342c384f109d613d427b89f313ee27844ff80fd02ea00fc1c883fd09de0a4414a89910be627f21fec5a903820c141808991136619841dc43918b520ebc0e087d10f8e) (ReplayFast.packedGroup 6 0x1dec18086dc8d4f162c0dc43ff83720bdc0d980f3114a1a9a147c1b9036616ec14782f71f650a3e0d986ac83730a3c1ff84c903721c6438a860b094e107c28943ff83660ffc0dc828e8e6b129c2b1c121028a0aca0dcc4c9094606e425385370a26158c29d83f507e622821ffc5bf1a650a3e0d987310992128c25385370a26143c21184ed08a6260425783ff051e1e32398c5bf0b763fc2389c0f31dad1bfe0798ed48de703cc7aa46f181e63cba376c6131d6d1bae0b7814a8d5b184c4528eb48d4f39fc3098f3a8d3b170c71346938b863cc2348c5bf1f391a362df8eda8d1716040d846898132405a341c5bb0b7e3952332c5c31bfd161602a80028583170c79941b38b76170c16085b30b6206cc2f88ee71dd218941b083090976131c1688eed0d361a7c35086f90bba0f3c30d41b3858217c477386651dd211840d984370b0919ce28d8329101d19b679486131cf1199677086131ccd15be2e1856e8cc3170c74845878b863e5a160c5bb058200342c385bf0be2381c70583611c1212ec2638e0d057e16cc2d89017055e0c7c16882510d3e09bc37c865d8c4a1872160c2c10b0e16fc2f8800300aa162c70542c181e616fc2c385f11db637f476c82bf0581161e2238586855b0b6c156464b8c4a18f610c85e08c7714ac21a46298426074a313c50d0e8a195a310c4511529184e002858e8c0f07441a58b0a8c07094c0e74601842a10e22f9c20d061a08222f8c4c906c117be16d8120814f144c09080a703e517ae2dd8f168bb70b9c106459981e63b622c7c5490b1d16462c78243073e09e42d3458f8b6209f446581930c42096a2c6c209041a0c341234345843a0d122c5c2bf0ffd161e21884510b0b10cc286858485db0bb41e2458587a60fc446784a48adf16ec7ca40f581d203d42b7458386520ac22b0c4b30ac115be00280e9091e012a2b4c329202d158620b83c48a9710dc1f883c48a8b0e1c0d8453f899219fc22883d68a7b13243d8453789920f5229ac5930b3a136227ac261049d13be0218b3d0b521362275c4bb02e5134622884c2899b0fc425d813e87f716c41df83fa891708541098d7a891305fc085448584b2020c2318430890710d421885710a9e14c2221c46904b10246044892b01210d6616783590215103e18b86be87fb070c0e3808887f7001443a82ce877f0d5c1a7824e84cf0614133808886f30de40214259888609621dcc39b074e0e94177824704150ec6009822f04150e8e57189a9022a22a21ccc577035d0e5e1cb89b1022622ba1cbc119022e21321c9c4591d6d0e461c381b4871707140e1810885370a6c077437783a6083c53682ae846708cc0274375898e128a1b9c52108650dbe2a6855508650dae02e800286cf0afc52a436187ae1144572434d842623c40f7834b84a62c821a4c015081e0fb21a3c51900ba10a217bc2bf05ed0d160e9864d0bc50cfe15f81d2863b0b6c184c2b3060b02640f94301863e405a17ec24f05eb0be419b429185a21be434f428d84ce18a212cc44901050956298802a844707f421a422180b60bd210fc05d11d507e6114848283eb170c31e41b78802189a0d1c27b0b31067e47c83fa8333181c82f419584ee163a06cc5c501b1064e00b863a81af16fc06b419189ee211a0bac5c504b105ce2e786a682e3171c43041418716160a09fc5cf0bb504f628383b882770c741ba41358ab20ec2096c5c3078d04ae105820d044e08943f641298a6e164c29a40fd8b6211041e380dd891e10c206dc625194102ee09684af21aa1cfa047c5cd0b6d01be36e86db0c8619ca036c1c7038227c4412809b159100fe11e81e0805715ac03781c1038605a40158ccb00da00fc05d81c1038605a4015806d007e332c30886c1011e07040e18169005601b401f859b07421c3430086c30d8a2d1206cc5b90d5e17da047c06f0382070c0b4802b199601b401f81c70b5a168c227808904a6023c05dccd70dba1b84308408f8b4601b42d6808f0386113c0e3808904a607040b4802b209632dc03783a90d821bd405d81c7038607140e781d5041e002c5ff80490972001408540bb8b7e0ad425c8670811f070c2d685a300da113c0e3808904a607040b4802b199601bc01f83a90dee023c667406f8382070c0b4802b00da330c01f859b038e0ea42d685a307660e8431c806f19a61c3c3c486f519ae1bec28b897716be2e2c5ea8bd910520cfc227854b00be10a402d819e80df16b41d986391996166c1d485a30742190c31f86f519ae1c3466786e30a2e2f4c3c58bd880db07040e181690056332c1d485a3086a09441278451086609bc129843700da1bdc66780bb01b2190c03740d98382070c0b4802b0b360ea42d183a119a61c3c39b878919ad02ee0e081c302d200ac665808f8dba01be44c8cd680db093c12881c703860ea41d9806d197609f462a806f086e094c132855f185a01ec5ff406d876609441378451038e0e840e281e7050623ec0608cc100da16fc2db83d307e2012c5ff83f7198e171480f8cd280df411c136406d8c7e1d84669403f838e070c21b8997011e412c4cd402b8382070c036802b028a0504428891d038a20cc2cd83a100de036401f870f0d2206843498919121a045c6508625193500fe06c864700de070c036802b028a071c0e081410fca214448e82950e32071441980bb036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa641064973854a03c24b8ce9d08b23a6a01fc5bd007d21ae4b3886b1e8d259e28c85171ea125962e181e092c3169c55b495f84fa0baa4aec265049508d612f823503c124fe2e787b686f30c2c1bc4557898e0b7449f8a4083170424086855703150e8e2e385b6872f0e5c1d14629801618a24adc95b1e6e145c796495b8a3642b2481c90321911aa6354851b0a2e3cea354c6a91e8925662488aa68243132c09049579e621b8c79949558df63cd24a8c1eb0a611a2e062868b0191081600b8204862f190433886690a0e0c5c35e40b58116124c05a82d8929b153427c85710105252e28b86ca928b22140fb84348ddf0f241e384f90ddd250622383c692770a5c4964935859a22222b3c17f01210da62e385cb1f310cae09084a706d2159c19546d580261b523e8c48f0fa11ede00987b6858316fc1604233802608ca0fcc3ad03f10a062e682808eaf00643ab46ed8b961bb2205c5c70815066e008819a8693171c1a4493381be0044026492d82da0e1c141492b85b607b610982b3063e094413781ec92470c541674911831a05b22edc50d02d9048e08f8123055d13a650181e4854f0a9c27445498b9a005c13e85490bb62442490c21503a1247e15a810c8b1f005c2c74123856a048c08646a58b7a1a923c7c01b0f1d237e00b85c911bd24763c38dc0923725fc04c8a60922f41642ce818a9223064c13e82810b4d243e11e8924908f129442382b29217006c003485988b20f4a30fc61f10b124160798dfc90b30f4c42c81ee91bf152413e825b0326093419982310b411b5636a855f04522c1412f88de8edb18943b685dc91fb349c7c386a51fbd23ae18f8a6091c703cc70a46c98d92186a140c2e905020832464c4971191237e0d1804291ab03cc70948cf81e6366a466c5fd11930a9c31c48af81e63b4a456c0f31e9122a60798f4e914f03cc7a6471f99661c7c70746a58b921a9244ac63f0f030ac43c086cc811f18fc047488d9196064c3cc893291170b7c26586329107116480f486b8a363f62430c0531bf9050e0a1800290bb132c42e40ef854a03ba42ec2e30c6121661078a8c8287132c0a1430585ba0c1480d485585be132c31846238996051616f84a702420514530461f8c46187a40cc8651031214616e902284e7063c139484d81e63d7a423c147000520ee3d8851900ba20ea421cf5700b63a1241dc4bb11c60fba414c3a10b460ea412ac33704a91e4e02d85e88d5314647dd415182a21aa23c2c26f16151db63c9860a8c0f0854303451f85be1e120a1c14313310cae28f876d0655209628d881b86521e6a3fec0f31ec50e161c286948fe703cc7a247ed81e63cf23f4c0f31db91f9e350890483130efc0c4836f02211f462cf8597092a14c421747cf8a5e092401547b78abe1eda3e5c05b00ae37ba357c63f0d5e19ba111c8fb08d6088c41847c781e6360a3e2c0f31e6d147628e84288f73010c40b833104951ede36a8abb04522c1410581e3052e0e0443a80428d4b28ec11581e30d4a07823d6c87500711e8e67f871f1c611e7e38f879d84ca0ff23c9c6e114351e3e2a4827d03310e5622f83948f1b083c35085de8f170b6c52547859dba0b6c7a147818dc20ad433847798b96422a3bbc21515bd1dd60798eda8ed70994379475b84ea29123acc8df13b91d5e26a846f07dd1d5610e89dc8e9703cc79447458a5610ca3a1c0f31e951d0632c8f76814b001411780a48e7f07141d481c3075e24ea39dc0551be51a9e2d880050d4d1216370894c81eb123407a44438886149429084848e3303cc79546f3a04a0932221c435088610ca376c4d3081a0fb2356c6a30996219a07bc0f700911a9e23588fb0e95196616d9022885b10d421684308287050c25346138b62001430943858d360e1432c442d885a130c0fe81728817102c336c4d307d918de12b807a8c270dbc4b242a98c6e126c15482a700990c4618886be8847116428943ff8992000c2898423094d06e61998250836706cc1ff81b90b23146402e868c8373170c0dc843f81e63b3a0d9c1b303720ffc2e18ee487ff0ffc29e85c3037206cc21f84f1863a3dca21fc1b90366170c30988a51d1d0ffe2e184c903720ffc18e87ab01e619b21ffc5c3037206cc0798f2c837306e41ff859909e206cc7868ca3193e146402e8591094a10ac21484ad0956114c22b843f0f0a1e4a2c8c1b907fe16640d9836b1e1913c62df8f1c87ff13c42dd859107fe1464000868d88b210aa1ffc3ff037206cc3468f0a86030c04129881e86030c04127468d857e06e40d985b1000a405c157831f05a2093c128825304de207c585820f04163bca2c8c58b07fd13c62dd83ff057e06e42d880050e26405c157831f05a2093c128825304de207c585820f041612be0798ed087ff06e40d985bf1e1e0ffc28c805d085610a4252845308ae10ec3d884bd095e43546538cab0eed0ffe079868c856f03cc79f40bb89e20adc05d41b98992262c0dc428f8b2a06d20dcc1b303720a3c18e8fb4851f13240d981b90de616c400286ed00b2063c09082d1041a09bc23080ae837313244c586a7001600340dc828f05ee174c0e481b3000a0ffc67f8e311b6e229474e80df0a6e0fc40cd804d025e16421ffc4c90d4e00340dc82bf07fe160c32381b30b66184c29b882d094e0fc4254850d078a22946f98ebd051a) (ReplayFast.packedGroup 6 0xebc17581c70386071439f81112096075c15a80490da20ab40fd8a7f18ed0ab64d88c0483f707ec15646d1875e0ea41d983a114f22a7c65042ad855a31fa036c5cb0b52171c1d786bd005a0f8c2da85b111260ecc1d085cf005e0a0c128831f117200b41f183db0b96171c2da85b10da201b20fdc1c703820b6c42b818f1016027c3f8406d875e0ecc03682cd13162222036c4350b520ebc35e83b307420a0c17581c7038a090c02484b90cde0ad40fd87b300da26e43fa82db11751fd613a880a8f670ebc1d082eb18be2fcc472802283f726ac00182ad035b314402d8c96805b00b42e389d90b520ebc3d986bb005a171c0fd83ed000a0d2409f802f075e070c1d983a10b7617f483181ad11611ece01685c70bb3190c39341fb805a171c2dd81e8805b00b4261802f0b3616b423b802d027e176416885cf03d200bc0e381c3100e27cc0fd8bf30b86411c62c8097130107ee09f84bb0f66071c0e181fb208e025c00141fb83f6002c06987d3031e170c65b47d3838e07040e287f500521f4a3d9c1c703862fe46288c7f00b2411c001800918511766016813f0b9e07a400d83af038e0ecc0e2820b0b86012c12341e98b52166c0f441fb97e618cc5ff402d838e07140fd80510bb200b45fc8c0518060bdc06b8c16805b17640fd87b3005a3214005800300c60164015833518fd00b60fd89a9075e0e84175802d10e20ebc1d082eb135216a41d485ad076620146818cdb05be343c2e582870d7e342c1678837057e28ac2ea8a2c805b071c0e2802c900b071c0e082db12362614402809d14611ece4d4802f075e071c1d081c518be314417582db005b21ec402802d10d917660fd802f075e071c0e185ad0b460e8482585d9025a10dc22785c3100e078412982eb13621ecc6288c6b11f7086421c47b3838201ec6148c3d185a08640c782db130917661d985ad106e071c0e28051182204b401781c7038a01445f98c0517f2070c82583af038216b42d183a1089e201c5ff82eb031e0b6c4df89850bb226da0fdc3af038e0ecc0e287b3048900be0e381c5005e004448481fb11f60f6c02548fb838e07040178011018a23ec137890908a2150c47f820f136a347c2898ca0936b07bc5228d0283f7071c0e0802f0022031447d826f121211442a189b503f6340c5228d0683f700bc0e380110382150c062826f03f601824f9c1c7038a1f024dac8fb005e00440e381c10a860ebc1d988ff0486250e2e1908a91f700bc008876e900f0cd4295802a80c322ec0f9402f805e006403085a90b3616ec4bd87b509b501860e381c1005e006447d89b50a8601844038cdb19fe002c001806300ba00ac19a8cba900f071c0e08543136a00bc00c88fb018a0184403491b875e071c0e083a1038a0b6c175886d130a201408a802d146a0f6443d48c580ae272a403c9a905e709bc0f740db80ae000a030c3b3075e09140e381c3209616b42d19097089e14e4437402f936a071c0e08543075e0ea42d683b30742246c030864305e600bc6468943048a29e41fb8219106e036c529402f80c2190c0ed89b5123623140e381c10a8616a42cd83af0766091401784d90992071c0e28807005a21e2017c5a90b3600bc01884d9038e07040e287d3075e0e843ec811905d61f52462c0610c860bcc0e381c10a860ebc1d089f305d623124f9c5a90b3613624a1c061099f190c0ed42f38b5216b40ed841a80c3246c2d4859b09be018209cc2df1a1d01860e381c10a8626d417984cf07ae0f5422880c7000a22ec1d781c70382070c1d981c509c205ec012802d005e216c43c82410006412c03180610272278461644cf9176133c16d8d0e917732bc16e8c8c85e7071c0e08543075e0e841798943038e071440a88bb005a0f5248dc9b51926071c0e0854319f20b6c5078d1b13e6246c69349f399261ef40d08cdd05ee348a238c59b038e07042d68471018d26d65fc81c70382150c60289b500560c7c55f49b58a1a018c4f9852b181a26cc00289b5085527ce2868bf90b36168c29788fb125230224f8c215039d27be21b812c93d730ec0068cdc93d3117c0ce49a993d226a468149e984260864671480b838e070440549e78716429c08549e398c633e42cd81c7038216b41d983a1050611e413a880a93c307040e1816693bf172439349d5856a0ac24e9d08b1051274625c83ca939f0a1c41449cd880a413a4e5c009000527263d381649053166c41449c7838e07144e3804891a734c421e8d48918b07040e284fd1166214c08c88d289fb13f45878115136d13f608b811313bd11ce2cd85ad08e607044a384fd1636044c4f74027918222ec33b88c48047071c0e28023100a00844364023838e071401380230fa9271e10781f0938b012c5fc494788c226f468b49158382070c0798166813707040e1894701362452405caa9101602744d049b999fe146465d4857831e14160e08857137101b60e381c10a0a01b24dec45908be318a4dac1c70382114422f80c717e526ce2cd81c10386168c0b38165066a14b20aac3af076605524d8cc5f00f630e24d5cc5f191a32ec4458d0e9353087410c8cda934f0314065801908e1268e4ce89271542020a4cec4b3096e020a4cbc31b13230a7c122413d8f5204f4202840f212d262e20384050489261e2bc84da92ff0fdc2f14977a12e16840f249758416)) (q (ReplayFast.packedGroup 6 0xf821f1c5bb0382070c0e283df8b8a0f8a035c1c7038a106411e8050801f1d94035800f00c216a42cd83af038e07040e183a1038a138417784db07bd13862e180610b52166c1d781c70382070c1d081c509c2274c2e685cb05d613641efc3df07c2045404080690fa913860e281c315d203cc15a81c113910f860e381c3129e01a440a43df80c2071c0e081c3038a04640bd806909c1003e3b285c300c2071c0e2800f18761f041ef85cf00360f8416f87ef18950f863b2800f187607140e387c107be006c2e783a1075e170c1f087ef05dd0f860e281c7001e30ec3e0876507be006c2e7820b00d6170c2748061038e07040e181c503ae2ba42a18c2d031e308a1efcbed00c20ebc1d983a118720bac12282db0045003e3b281c900c216a42cd83af03860ea42d183a1079a136426483df003e157c0078c3905d61d3416d894f0ebe271c59588770ded0f7e61e806117da0fdc29b406b8eca01ac1f088dd0b8601840e081c3038a0f7c2998c110972305c3568c1b0dae30242e583e393a603cc1f18ae88daf01842d4859b079a132426c87688a6707140e387c10b52166c26c8769038a071c3e080510dae157c299838a87bf071c0e28bed0f820f7a1f0c1c1038a1f4c010802510a50f7e03085a90b36136461d84c90f6501ae3b285c300c20f7c03583e1077613242658c3b1896172c4e980f315da10c44d943e18b8601840e181c5021603cc26484cb1876312c2e589d280d716a42d6800900d60eec1f087e50836157c0e181c50216044400288ff0a67075c03084c90b8601842998cf88fcb12ec03085a9075e071c0e181c50f82042c08880f3059a132c41486bf1836190c82143e18b8616a41d785ad07420bac177855f0b9a106c00d87ee80d7071c0e081c307c21f94035891287c3071c0e0807500d21fda1efc76507c20f7c3b443e18eca1ecc1efc5c30b52166c1d783a907660e8427784db07c20f7c3f7c75d13a51ece03083af038e07041d081c50ff6216c0108bed0abe0bac61c82db13751d9603081c7038a1ecc006800b0eca2fb23d9c061075e071c1d483b30742071461b800918061d963e089eb0eca1e761f885368ed3071c0e081c30ff601a448c4765838e0714028889700951b5e0e381c5000a012a368c0f30f0d19de23c84348a670b6c27440998f3602641db409d8a2e10a204dc6fb1659018604d8ca90972026c65485bf1442026c65483af038e07040e183a907660e8404e8c970a6630a433b806300a6015421a8c5118fe150c2288167191a0014062826f00c232840d08a4514f119de2998c290006026c65481c3038a0034642857d859a12e40884533813a23b464b41ad8a2e40ea04ec09d0a1a145c0158cb3066a146463f409d883a02740d6842888e318fc2e585b6813b071c0e0802f1966145c04e8019018e1144212409d805e32cc28b841d08e202740318428813b00ac1d483a1000a278419b409b875e071c0e183a90c8e027404d8c2920960b3a1d5c0f313650e5e015853301e60e5a04dc3ab0136314401788288757027407986768137026c02981c7038a000c0048bf90f821184649409b8756072404d81c7038a07640048bf90afa1f0464680950b36071c2d683b307420a0c23c8275101919de0e081c307c705941edc31f13a90eae029855d1909026e1d58c9308c2026a1d5c0d113e62fe204dc3db01a2014c04a859b0b5a0ecc1d0855d0afa11e4141809a872f07040e18164813f0fc446e409d83860714088838b15d212a40028c7f105202742e181e504a61e7461484a50a1a146464b8433005e31440e381c5086e0eec03d89c4813b0e2c0e281c315d2001464282bf013a073c0e98253001a0ff4614409d990a0ebc0e383a1038a083c0248bf9118e08746468c9b0b9216ec10589d305dd01961d7802d07e2071c1d483b307420714032809f013a0e5c53c8ca9195e1a8c1d587c117f10e5e032806d072e170c0f44397813e0b6c03283af07420bac2d486bf0b3607041cb89bb13820f8c33b870f13850f8e0e181c1121a071c3f8904b18960f6e0298764872f01b401681c3038a063c1cb83ef000a042c25483bb086229bc4d98cd2872f07142d483af0d7e0e84175809f05b60ab40c781c703860194825802d08a20f741cb83db0d46333c622880700a6234c2138d3087b71d7466343978eba334a156c8c1022a2ca204fc065075e0e8417585a90d7e00b40e381c1038a32346818d0b013a343c16f86a30ed223044e08b1f022a0f64594409d80da250a032c3af07420bac016802f038e07041d483b3038a0b3c0328c8d1a16336c15f839707b20f8c65d818f135e1fbc04f8283133d01961d783b304860ea416783a105d616a435f806d005a071c0e0806514f232a46428215057e260c4018a1f013a22ec51183d9055901961d0806500da07a401683b3005e0a0c1ed824c87c700bc1d983a1050622e2032c3af0766090c1d482cf07420bac2d486bf00da07040e181c5072e0ab403282db0b520ebc35f83e3057e07046778cb719c61a8c0c789c087c7070469e8ce9199e08540c7898487b70ef44cd42ad8c861a6a0fdcc5f18a231cc17b8c5880db01b41d983a10b9e00bc1418251063e22e4126859b0b961c3c01683e307be0f6c2e385b50752168c0fd86f70dad07ee2cd85a30a1a14bc21884370776094c1d983a10506) (q (ReplayFast.packedGroup 6 0x13c08288dc801f07fc100800e8ea3173c44f474f85ba283a3a6c3190489175e83288650bad1d1e3c288b88e7f0f1c1e4848d07c11cae261813f091a07d21acc359021905ae0b385e502d51c960bf8723202217940b3470184a61c02390ce23057e390a380c24f049a0cc419687008e1f0e9c1d682ce8e1b14ac39540e381c6022a380c27700851bbe21b84288daf2ab408546ab82fe02d233cc3ef116a04e22b2c4510cfd0dc62b283710cf21c043e686aa8d9b00543a4840714311af60de88b886a30d44352c333008513b627688a08d0b1054827467d807a416a319c555092a020a031c49900c5188e1a7837b0085185615884a50c9e1b32309c01b0b9e082444f909712ca003e1c0800e80df18ec295833500dd175e0ca8043066208ca2d6c3dd091e106a2d4c4310b4f053c21945a3888e05ea2d0c0c304a2196c19b459b89aa0fba2becdbd057e36a22afcf0f057e3b922a1c67d1b2514ce77884c71df5142e001842107a5141621b842689e70f841e444ef836616da117c22d045e010a270cdd9057e36ba26fc48d096b10441e344738af20f1c24683e288870e94189818a885b00040e941ad80b606b21fec0050191003e00787ac87c7003c37743e1801e26721efc00f13450f4600789448767003c4a64379801e0de21d7c00f12ed0eae00789608753003c40c43a1801e1a921cbc00f0f710e2e007842c85d7003c30942ad801e110a12cc00f04b109a600784b48257003c0954255801e25b2123c00f04d108ce0078800840f003c40b41fd801e1d3a0fdc00f03f907d600781f483ef003c10341e9801e169a0eec00f0e49071e00785a0838b003c3a941c3801e1c820e0c00f0ea106de007877e8333003c0db4197801e06620bdc00f0ecd00e6007803882ab003c0ee414f801e065a09cc00f03ed035600780d48107003c0414043801e010a093c05b0005044e007812502262622092c44108610456007801907d2044e4a68434811f03e4119406d92c6128a031c08511f1018607684c507a1012627083ea805f16fc04740238d0a136a007c023001d00b62e586948047008c03189148047166c1d485a30742008c12a402b82f6253a013c2df0c65008e0e181c70046411c024800e8047008c2d4859b004e137c1d783a1005e0bbc0a78060804f0ea41d0815500560cdc01384050059009e1d483a102aa00ac19b81c5038e1f0418f8023075e0bbc1d981130b86009c122905f049227540f240618046018463b862318a9009e2e183a1075e0bbc2d683b303c2092441b905f00da07a40928115004d044e1d08023075e0bbc0e281c70f8216a42cd83b3048e049c2e78112824f07140e387c1075e0ecc12383a100460bbc2d4859b113e044e09384db0225045603082db0271044e089811482ab018c007c00f0005044e0898060824f26a46088c03042a301208ac0610382071427941138226046408b9066822701840e081c510f2044c4c740278742166c3878061004e23cc30a8aaa804f0e842cd870f0382009c4d086151385009e2d483af0d7a01840e28115055a009c43685d71a81049603081c1038a049445f88f4824b01840e081c511ea046408b885e812f171c393406584ae2402024c02f012d008e03280230cea0124360882880930ebc2e183a90b7e0b3c1c585bf0b8616c40e381c5000a0554105804905a207ec1d985ad0b7620dc1d485a30b7e1bdc2d483af0d7e170c03081c3038a33a46a48d3d182e189410e887d126e29dc53a8125024e1d1a0fdc00f117a32dc39f84a9108d05560d980050b76170c1d781c70766071410782470f82012c68d8d1f00d70fc44ee4065804616ec2d483af0b7e1afc2e185b30b62166c1d082eb0d2e1c340aa802f036607ec032806a82ab0ebc01185c3075216fc1f0406b875e0e8417580611136278a011c1551052190c0e181c7208e0ebc1d0802305d616a42cd83a90b5a0ecc2db802f03b6172c23c828309b210d4128824d04da1b4c34c806b0d7d05561d783a100460bac03085a90b3620a4017908b0b9613640a7831d18bd008e2e689d2801f008c1d083af02aa0bbc2e683df001e142c1cb80f313a6273c1e0873e82ab008c1ef800f0386071c823859b0b460e5c00283fd0756055407987ce8757071c01181c1001e070c823854307c60ebc1d483b3074207143e084ef029f251c2cd85ad08ee01840e2850508e604640a7439787be0ebc0e183a9038a279a0a7c115116d008e007839707be070c0e39047075e0ea40e283ab0046053c299800513cd008e2be83df075e0ecc00f82410abe008a2bec3af07420baa0a7c59b0b46070c0e3800f208e14bc015831f00c230345ff818f0a32053a2afc55f05b601822afc3df19b6002c602453387be0ebc0e383b3038a01243b7824289c3172c26d4397801e070c0e390470b36168c1f183fd005e1384124839689c3166c0e381c10b5a269a1f1c3df001e070c0e3904700c2071462c8c6700162fcc3e08c63137a144a1efc1c3038e412c007406b838607142be400f801e0ebc1d4806b07be00340048c030ede285c00284b907c30b3c1c543df80d601840e381c51866002c5f687c1142e27ac254882c80d716ec0e081c3038a01ac1f083df11ba12a40308a6f18950f860358061080a1e7461d406b80d60f8c00480610b52166c1d783a105de136c60d84cb05be) (ReplayFast.packedGroup 6 0x4841d885b1000a0b7c07a847f09760fb41f788b510720ef420184e1076204843538433070605e416c8d6081eb0ec40908005041211fc07a84e191820e0c6db40f58b620014203883907d611442bc819d1f721a5c71880f507c2020c22683c488ff01542ae42098242047407983b10b7616c400286a7024a07ec23482eb041206bc1c1833b000a36fc6ba87f70c4a063c1e283d913f10cee09281fb08d20bac3538005080e0f14223844500c20cec04143b18b7606cc2d8800507623ea40798ef51e7a138427b82df1f8226046dc840710720fac26a8451033a3ecc09282eb08fd13de45e812089c316ec0d98fa900ba01647d986a71d3d126e25d88388763048417b83b10b7616c400284f709c2126c6c6840707d611442bc819d1e1613dc20385bb0d4e04941758e6f078a111c56e800d1c0d126e27b84e1097616ec4c087b1093513de2dd81b31e0113862dd85b1107236344c0805d0937016478586a71cdd0ec62dd871305ee04862df85bb02423efc42681b30b7e16ec7ee83b11fe21a9c76086590b7e17aa1d8c5bf0b763c5c0d985bf0b763f742e185b1000a0b6c10f836b080e0abc00584e0824316fc0d985b1000a0ec47d68a2702423edc10f84071b7a002c1b541218b7e0ec477c8a2703663eb400286a7024a07ec23482eb1d4601640c78981024236f47e5840708ff1fdc1e243b1876216fc30087748763180408e85bf036616c40028f0510763c3c35381fb1ce611443ad411d8b7e16ec08e8fc52002180478e411d857e04741d882b71dee275c80b8fc7063e0ca47e4824f04a606cc7d585b1000a215c0ea81cf1b760034107840710721a5c71a83eb0af20ab449980f508ed0ec615f87f913e10b562d98627094904762dd8fbd05ee3c52067c0f30b7e170c0d982d5057e3d3408e8f051d5e063c0018981001a37240f480cf0e410b5607985bf03660ec423f82d504e63aba23fc5bf036609cc78243b18b7e06cc1398f4c85ab01640c7800300b216fc0d985b1000a002c00682af04e60b447218dc9019e0832139c5b1000a0abc80b82d1063e082c127820f0c05099e106897507620a3445d420989361f0c1f5411d9e9a163c02c8eae81f7063c02c85b1000a09cc05480af05aa11fc22883eb07de0fc425d85e10bc6047431584f7000603ec006886283d316c40028209041a17cc3cc81e8819f09bc13b827b0152033c13380a50085231e12988708ff716c400284a309760fb41f783f108a21fec4ee48c18b6220ea45fc31f0f4922ee13d8042911f10dc1a3412b90f604aa0fdc5b1000a0fac2d8800507de10d40fd84308bfb043408880f30ee504162e181050586416c1e445f78bfa23242fb47bf886a1efc243825a9113086456f4725919a17da1d2c3ad074a09b417e4383857e215a0d8c38303610f9e079817f0e4a059c2cb858105b20eec1f34857843a002c0e9472581e61c922a8c5510ded205e28f8888809f1694027478584c61e1208ac46b02290e061c0895e8f6f101c3db451d80ba14721d7c5c3075d042607981088f23205c3ab44df8b76137a357c5b90d5d1d5e2a787908c67140431946ed8b961d5a34bc0150dd90d160058344875306541d4457b8d3615ec34b429d853a215a123c043048e08dc4b247ef800a1d92063c005019a031c3f7888f15050ece40683b2806300c41ea439981e610d42bb8399090e06c413f8250916f0b6c79e47ef800a1fbc5444031823e00c40f848b1887a227e02b809c91371bdc4194897891a11e4269c4d30105224e16d8e0c911f12641e345338a66132c2648fae91133b4416e8edc910312a4251483387120dec36c47a18dba15d436c42958a4a10d2040c2950f4100ae01580810232045c419487d8ae614842318082838b106450b890f047a22020e0c17b088211140e281c1086921ee17482e7008521e622f8a110f2513e600284f907d909ce02c827290ef125c5284871887a2a7a305c6250c1521b61e583c7091e0f8242fc0fd04d20f2a281c5030d09216e0318973093a0f1a42bc01b0b9e0822429c5c30f15211e0bf8088906f171c20285bb0bee140c4e648298f721cfa40cc46908c60f8439f854583320f2a116c24f0db61564470413187e227ba076c0c70a8a0322027c013082e0cec09880ed045a013a40bc5950b3a2b12276c4810a8213b240ac2bf0ca520362cb85a509b1202e02b8428900f119c00c840107d120162208082900714941f047678cfe2504816848f0ecd0496231812490030b343dd8935132e19ba3fdc88f1489192632486ca821305fc08447f7888a110423481990b9619b404147f58b6216d4337459b8b96166a3f8c40101051fbe247849d018d03661e480d9092e09a23f2c46508611f4e1f6898707d51f3e00d87658b761d923e6c6ab08611ee60d980068f6f005441c847307d51ece2aa8082801f082c0f18209001e0782140c01705011eb622f8a448a0b14141e5413b805e076c09d412185be04821bcc05301a202aa0dac20503690d3e1a783788f2315cc24680828f0b097c1bf80428eff141c35d476f85320eb41cf81e889f315e41f141718b760d2450b874902e213e42aa857909be020a3b4c5c30f6d1d9e13483bb0a4a10ca047c419142e023c3b8409f8952027a3b2c97b131a1014239475f8bce1e423a9c6a30bc5080643281e303ca0a7c02141ffa12e)))) (q (q (ReplayFast.packedGroup 6 0x19b601683c887130e241284661880a035a327c1bd04a118c62df876681e303b40788a83073e297a315c4451009189e218887d0865037606e83c28c4338dc3568e008c0714642f9c3470bd725e425245a7894625a4520458788c20f4a2b7c5fd03c915ae20380d6824712a40914225844a089c02144cd8ea6133439e42e5991e0b922a5c4110b760f1a290c35d010e1af43b9431386260c6408845158a6e25a4416427986de1404041403984f209fc01c8623049d13ee02c8dee89ef017402d8dea81cb010c103801101ca1a2a278c6fb0cb912ae10e897e890312042558d6900161a72240c4ab1ad2120434e82bf03a608742dd8e528957382401684ab09020bdc34e44e1805a001a26cc27b045d12fe016878689571dc471a44818b7e396a21dc45b203d10be016900e87f700b43b840498b4a165c024880c810b0214514435f86be06f21f6c31500710a2e33f846505150ef627d84d8861f0e7c187433b849a0af603180ca85731aac3ae41e98b9e1eda0d9c02d04a9047601680fd023a2504223867f0516169a08ec2bd0366047415c8f811c4607a477185c508323e1c6d5800902850ae615e83f1148214dc15c42bd8366047401683c909520af419d83bd1f0207a42e28f8706d23b8a1dec3b1105a0ae21d8c4c711b10da60c7899886773a3474885c506ea3a5a15ec02d079212a408e82bd0b8a0cec7c38a6f1dc50cee01683c909520014192846d10510c965198434857b03f40d9811d1f023b9c1f084c908da2c4421a85251f350ae677685c51dcd0a2e016902d128219fc106c36f0a0207ee236808283d33e042e48f70836703cc79785c50b923cd41828f28823b04743f786f082af0014175802d07d6166c0cc808303d610ba08ec7ef023a12a401689951b5e40b4712814b8012161208ec02d02960da43f7811c82971fbc5378ee6823b3e6484590ab1f350466002802d019f2064575402d805a170c06785bf1dd606cc771843f0b763b9c08c8005029623047708ee50d4e07ec228875b1ccd00b60d980cf0b8600b408e831d1ee104760d9802d0b86033c2df8f850b763e0408c87190ce63e242c78e8d13d22b7402c818f1efe07a41378a450152114406984350cfe10c46d585210a4a013c40240fb85b60b7c7bd402d823a033c2dd85c302ae00b40a586f1023a055c016814b019e16ec2e1813701f63e2c28c858f0f26198207dc0050b620bac09281fb0fee03ea0a5c119029618943fd864d0c9e12a42ee854b0c1500b600285b105d6033c08c85bf0b7616cc2c3862502420b44173820d0d7e129c25d83ef0c4200b2106c0cf023216ec2df85870c4a170c2d982b3063e08347d286c70ad61832106c50d0c4a1b7436f86e10df2182c30d8437083e10cc7c74157819e046408e85bf0b76170c2d985b1000a055c1068fa305be18c415988bf1f49083600285b10b8616ec0678119023a055c15c828a82af12ec26583ef10723e64228815704190ae6067811d023216ec2e185b1000a0b4416f820b1f32083c0a586250ff619342ef428b819e046408e85bb0b860cec7cc8ced19e2052c31287fb01e60af415c864d0c9e0acc25684ab1e6a18343058325094e177c2ee851505161204399433b94de219c32682ae823b047406785c3063a1d2a08ec0cf0b86047402e80590675047608e818f019e170c1d8411d819e170c08e83b187620cee19d86a707730c7474543b1800a230219dc0cf0b8613c208ec0cf0b8616c4002811d08a2117c1f781fb097617bc7b9411d812a033c2e180ab015e09d4001811d01a636a208cc0cf0b863ba419d8e930e82170c06780050d2206cc7c1856f01e61a4c4608f8d1dd216fc1fd81190d5a3e7a19dc0cf0b8603cc34981b31f06001435388c11f190c3e152868a860339ec02e8e9c85d7100c33641af897e06bc2c083ee82370c6418740fb8b1e04740cb827b04ee170c2df83fb0b7616c400281fb023210cc1dc887d02f2010c16c83a481eb095c43840cf8b7e06cc07a80f302360bac0678f65114e163c0cb811d04de368c522898108a207ec42140cf81f6033a106c20d0be616341cf82ee81f70bac08d80f50b7e163c0cb811d04de0c0478e8ec71bbe087407d430181ea065c137858f023a0bac08d85bf000a0c042d88a4508a20fac1f888c113ba08746e9430181ea065c13782eb159a07ea175c11b01ea03cc2df85bb03663f747af858f1d82047402c89811bb109ce26587b0823b0cec08e411b823603d208ec5b1000a101c41c83eb0af204720a5c5b1000a04ee15782d102430834105826f041e1d64522411d8d1e11dc1e2849301f303e43e0411b857e09ca08cc5b30b62001409281fb08d21fdc1758433078a100c1ec887d02f20e1409d8110819f03d42c780ce81eb0ec407a82150602048207ac0f302420afc08e81b301ea33ec79c8ef108fe0fb47d3805d0a320ef41a3845d094a0abc80b8455087612ac190811b0f6204640a543ed81ea06cc0798f3908fe38bc33f8451077b048408e83ed076103d61d88121023a03d41de81fb08a20fb63448a44877b0ef42d8800501e604841d883831b32101c1f584511e7620e425d84a311a2109a1dec121057e00043ff40f5876204742d8800501ea11fc70083bd1de6017410f8981080e361a1dec12503f611a4175833b088e361c1e28209843a01aa07ac121117a) (ReplayFast.packedGroup 6 0x3682334c661211612fc27246619e5e3d7c15f82af116e3b5a304c1010bc716fc304450b850a3cac79b895b0a15174e7b185898a2e142e22c83c3894a19ac21284a9000210dc1e183f10a1513966cb821903e212b616d8ece84d309a433444539ea20c9e2118ede83231d6479540358016000c0938057006a00cc2f085e30322221c2c443239e9a0bdc769421184ae23c20a9c5bb02020a142ec88c90342198446984a10e7212a456584e511c20afc80b84ad117a0c8c19382d302a613045108517013a1094000845303a6084c1088c0117fa1cca0a9c8bd057e16ec2e98cbf1b363d2c0a9895291c33d342648eda91a73db415f82af05b63b7a330c1710cc23db42dc8da691930a1408085d91e6e19843e1cf2b0f862b2a45fc3d510fb0fc4036484da022399240bc9ad0f011cf66c182f71b45126e1a687871b3d0406142810109363d147a18acb09963b4224dc1011e86126c79e82871e82213479c84c7102e1cf2426c101109a04041438f4109363cf41c18f28909b11cc6cc449b82023d0c142849b1e8a198434dc8831e71198639c84a91399126e79485bb21123d0415f8817055d040643e81011e6a126c4268f6089373dbc1428517093636942abc9ad142d126e40b81ec84bb12e412e410190fa0a140808661117e2324174869b09360d9c2ab8f4c89370d9c565849b1b4523461f88b12917f0a1446484a1117d23261b38f6c8cc30a1433088c911a2035c1f888d3042a07c42f1867b1595234e06b83f11e9214dc76b48d19ea2155c7b148c98b7e1edc17484d11b3d198633088c91596131c466c2e90942366a464c2e9100a369a460c3f101ad218e20380151625205604e89790e7112864318a168583131c1ea897d0941040643e81011e5e0b743a78d970aae3cac3db8839102a0b02080c2850202198441bc8831e55040679b895712aa252a050c0a1020220dc505487d90fa23041438f6b05ee3b72460c8c110fa0a1c1b384d11ebd11ce00a83eb9072101c1f584e108e5230643e88c113b23dac4648f4f0b72369450b84a9105a3b72464c1710b723692460c87d118227644648a1709520d9c1ba8f4c9193276445f48c182e2101406b88bf86ce0ba46d148bb887e22d63c38d9690fb0c1479a486389521ce2426c6011db920fe732900f1b05205625d873c901b39f48078d9a8ff70ffc76847b38f0e369234dc3671ebd134616e84ab842a07c2174c21314d10a1614284ab0d36170c17484d11e8e0a14255869b0b9a1da46ce87b304563d4c1fb85371da91ece14284ab0d3617343b48d9d09a23d1c2e189650416094c76a8017099239fc49c843700f6099470b44d1850a12ac34d85c309a20ba617483a88ea71fec84a469b9eb21a6c7a3809f09551a6e7ac84ab050a184c107822b1ea61a6c7ab875307e21cae395812c8d370a1425585c3127e184c1138605859a1eec06b905b0ff5134614284ab0c2608ac7a9801b0b9e04847aa44ab9e5a13447a9828509563d5c15f8383055e367416886051e8e3b54264853707e20fec036460590c63d52268c83f1e8e3b54416897d0a6d12ae142802f0955133634d857b07c720341de83e289573cb41428f5909a23d5c4268f530d463d542668f470f6612ac1688d9d002621f42d8820b041e205440f8605152521f67a385a71eb113367aa8f591e5a13447ab884d1ea60a142e7886305a2133439e821d097620e46ce4863850a006c2e78120909b3d642dd883f1e8e169e26385a689a33d642688f47098e16fc2d344d18b7e3d6479682850b9e07a46ce883f1ea608747aa90891eb618944ee86fb07e2134430d483f8f9e0a12275c45109d51b16362860c85c70cf420c85c510ee17ea023c2cd0f76035c02387fa850b3cec17185c30f163b520a9c6e3056220a43298323050a054a414c8990dc610dc4b786568d5f170c31f82cd09721abc40042e39e763cb41718f53042a10e476a42e385c6285c0b884a91e8e20b476a48058832035a171cf2d1e763b5417186011ea50b8e79d8f2d1b3a0b8c0d085b91ead1fe617082b085c73d643fc82e30b86027c7a3880513290b8e7968f591e760b8c3fc8f59142e05c425483751e8d1fe67ac8f3b1b3a1fe416e809f1e8e20a45078f5290532734402c4a914de3b523fdc4b90bfa21ba04fc375013e29023fccd9d1e5a3cec1098a691eb10b8e7a9821505c607c22dcc2bf0c510b8e1718ed4874716e41d14759883a1f0c49e8d97094612a442c83f10cda1d623e1c4c91d9d1ece263873c8ecf12fc4ca43b3882e0eca3accf2d0f56403c73c474b891a1eca310ce330c4238e23a0c2dd05b63c4238bc2db1b11054638b82bf05760542390ce8708b63d62098ca9f0262277234ac517080a1bbc1e343118d2a0c4434f4465874e0a0a0fdc46503f51406096886f0ed20e84280841a8d4f1b34353846908c60f641f083c48de300b41e346c78b520f1a355c4030e9200541e285b1107d1a9e3a485b1107112662e1879e8537126414d469d802a0fa234bc0930aee031c808435b826a1bd41ad90948a6b142436b45038a06104a0aac535088e19fc0aa84328d2706cc003469193ca27b421841c7838e0772344c7ef202113563cf844e8447049400c809308d6010411181150ae214ac33f85b1132a03c2269c4d509a5104e2e384050b761c921d9c413010505560aa83b30789)) (q (ReplayFast.packedGroup 6 0x85428f8739095219b44ca83f11b4a0d1401a451f8f26404474344d189a23d8c42e8ed6850300ec08080df1e5e3cdc79582810e9e217445d415382a63d3c2e78f4289233d242e58f6085033cac2e58f34807700ec06f82850502124421184af0b9a1fa424dc5b10b4d1246140803b01be126c79c85cd1e9e22bc16f84908937037c140803b0b96173c7a184af0a3e12462658a61063e08c2140c2850076037c1408491093611641e983f10de210dc53e84d98002181a24dc2150c0222bc2e58a690fd11246142803b020212447a484230e251246080803b0502037c2d885cb1ec20d346cf8995095229bc3894281807604041428f2f05023cac22c8f31148a216413783f1049a1bc423bc25305ab10dc54f428182023cbc06f85b50b62172c79a874f1b2e265420384a920361294251831f0a1a12ec12886df0f2e1a720e9c0571c3d00ee06f85b1050a0a0416a849108ee126c22c8193044216c40e985cd11863a1c01d896906e9126e79c88c31cfa016c4c087711b35124616a8281050a037c2d88477042a2b7c1a686070002203442c884914f911de140828502023d242118ed685ab0a141408f2b08463b3a140c28501be16c42e7828105aa404473d805b08be26042138b311b310b5614080df0b960b54268834d0f650b56140810109350a0606f85cf0b9604047978f291e6a1d3c45a4267895229ba118c5b50f49074e6cc900f1cf5064e1fb8858832310dc1f886f082a717342e58f388203037c14285c90b8a171c080869b1e85040614280df0b8a171c080815303223dbc250834d1b49064644185c50b8e3d3c4668f5082a7171c2e2828502a606442118edc832317142e3815311060a120a9c5b51e9e0b740f682b31b360c7c3d29023099639f4457900e820320dc79a40df820208c40e9801705aa054c0c8828501be004c14082670326114e3dc8220850316fc0c9822112ce1e4a0c9ce7d0846399206fc4d90d561c846b88e83008b0fdc3aa4017802e0a040c9827d061e1a2c2c6804501be039c46186f1147e19b216ac15303220b541424153832204040e98153050a114c23b83fb0f6d11de00d86ab0e423a246b88e83043a23444ee4453832204040e9815309220a12133cf511e923d3473e8f4b0f26405c312845f0d91074e0c8810104621f3c047828503a60b5426c84530686016c13341d3811e064c10782d5034211dc22983430002074c15f84231db511de6cd8f4d00160cfa16ac7c31e6d08c60c88101050a08c44468476846306441188101050a054c3d5837705aa1c84743437780360dda16ac72105a91eae79b8f3510aa3b3a3a8c8831cf91c8602d89810d2a369a355cf630d2a3a02248c95b0f2639e221dc7e9000d08c60c88285092208c421d82851e9e3dbc28b87aa89b3259c3c98e7c846304040c988cb04621e6417744918f9e040223bc43b1e9e3dbc0d68e868877220c41f8ed286ef101c41c84c30fa615e434786aa85ab3a243ac8e6482a7006c0c9858f04fa1edc0a942679ae2399400583fe83230404133864303b6152423b8191050e136400982850ea20afc16a837708b610ec42b85131b0510ee15f83770a263b5a1bbcf4910ae366a16ace81070635c2133c47703220a1c08082850ff623a4133801305aa10ec15f88571b4a275c6c14267850a0a1c474843b057e099c76e87211e9d099e1bb82af001a002c16882df1bfa099c24847fb91be023c2dd87fb1d0e369402d89808ff71fec2d38e7c8ff7016c40f443b9ed63d3421d8e848ea3210c3fd42d585aa3d8223bc101112a11da26cc4e1105d04ee00d813a88ef04040c882870f1e11dc00d82851192221c15f84d910ae0fac6d244d9857e006c3568377055e003400582d11bfa360c3a8905f051a1362464c01b1d02138402d87b70006002c6cf48b785be0aba443c84308e61fea248c7c7000d11de00d80a1134a2634248857908ed06460808285110e190c0ed8f2f03222256417802d1215221e4438f2f1e6a0a1c79986ad1d9d221e1428f350202237c73c87cf08763caa282c5bf09721412431c4a90b7e2252426c4a90ca920fe4b38a7e903f000c00585a71b351fee4c08da28e431c8428947ab850a3a1c39088e68eb3145c53f44eb8cd613ac56546958a2e1e4a330c25300f5176615f837685ab3d7c4eb8ed682a70c3c2c64101850a04040a98f2905aa3d142ec86951e821984000805b1cf61d643fd8f388eb33cf4808802d0f6e0e0c6cc46619e8a19847a288631302366234acf3d0a2e16fc31f8f3f094a12a41e483cb0cd30fc421b876c8cc30d0c79c45d99e8a176479c860988463b422ecc7ef0c1213962dd86948687116433542d582a63ca4080828509ca422c143802d1e82176479c82bf202e0e0c18f8d9905aa403c73d8343093e1eaa2ecc2871e82422c01682bf0bb1182602d90111cf5176642b87871b3113960a98f3d0bb204020a9c153050a182427286610cd2064239ec00d03b119a633082150c023b6c2d5d017103e0c7c12985ab03dd1396334860902a60a1427286610e7a218c3008ede8e7b0d3439e44e5850a054c30486690cc23cdc43184e48cd3182408082850cd221340c8908b005a1d64300834d064620fc22c875a8eb308543ac8adf201e3a0a426c60902a61982334c10102a618243308669211600b410a860115be21323accf650706) (q (ReplayFast.packedGroup 6 0x1a32206ce6d09920b6c1f984ab1d690fce4408a1686bf16ac1af42ad84220554000804b055a14641b987870a163aba1b9c5bf09721bbc1e5435f885210ac252847d08ae150427683d5097a2282156c7871d51087e2038015043e223c2b6421193d208440258851055a3c4432181db1e16019c78642e38b760b8a1aec00b001a357c17b8d6a86af223c19e43238aa21b6214ac2dd07e908460aa89e90422012c14a87771fa10a5600582750f0e2c2c6e74211809627a400585bb0f6a08440b889cd1baa12a45378d8a842321447eb415580962b741b58151863a39b20a7c46104ea187a0a6c5cb0f6d052621e83468187017402c873a814f0fdc3254087801203441fb8219006501be29587450c76021c026404b80de012c3a2863b0a56029c043c3351172057c061808702d1029e0f38745089214ac19a88b9014613d414140938e8a1c34043815e8097029c037804b088e19fc22880930292054425982ec8293012c037809303ce0f3433f8447086605343dc801d08a2407c0a4414d829e25020a4c3cd02aa133c0dc8287088e10cc292867f08a20dcc1d989410b66126c2898edc812706e4143814901260c8a0a4c67f08a2133c1118f491cfa1d6c7a5406f809a01bc053c04b095a0c2203ac6a10d3101ce26482db014d01be026804b00e6012c0378075001a0524807842f0422053412b8305052a422c07e84ff0c0e3b5a14ac9211ec1084650b833d0aaa12cc0fd817d852a18aa0a4c04b0292190c0ed834d1b3e18046c1414d9eba180476c4149869a0c146d2407580de024c0258e15001a3d2c769825705b6248445e82af1e923d3415a85bb13b2190406b84b90bce19ba037c04d00de012c039c3051c3e190c0ed8e190c0237f2037c04d001a012c182855d00a63a1c32181db0c0e3a02026c745088a14ac45c815f01460d7c037404b809608442f7804d00e610346ff4073809a189c0048073063a3612039c04d0bde01d4321804b201e047431384ef01fa13fc7748c83190e076c31a842f00020254312830900e60b5c0a68149117d053618f82ab049e193c1ab835d1291052625e84c1029a05242868511086a05f422883f307a501d631380090bde01340258305079a36c477690c9201e10bc49c844109fd01ce03a8073153d189e18e804d0b0a37fa2f7c04b009a024c28fc31d1dc5012e025851f009a174e2f88e668a3f174c025804d055a190c0ed851e8ba7012c02682ad060a3bb22c6c251049e0a5c141839b0c9d147e77380671dd1012e025804d0446133c33f84511d1a3e0c3ad8f808097147c02681e70b1a0b6c0f9826f04ea0ed47468ded026600240258d728b1b01340f38ee3024a0a04030813300960f84550866500123612025c40302e20054025451f809a140e001805500b237b227fc5130a6e11441f88435100619b2248c3f10ed909662638360823b0474277415182a210c421a852504b1054623681fb04b20dca026c151009a1244223867f0fca114423683e105d912460a8804d079a079c223867f08660dcc292886d0f72124400e449b8866149423c85a509260c44046837f0da609848154491888e147a23fc2db07eb07c40e582ae82a311fc0268491093613fc30082151c12309c4ee8625061207bc1fa82d705a609bc13885df02a21fe227fc31d1c0d126e53482dd0b4e085445e8682892316ec2d387b511260c22206c2db09921cd21a4c87d13b90ab6264818f0bdd019e230875a809b019c026822384460ab2026c067012601340338133850204ca026c067009a0d24006800b1aba12cc13a89cd140e07ba1a4c24315ba000c02a86071be9090e2d28502809b019c049806705020134099c62b0c4d013603381e7002a169420680610692012e025804d02661dbc1214349881a00541a484ff0095088e223840309660f12089c5bb139a206408940938126149423588310032088c0cc83e880cf1244033800b09360a1c6e482f71b11126e2488067001a126c22384330a4a0dcc28fc3b309a328dc1e2449b850e0f0e72182f71c05019e24d80670423083401684470cfe001c1b987e508da03040fd83e104a20f1418f8509123e0ac2106c4470cfe40b44a087e50419019e24d83c300ce10bc303821080cf0f0c248908b2112134417b83671c8a019c7f2449b89220a1c24d800300b2142e17b8e6a89b3111c2d48940842338fc7ed82111b8913462c28e4289372b7475743c38936133c22385bb0785133e223867f086616ec0a783c68937133c24889d90006015472183671c8912460dc8491001a0c7470143c38fca0f0a248c1b9000601541a686071ac638fc50b85c5095239145378e0280cf019c10a8f00878710cc1b983c70a4a105404141b9837216c4420902d0cfe03f410643278516403a0dcc5b11082111c2d440e581ca081c0dc428188d20a52080c21315bd00d601d80df0b620a1401a845902020a0428b83c285033d142e6849b1edd040601a82850076040406f85b10502174c19384d906850d1602b842a8503037c01a83cd007616c42854035850a00ec08080df006a054c33a82811ea2259c2e888ab0f260c7c12d87508503037c01a81530076173c3548a7f1da100d6142803b0202037c14080350cea172c2488f5112ce08541a28739095219b41f889dd1e950d163c9834d101900d60f385b10ba213447b784910a2e) (ReplayFast.packedGroup 6 0x39a225fc0d70c8911be02e83e98eba00d21bcc05706f213fc215421f81e600d2091c2df0996048c2514049843e00543ae80e70b86101c46e812d0aaa00543cf8293089e1a3c02483e888cf016c14ac2950005087e10f86d100690ebe103825086ef117c335421f880e005410f900f08ce19b210fc0150a42087c1bb8407097e0f24254846f043e0ddc25f8407079212a432a8407079212a43db85b50e92005425184a5097614341f4868f0afe1b7c18f833320360ac47c882b50e220eba32ac14308df129428d8ebd10a23ffa233c4a9094612ec1f4880708de0f821bbc21f026e0ddc073900f005a05340f484671ee50dde00a83770a4313840a64377843e0ddc2338f73080e23742548fb914de3bca233c1711f663ee4203801509c20f2425485210ad63eda1bbc5cf06ed039e2e1840711ba04b42aa80150f3e113c149846701cd193e2e5883a81db10f440540e781ce03b20e9c05d03a518ee16f82af0fce219a242ca9f1c65119618f824f04a20fb6129826f0c4a1974242860c86f700641f642f5801207620ccc24d049e0dec23282f48237046c82c417384ae2a7a09fc13f02e611a40cc44c387063eda231cfbb0ad23eda204c4630812130a31ac19715d609bc22887368c4f1dfc2fc45ef8cb23b922f3cee502863bca2edc5db001600346ae45db9ae600246f645ab9b0e0024700458d9b82002471d45799cea37a413282dd0de515b60f1899103c9156616189248a83015c6f6453d856a2132180c41d0601148615f865480d7184c395820f00d511ce2e784728a17049c73444ed8d7617da180c05b0601048600d8120861f03cc276429985320c3a0abc5cb02ad031e01680c689f315e444b44f7805a13e21b8c2ff06e1110e18c84428143171c05044ad808e1aba244c0f30911037622080dc86b715641ad449b87f61b52023c047126911fe02b84f688af03cc41542eb8b960baa0a1c1c90285103602d887887eb170440043f38b62217a06cc5bb01b10fb623389928747050c02583a3063a3b921d1c04b01e60da401d40f9805a03e44ca4357858e19f20e8c75d0075050e0e8804b074607441b48142855b01740cdc02d02a1059628c8151894a25e4214414383a205940a8804b033609cc025815102ca07440cd82db0956012c0a8816503a2066c0168fd101e611f401d8ff30996050c251800b095226546e7419b9e161bfc10a81370c0e00340058d8b1c0a0a34072812f03360fc44ee8f0c84e7132429b82ad094507460e8835707e60854139800107d90fce0a8900f02ca0fcc005840c87e70d341ab81d102a2403c0b283ff1b190d5e0a8900f06ae002c00380190e2e0fd21abc35704e607421abc15102ca403c003801906ad07460a8900f0096074410a845700160fca22bc60703a3115c0a8900f02ca012c6e7800b1e160b6c29b88c103a1115e025815102ca115c00380190c023bfa22bd0111fa1103623f8d8c87e710e46c543ed80961a340f7851904bb09bc12e4273809609ca1abc34d1b8909ce001874700ba00ea12ec8b90075059612e8165009609cc1ab853d07450d5e13983ed02ca00b43da825d00960e8c005845706ae364a139c3ed04ba059402583f30746002c01687b50fde0d5c1398dca87e70fb412e816500960e8c00587ef06ae36221f6c16500960e8c1b5825c8323116453e819107a50ab61f8849a84bb0594025825d005a1ed41f68ffb057e1fbc156840d0c5213241f98dd487db00b43f785a71faa0afc3148dc3142e12a45378efe84bb0594016804b04ba27643da88050a8229541ba82b509521fd42f3866c874703cc01d425d900a09720b2c151095a0cd445c83a302ca16ec00387b5017a20ac0b6850d08b2108c44183451c1905960b28151095a403c45c826f0d12254c1f683671b910e8e25688b904de012c2dd87b50e8207ca12ec6410746142a0b2c4ad02be22e40a88335000e097405e852102c9154622c861e8a2323041e944ad809600ec0a88511001612b42dd855108ae403c3da84231b251546344800b06ae362413983ec895b144402581510b76002c256900f0f6a169c6ea4511809600ec1b5804b02a2144418e85bb201e1ed478882dd03a31bcc12988bd03a2084c6e94511863a14422a0c34d1ba9144632081db1e22403c16e86f304a607441098d8a8a170d346e144ada022403c6e141518096054401d80f309590fb62dd87b51b950e1e391882b0a1614341c384a507da12a4244450b966628dc39144ff831a176a276c33511721c8c4158529072112b602581510076079c19a88b902be163414b8283070e20aa1afc335117224ec0af4155866a22e40af842b052e14344964151809605540a8836906bd11f6016877886d300b4301435f86be09d432c8b0b1e150d7e75a8215087239b20a8c15500960d7c1b4815108ae14f423e449b895219b223ec02d0f6a39d20a8c15106d327a41b4440d9e1e0d9c7884369805a09d432c87610f6a3c421afc15500960d7c1b4836b0fde002c1ab8d7686d3055402589e906bf00141af87651d510d7e01680050eca3bfc1b482ad8f6a3f5a04cc50d013108461d3870f0315055610881550016000402582ad1af22fd45f88519081a35dc22b8d810c86076c245835e88af131c3d8440d8016103424584391add10364478a0c855b08440aa800100960ab420684498a32))))) (q (q (q (ReplayFast.packedGroup 6 0x15240f388c304b613740a9806f06d23f5a26ec01704fa22e42a484dd007609cc1b48f1089bb01bc00b425b9186005c13e825b063e22e426e806f00760acc16f84ef86d23bfa26ec58f0b4d135e016827302ca3c4225ac2731b1511be45489d7114d057621b89d0802f1e3c461801702ba087a00bc01702ba230c77f80f310d629fc2a48fd6843f03cc1b48034802f087c46184b50a360ab410f84b508de057400b84c91621005e19481370afe405c7888f0f0b9a005a25ac15d043e1644789854904b623ac7ff421f82ba087c461446f82ba230c04d80f31dc621ac53f85491f0d11ae26384c91c190576461828b02b910fe04d8f8714c23b8a148c32905660a44367443b8c4e17ea1fec5bb0b9211bc1f9c5a50d66105439243dd803211ac08a869301e10a9e00d85cf1d1e3a440cb8aeb04de2b34749429d8036173c153829c822b10bc08a43cf8b9e101c27b877087730f7426843b58036173c74c8f931b661a4c0cb8aeb1c5a0d2e13784510fd50bc62198435086e111c2288e2300a601ec1a584d685bb404401683c91542249c37687f0822b101c4ca8125022909fe20e836b006908b61d38198836b112c25a41b180b6150200bc1a1002d02ae2b280aa823b00d4286835e819317140a7409b85ba026c13980c881f71c2c11640c9887e1644772409b85ba00b404d80c9009620bc1398ee0819309cc774802d01921b1c21b809b036200b431f811d0c4a03ea064c5f101363ba406481b1887e3bbc3398eea819300b431f84ef023a1894064843701f7182c54f8253049a093c137831f0c3a3bbc3618816819310c423683f28137026c064806f01f60ee2037c28b00dd0326025802d0b4e3dea037c06f000a09f412d824d076a196c06280c9066609b4236876f036206d204dc3b9013603ee452802d0b4e3a5a04dc3cd07721374145815d05e203ec26482b3063e0944137827f03e61c247bd809b1ef906660cc81bd04da09441cf8336877300b42d38eec82bb001413e825b076a03141fe815d06fa168216ec43b05ba143c1dc86830a250ee61dc804b079e229474543cf8caa1dc4281851287730f3c289846107710f3e017851308a2118421884351d323a5421b850d079e3a4a21dc2dd0be2144c22c900f1b5a00c44618f728063132416d8030873717142fd42dd85ba143c21d85e70d06190c0ed8e671dce0e6c770875b1dd10e6e32181db1dce3b940c987711b090a5e0af88b9052e0a0c1cd86bc8bcf10ec32181db0a92403c2f38ee70326361221dc43b1dde399c0d68ee48b5b145c2f584248aa3145c1a2443b9dca403c6c28eef0a2e230c7708ee903263b9c2dd85c503423bac407831f040615421ebc59d0b2a14b216ec50f05ba012c1eb864303b6012c7708ee70ee236141fb843a8a071144230867f1cf2176c28143d78a923b8216ec50f0b5a0b747338ee108c209d477480671dce16ec2e2861e874f0e6c1d382830cb50f3e407886911310b762d6900f1dde361477083cf1d9e0b7433243cf9dde16b4770900f1b0a0f3c1eb84bb0c96143429387af05ba3bac3298ee88cdb0c3434c46538dc6203c18482ab05a201d603a865285bb0684773821907ee0b72325ceef086610d44428ee9086e11141aa846d03f61ebc1348eeb0dc60c2430582d11dce1acc34c42698b7e18fc3588268879f403c6c28451086a13fc2868ee9094e12941e784a90d0a192c77345ad805e16b47678eef0ccb3bac3398ee88b5b19942308771005e3bbc6c28eeb11b212ec336850d0a4e1ebc2d6831f0c2916b63b88d850a921734128826f04ee09ec1c88181008621ec34f86990fd616cc18d86b70d6a37fc10584ff0b5a2502336c433088e0bd46ff46658a92399a287c50f0cca19b428984590d06230c1828f728d0711642308e8e8cdb108c7c846658a1e199407d82b3063e094413781f304b23dea332c8c304b2132446c8e968a1f143c77688831dc91956049804c8c9f10cc0c3c0b50ae6061c298457f8a360ca445545559d16014c710450f84b23bb2237c9df0b9211bc32244ff886210d4293862a815f2444057437384a60dca25fc3290a361852245c5bf07921d7c3fa446f8b7e169420a86b90e4902de05b8467888e0ae433f443b8b0e399a1b9c43711310b764ee8ee8852b006c05d841d07d2006c32740bb852a101405d8143097e025a14ac0bb083a012414a82dd00320dcc4c0805b1d86180473a43739bb618046c942dd852a02ec16e805d06e61d747b0437389560b6c21d42dd9302050c20e8049023e379a14ac0bb083a012416e8467052a0064255848b0f2a39ba14ac41d08de0a5405dc0bb083a01241b98dbf001613fc00c81271d490c0625d830089ff1d9427f80bb06e63f04005841d07063f2c09385bf09723a941e58019086e1d741a3803486e710741b944ff817610740248dbf06e7006c2e7850e860311444c440bb86e6006400d80bb001613fc1b98019003602ec00580030f960c3c180450f90760fa21b9c41d08de143a05dc41d009202ec00d80191aea361c02d855513ae37046de851706e5155626589d71b7a19042df8521897218ea05dc41d08de02ea287c41d0eba00d428c883b0b62054208fc5170cd6054422885b10a4102ee20e8049000e00b40a885190a1e1f1c16f84cb13ae29bc15780bb023d148658483ee89ff049c7538ea50eb2) (ReplayFast.packedGroup 6 0x1a4c1da895b02a101c623980a9004601c40d884ea80e3006c3ae80a9004601c47478035104a3b92038c01b0b9e065c575826f08a2034403887371d2e0264153407180e2384428d83290f3637fa068cd731b2e146c194879b1b0902a601180271d3238b46d9801b00e23e4c4f483e880f3143406887eb0152107c0c6807902de05a2067c48912462cca011c023004e033c09c877101e6048473e41759666122418a908282bb12e406b8b3306ae122209cc0270046033c7598d77001639ac42a8eb1005e162c75741219d66146c19488ab1d6200bc80b8eae819f009c01180cf024204e400987930eba21aa09dc9e9006904e67ec80130eba00d4435881b1dfd04860138023019e048434a8023019e04e46e1898100b200d409d82b5057e2ccc25c8fd4827704ec12682770acd04ee07982b1063e0e1c12841399b8638f4091c053130104866e6800b024e3f62067c027019e03d6223867f015e1dc415c84470cfe02bc3b8864f000d033e067808f0046048403780cf0246068472280f510aa380a091c0cf0046000c02c8e150046390c01389df0c8a0afc01381d50e020b9c35a85bb0d8e11141fe84ff09be13e409c86988243008c03781d881eb008c013873d1c8d033e01180cf01ea01bc0ec8e3f07062b74721885711c616fc25c80d7056a0374086811b8a12106a067c0270046033c009873d000e238c194851b0f36380a07ac06f03b2358a067ce471fc2033c6e687711fce00b412b82d50d8d033e0328fe680bf049441c84d3088a1a9a011c02700be008c024801b0b9e0a5475e8d790016176475c85bf09721d7406f83290a361e04455863f1d75008e011801b0eca173c092801b0d26007c0cb8aeb04de09ec13b845108d2033c31a80f505d61fdc08d808308660dbc2918553074a010c1df811081eb3b245228ec2819f3b145228eca8047006c2e780cf081216ec20289a5131a16dc392846907fa008a067c1250036173c0cb8aeb04de11441e78d7b148a35f204cc5cf00362bac234819704ee09ec204840b02ea046c0418189008501c62e7801b019d017e00d876500be01c40248099052a3742038c05f004e01c404cc00b0036000c02c83e880e3012400d85cf052a375c6e7812105a2228c1f4405f80361d9401385cf0036017c1f5801b0d2601c4006800b1ad101c604c8070819f065c1a58aea8133173c00d8693032e2bac13784510fd6120440c40718036173c0cb8aeb04de11446f187371bc217640178dde80bf006c2e783eb00e20034005805e80e301c4001805900361a4c2e7819715d609bc2288a450eba386202fc01b0d26173c6b3813b01320afc02f407180a6260403880998b7e006c2e780ce80e3006c2e785d900bf006c2e78dd900e2065a019c0d10065009e04c802d00be03d4746882f1f0e1c647718903004d03d63f785cf005a20bc84480f51d2e3a5474886ad1ccd03d601685cf211220bc05587ef000a1d7401a89e91f223e3c7c586ad1dc902be01684d88157173c0168125071611a427b82790a89017e04c805f015602bc0028403011e02bc055802d105e048c07a81cb03a205741ca41d186d211ba0e5cfd71fa63f4445b84cb03960d22091c00515ba074207ac4ef115d017e04c80af0156143c02f800b0246370a02fc50f01ea017c18b450f800a100e754836903a10c5e0938540824727a446740f581ea3f4c7208ead1b8e117c4f4825d0fd503d600280f50b92276420180050bb2048a07ac7ff057e0c5c7548df101ea3aaa18bc02d024605742878637024e38f2091c1271fa902be055802d105e1b1c21b8447009a02bc0478123062e159429a4317801a38fc72084b901ae182c37083168acb07647228e151116380a091c08f005a20bc2b2858f0b16048a2c7c00d1c8a390c4eb8e028acb3f8c7f289d71e05048e72181731fb902be01686c7088e013421b80ab00de02bc331850f024614d66f88ead02e63aaa091cadd0245143e6e38d6302e63712057c02d0d8e111c02684370156001405785c90a1e35dc75783831d55143e037800309bb014c02c8e14815f01bc05784038bb23aba057c04d015e366c091ce150c6e3d2a057c05900de000a055c02d105e02ec2e79089015602bc75d8eb913ae39b2057c5cf015600b40f49089105e02ec002875d007602bc0058adc815f37546e989d71b1502ae002812515d604cc20184f68133026448580ab1d1a3dfc4f4803511720cd413780ae8157242c74686550ee23cac6d580591dc6063c001800901a602ac71140af80b61e4c22f850d015d026648584dd0ee214d404c8df11d5e0c3c2df86311cfa180c75440998ee2048c32a809901fa390a04cc6310cfe111c7a68f0508a2026421941238a1e048c187855d93d200ea091ce031c86048c0178e448a6b0afc29a8df11aee0c3c0058e7d0006017475484cf10ae3aaa29ac0070a6a19542ae80590006002c0378d890cfe111c0c78433016a1434375455d857e38546cd84cf10ae3d2229ac5350a8338f46e1830f00162b7401d453580b6000c005806f061e00ec28c825a89bb242c281800d09ba000a07ec2870b7e12e406b866301fa1b1c20d84450a69143e77f8fd5024600bc7eb44dd80a6015426e8ea88a07015c2ae44dd8caa39f212dc7931aed005e3c7801682a700340058d6480df00340058d62802f005c13e88e91172)) (q (ReplayFast.packedGroup 6 0x39a019c009006504ee2ca8268827304940ab40af851602ba05dc1c9017504a61668752824707e400d40138392004a056c23b0ab1005e00b801a811f20e41f3407781e60e1a027c46d0d2d012e64582e4807700ec027803b00363a2c02583051d2d012e01d801b1d1601dc02586430b961c9c74880491ae623ec7334077813600ec746807700763a640698e8f0076138c21b851d013a39e405281b080ef00ec04780770ba63a3a047c03b00ee3a3c01d8e991d1a3a540898e931d221b8c1834077807601dc74684231ccd01de01d8e9900ee01740d88e79011e1ce425480ce80ef00ec74a8517003600ec7458c5b18ae10ac04e845108ba115421b86cd141a35cc748838f141e0864138861706da186431e85df0d9e252c1fc82ff06821b94399403b8136006c01d8f7100ee048c7b980ad1e520164140812504460f847108767000600246d441238136107401d801b1ee201246d4813b003600ec03b815f061e094c710807b087a3dda03bc09b003600ec7b8807702463dcc069c5bf09c612e455080d280ef006c01d809b1ee23df40918f731ef2044c7bb8f750dc61894068860b0c1a38842aa80770005048e00d803b0d2a3df2056c30f015903de1d1800681a7006c1d38819088e13fc0cc40a582ba1d7201dc09b0076029204cc0f302a900ee04c803b009601247728dad00960b6c0698a0f1f15034e02585bb0f6a27341338f9080770264025803b0aba02b600d82968077016c04c804b061e00ec28c85e88153134c4c44099813202a402d80f704ea117c0908db31dde000c06980ac8243107402440f78d2a02a207ac45f0689026604d80990151034634984470cfe0ee421940a98bde02a4089830905b6034433f84511dd21d6c77340d1824a018406880df802a101c3e08007005a0c0a068cdff05ea3612054c09b014b1964771408f865a16ba046c441088a01c61f086850105013e04d8e8c809b1a54786402780b2218200dc01b0136004e0278027009a006c00980010322001a027c04f009a009c00d80a9001a37cc009800d00e1013e046804f004e006c0098453011e0f3423a80130552001c1398f131e163c3437f84610c4a04dc28d812917450236013804f009a0004009801b000e00b441783e9005a169c26b404f811a013c0268027003600bc00980f50f721b1c21b808f000e0294139800d120a381c2c182bf039a2a7c72d40a581ea00341398e0e811b013c026801b01ea003423588d8809f009c00d80130f7220bc00380af0d8e11042228061011a013c05285b50c56149405183d1142a1b7c25c832f091608bc07b40c38992131c788408d8026001c057844100c2111402780a50c5614941e880a301f60eac1778249065e0774105404d804e0134425827e809b013404680270036030c054c0a900260342061c08d01be00d4061800281bf009c00d808f00261ee4363843701be000c02a807081bf3a046f581731d0502a60578770811b0234026c84b004f006c0548027001601342ed84670241013600d804d004e02a406f845b000210ac21382210a1a10dc016817f02d6165c16c40df801600342118d5e809b006c0548027009a002c0b4800b001a03d406f404d809a0c3c0a940278036009c09184590a21048e01380a90246006c01780d707e212e4079864702720f4c22884ff0a12043415a82c70e02075209ccd7902723aea0a3c3b11e21048e00d802708c21442013c01b028e048c2c5802682d322946c541478b16006c0918127114a3c3a09cca410b4e0fdc39841238246006c2c585f11ce5048e2c5801b015204e409184670be2382a09cc1390b1635fa09cc4670006014c2c58d6a809b1d14223804c81fb02bc00340a9803602a400580fd0bb635bc29f81219af2108c6b740fd8036048401a80a900160004230813901fa035c28283f10a6e362a09cc461202e0c7c101840d076e362a090c0a90036002c00688a51abe111c2c3843307e2134207ec8a51b2102a600d808d015200d42f88e648153023400d80a9028e03f40908138828f164473641218f3a035a07ec00300ba39b42649017028e129a054c08d0152001400d83cd01fa000c02a85f11bd235bc73984cf070639ba07ec0d7097216fc2d4902d088a03f41d2867d0dad023600d846115ba00d428883cd00060484223867f086615cc23c848f09260f1404684a904a6075415f882d1db504e61b58eb88243014c4528dfc8153006c0548121006a048400580010f72001c0b284b48243001c005800d015e037e2f88d5e8153006c05480350006037c00382731cc9037e0298007015e09cc6fe40a98036000c054805900ba034600382731cd902a600d800300aa0164038c007015e09cc6f440279d720ffc739402388c21faa00dc01b109601c200dc02300363cac0138f8906523e0c21f8673005e3e12038c0230036009c74680711efe026634a8f8880e3008c00d8dab004e01c4795875d000a3b8c7468f8905e203d4286852714fe3e1c0178f850c2a0c7c1278251037a0e440c040719d1a3e244128ee28037006c03880990d26012204cc01b0eba008c054802712b6173c06f801b01323a3c02e819b000d02660548023004e04a44ad85cf01be026400d81af0eca0a7402c84eb1dca3e347c5818f0c4a27f2054c01b0d2601c204cc023004e3a64038801b000e1d7401687c500b2) (q (ReplayFast.packedGroup 6 0x4261988109025e010a0d7d00705ee3c6a0d2cdd905ee36320c4cfff05d2375a0b5c0751179055e7f585b91b99054e3018034829f1bb400c85cb05d60dec041411f857e24ba078c0f11fa5045628a8e0881f30234096886f08220f82078c5151e1903b63c58f20814f170c0534031802a00ec018804f01363e0a018c01500623e3477484231f0500c6018803b002a00643ae80351dd20ca455f4031802a3e82011c0190eb900560f38015004602e401880ed02f606dc21b825301e2226418e81bc81e30c7454f8f1a814f029c84b40ed83ce02e401885c3015a05ec0db8865011a097c02180ed040e11b40d5818f057903b60f380b9006206dc129817b086e079c05c80f111320c7473940b9808e05ac09440a7888615b2018c03101f204542e180b901da053c28a8f0b1e1e19cc37f900f014e362a076c0b9023e403c07985170b8617cc3c580ed0ee9047e28b85c3094a12a443788dd092a106c2ce84d48173170c00c90110eba047c142851b094a12a443788dd086e0fc43c580b91e15047e3ae85c30a2e047c3c585f30ee9047e2e186e310a619cc08f85ad1dae1084305411582ae170c3c581af01e6403c808815281f303c407c85c3102a015c08a878b1ce5045628b85c310a6292c03a8578806304540d881890062063e11e8419002207fa018c0ad031e053c01882850a3619cc4948f0e8063027c0d28f0f0062374a0d2c0f30b862194103885314963c4403a850d038a0ac415a8201034a07720e2c31f0556071412540ed8a2e170c07688530ce61e7c6fe418f8b8621940568207031e170c2c4418f8a2e063c78282db11621dac721418f81da203c429831f12ba380a0c4c1150362079c01f801d0eba06240c780f88363170c3978689139a283425484b3020e0a4c3a581b0839b015c272418f8b86063c458879f1bf1063e28b85c30be60b0452580751d0d062675786731cf901d616886e3101e129c36582ab09761be403a4115831e170c078818902ae04540d78273201e170c3cf8198835f180c76f41158b8603cc08a900f033314546ca88c51c1d063e34480f082a7170c0c485151e2636540c98f1a829f214c77f411581e6403c056817f20c60ad41648247034a1e9c22b40f990a639b2078c8531ced008e011809b0a3d008e01d80190d121d74027803512b6404402480f90972035c2718023055a3e2c6d68741141d008e24a8049006a00ec00c85cb0dda0b7431f80f107b2008c2e5829081f30da47c786731f25013e00c9011022a1a4c07c802d009d03e600c875d02a5008e01d801910763e4a00ac1e7012a00ec2e18023029e005407c804702e719142e885b681f3079c09480f902f606dc21b844704a6170c0b98899031b09c45268de51fd2021c73041738b8607445268de71cc6021c7f640f981f2170c0c8879f04ce08bc5268dd5010e393a07cc18d035d00560a78023012a00ec0b9801500921e1c3498125036e131407c417383ce04a40b9817b036e10dc223825304ee06dc129817b088e10dc0ea417383ce04a40b98199039a3ffc7fa874f1bad05ce2e1819102e621444448de682e7293480441298f7624d4094829f0e99053e01180950076053c0c7817303ce12b42e1886504d208d438d804304f205ec0e0879906fe082c34c85950d7d09e613c8067039a3f5213cc1cd1fe109a6134817b036e10dc223825304ef226454f8e5500f63762138ce5505ea3762134c1cd0331099e71e82f51b8508be6e782f51c91088e105812d079612dc1d9420b888a11041d984f2831f079c25681730b8621940c7817b036e070421b844704a6097c0ea871b0f0a010c3cc86990f521afa0eaca9f03a3377403d8e58831f3f640338ff482e706440c6414f812a00ec011814f02e6063c0f384ad0b8605343c5819902f606dc21b8253037b2a7c78b41999fe222246e9418f83a212642e1814d0b861e2c6c582f51c0905ce24c85c3029a214c56f817303b200246ca41739ada086472c414f812a00ec0c885c3029a016c42980030b86063a011c095007605ac01f802302e6053c0de817b036e10dc2238253033222640ea827510a2118473087eb1bc906660b58173012a053c0de81b704a605ec2238437007e066404f8de700f6398a0dec1af039a3fec04f8fd4835f3ffc04f8fd8829f05ac05689cd141a053c25984410d76104a0b9c19102e5053e01f816b0b86273450680a1096e125c083844e8047025401d814f035e06f404a803b02d6025401d85c3007e07343cf802302f606dc21b825304ea075403984611c161fac6c841f98a4e0776198816c83ab390c03d8dc880473f546e98e4d04ea008a0e8c17b06e606da0e6c5c315be083c0e5c1e303c20ad40e2c253105106f604a803f0b8610144e68a0d015212a408382930e7e06c644e8988820f1ca48198265046e041c04841af8322053a0cdc25104be0cc4021419180b6170c40a414f82e606440cc85c50b86053a0ccc095007e3f646e6817b036e10dc223825300f6391a0c8c095007e170c50680a9086e3c4c6eb82db0ed613a43308e50807f0cf401f80850389063e6ca80090e3d05ce02d8173031b170c11081898f163c220b9c5c3141a10dc202806d0602109a0b5c4b901ae24d427182cd02d317d41ad828882af214c78940a9939a12dc0928819015105562e283f282a704941ee40e7822a) (ReplayFast.packedGroup 6 0x403c07980e7009a03b40788517018617cc3a140c38a2e030a026d00f01e6039c2e188650e3608d4021817b03821e641bf820b0b2a02ba01ec0110062170c43281c9002a02b40378043007a063c34485c301e201346e38f0305b61dac4628e40809b01342118f20809b170c05a879f0099030e28a85f31db102d602b8342809b108c704403d8b8621940568207031e05ec0db80f900c611b40d580ca806300c400881c9002a00f42e1804d016a3adc7638ecb1afa3afc2d6851704320e3c25286170c3219242ef40b5809a00c400881c9002a00f40468191200a22246f1408d9ba222247f7404d806200440e480150b8601240268eb71d5a3b2c1c985ac809b012400881c9002a170c02682210d2a3f9a026c011039200542e18fd31ff214540264073813e3fda01ec011007e00c42e181c9002a00f43948107041e273446e83f100e62b7c75640738b0e216475b403d806200442e18865015a01bc021803f0392005401e80f3066201cc04680b51ff2378c765845f06f102d605a8eb7039a3ab205ac053016a139432c8f0c816b3f4c28b80f4811b392c6fb8e5f1c8201d602d84e480e700440e4801500e500f6008803f0062072400a803d086e28340398fd31fce3ab423f837680e701cc03a8de305ea3b2a03ac075011901ce7258df7035a397a01ec031002200fc0e4801500e600f405a8ff91d9627a47b440b5807e170c05a82f51d6e180c74140b59afa371c6e8805309c900f6039803d1ff2378c23f89ca807b170c01e825303c2083c56f808d9d6e0e4c2a8407585ea06b46e840739c960d1c70d406f84be08dc0f0403183ce0044018817b088e06dc042806f04a610dc0e4801500e6170c03a807b0f1639c203ac78b1b1d01ce6fb8d691112394a037c17b036e097c0e085c310ca1c6c06f820b0f0a010c2ca8799015d00c600881b704be094c0bd8447086e170c43281c9002a02b408980f9007e010c018806f1c823ab403d8dc680df01bc01e807280df03cc0d481f8807b00f476384bf1d0500f603d8ddf097e3682018cde31cbe01ec7654011818600c403a85bf0972035c271902d01ba0fc41aa803d009e0234008841b0a12141c14483bf058e00e4128824d04da0e7c19b80f30216056c21a845107a601bc0a940118972035c27185bf205a02341aa8445201e004420b80f303f60e941cc80cd00720a243968670811b111420c8685011a07ec0818435074a15dc82d80c70dad00f62df84b9205a079c069815709c6111406b85bf097240b40f38417076608b4079875d09fe149c01e8581021a0f6c0b64075818601d406d84470cfe0a2c2198327000e02d43e6846d04d5036e06180750062079c07e81870b76036c081808d10da10c2081c59508da13fa06dc5bb074a036c220808d033e16542369059086a15dc06380cb06b2084441383bb04820e6c4ed40fd818601d402781e7201e004421780f301b60e94105859508da10d424183990a1a15d406683810aae02be35f869902e501d6061813b00ea111c33f843301fa02bc2b980c90b3e03a4298817f208d03262b9856107c205e41e2803d021501d6061813b0062079c1d3822d0da2040c03a80c8820703cc20c833d142e051c22084b30a4e018427f858103f205b40b3810300a208fc0e340c98786003430380c880eb09642f8836100ea00340ec86071cdd01d60398e0d1c1e381c70584ab057e1b8c03a849f0cad01ce6fb80731c1104ee061803102760574089818786ba0d3430381a482bb079c0abc22d003a1d720a9c34d0c0e37120a3c5bb011a1b1a09dc4470cfe10cc07e8467030d036e219843108da2542064c73d1d55030e06d80c90062035c1f884b90b7e051c0618a1702a604ec10a89dd08723c3209dc5151e15030e0a380d709c612541f884b90b7e030c0d0863f08361674283813b0cde0b2c37a41539dfe18047e840c38312054c06183d482a73bfc42a8fd6828f12e42b589cd028e18040ab41479b9e24ac78541018072093206dc0310192138c21b80d707e216fc06d856b0202035c1f884e3086e21642b58347013a227c01a805b01e61d740ae900f1be104060a980f3201e040206dc0db028e145c2718437068e227c01a84250eba057422c8e031256358a0a3c4e3086e0d1c04e889f006a016c079875d02ba40446ae892b1bd1036e0a384e3086e16fc1a380350eba05740cc806f01b6391a0a3c4e3086e16fc0a980f30eba05741ca90111bf6176c06d4101872a216475940c9820200c40d780490192051c80780f3050a06c428d82f712523f520d8c2f71ff9051e17b86591d7103267898f0f0192403c80b83290dfd03267368adf042a3c2c2dd81711dfe03240a341af835e0d3417b8dd2835f157c3148d8a82af0d346c54101806204040248157094206bc28b87930362108c17b8eae836339cc7378e6b057e0854216834282af04040ab81af843e403a0abc1010092071473b8f0904ea088458585bb035d04060808157043e40440d8842305b60bdc0f68dc8836306c41a68d908363145c1a68367117a364c03a8d8e82af145c3c981570846129425481bd139a06c20dec6010379055e73985b91add040608081d10846055c3448601035d074679285b91b29040608081c58cb20bdc76641019cee04046ca41bd837a1e4c6bd41bd8426002c080833f1d8106c628b834d04b5)))) (q (q (ReplayFast.packedGroup 6 0x44c06880f5083a1ffc15a82bb057e038407b8a6f01e212a43b3857c81ef3be42b58d8681c3000c07080f710aa29bc2658a7f14c20b7c29d832a81ef3bd40328e0081eb3a8439e8e3481e329bc2658a7f14c20b7c43384a90a1a0c7c34086a108661be414480fb06a903b62b1832a81cf072400b80ed01ce3eba076c2591f5603b445b8ef081db096415a82bf1f5a138c25c85bf086e111c71782570c221b8433886411f62215477840e78be23bea072c5831b31038e0708e7b00a6384a070c05509f503762238a0c81b317043cf89cd080a2834258829301b2136c3a5898880df01bc12f876f03c101be06e826300dd037608081e481b708d4126824f0472188c0f2409f836e098c0bd8103013e18ac11d87a9082a17fa069c477036d033621b817a819716cc3cf40c78b8e283405089ed0b7a08dc0f082a30875031610781308187063c01f40b98f52103a05ac5c30a2902be0f5852c814f0a6c126407d80fa062a051c26502fe038443286fd072d027e103819b0499023612f8a8f03c101f648b906280e71a1c36c406f86a20eba031c865046a1c6c02140318c860ccc38283230dbd0046008814300c600ec018801901ed00c603780110286018c01d80311f020e8c8078ee311f636aa037c063006200440a1803b0d1216ec3da83051f0d018e00885c300e6019c099806280cf12cc550406380de170c3cf807300c600643ae8a4d00cd018e03e8062810f0d1c567821680c701cc024806f0b861e7c18e80631cea38340388d9280fb170c5264073806201bc2e1878b149a3c1a038c05b139501be0f38011007a170c32180710ef201ba038c5c30f3e00442e1908b0b961ef4018878b00e2170c7808f031c06231c0e1407180623bfa037c17b018e11043da820b07c2237408d808d0add00c6008814301361264018404d8896038a018c0110286079c018803d013500c60088143013600c402680110b8622e4432826f040e0b0c47b9096809b00440a1809b006200442e1804d00e201bc04f85f11dba38340a58d9280e3219438d80e480df027c033c5c300c6074c3c581651db9018e4298f10809b00443de85c30c8600c443281e7016a021c04681e5212e029c107885b000a030a018c1e70022050c01d8031007b1904057803c806300c40798011028600ec2e181e710ca057c12f806f00c60134033406381e614ac1af404d83ce00440a1803b0b8600c4079886502be097c037804d00c601ca037c8b90c860d7c14181eb1135019e00881430076170c04f878b1ce9013601880f30022050c01d85c303ce02b43de8865117201bc141835f03d614a437b807110661694208854b0b6a13b201ec4b9008e0fd2018c011028600ec2e1879f007a00440a1803b0b8600c438d80cb0b26149443282350146010a018c0b9007a00c40088143007605ec0db843704a601340668a9f060a3b22026c011028600ec018803d0172034c0268067018901360088143007600c401e80b901a6079c0948059036e094c0bd84370b860f3404f804d06120634308836105ae0b4c38a86e70dd2183c26084bd0c5a18bc39981bf037601f462440d3836e094c0bd843701a601ec04f8e5681a70c146ed40cd828600ec04f8ec2818b027c7b340b9802200f40a1803b03ce190c25680c50171032e2e18222818f190c2c985250e062852062c5c30e36219411a817b036e1dec10583510f4102e600881430076079c018803d095a190c2e1817b036e07042208773011a425c2b6831b061a0c4c34c870307c10236161808c810f170c38d80470022219411a80b5008501366f080871cb900f60088143007600c42e18865009a011c38d8235008602d4039847f00c6112401e40638022050c031803a80e700440a1803b013e3aec04f8ff300ce01ca05ac3330b86190c38286df0db207ac37b40638b860882026c031009a018c05a85191ae2064c74040b58022050c01d85c3009a018c23f8150811b02340f0876f0489023612f878506a2284a031c2851af2052c6f9404d8022050c01d85c3006208840468067045d00f604f8e86806300440a1803b015a170c4328031016a018c208803d10de12dc1f081430076170c03780430e0e1ef43bf841106661bdc3c487a10aee16d431c85f9041e013201ec011016a10442e1803c80c700440a1803b0b86219405680b500de010c19987bd0062237409684b3096e1aec149844f0ef614bc03140b58c8202be06b81771269018e36e84970f0501360f881ef05a209bc1c6403d90ca02b40378043066621fc3bd83890db500c62e18865015a05ec22281b7028e097c3c2852506a21e2200ac489020a2cca008c1e7002202e40088031039200542e181e7007a013403180ed015e404400c80f3016a079484b90330ada083c42d839d01870bcc34540b5802200c40e48015007a079c02680630b8603b4057901101e602d415a80ff10de10dc15782db068e3b6205ac31d1e1902be2e180af018a02d406186fd0229031618e8f028187170c0f380b5018604540bf872904ca038412240af9ba23fbc47d8f0c80c7170c0bd81b7041a111422080630586425c18c85fd09660f840fd8103086a029c2bb80c680c706dc12f817b00c611142e1820d009e070443282070ada1e140218251020a0d3c057833106fa12cc06280050dad013601e80110062170c0e4801503ce) (q (ReplayFast.packedGroup 6 0x6a02cc5c30395005600a805880c324d416684b9079605a406b4015802a17c47344015802a3a6a02cc01501ea3a6a00ac0150b76101406b80591d3a017e054806e802b0054752808f01da15ac094803b0176018474e40159d3e172c07880151d3a017c00a8e9d01a237bc6ba8383001200ec00185c301c6019c40c84fe81e303b42b58129002600ea047c67501e2023c00a8e9c811f03c4752864700de3a7c351808f1aea03dc1f885dd0c4a3a8207bcea10c4a2a4c107821d0076237429e909680df049403740f19d3603c407ace9d084639a2078c0f11d35023e3b384a901e9005600a8059880a16ec1e38e69086e0d1c73d80f7036a023c02c88eb1d4903de09080f91ae9023e202904f096e16ec1e380670b8e06d426989890eae023a00ac1211d3e03dc2548d75070600ec0438e7b002a03e66f787cb139503de0908d750c8e03b474f80f70b9603b439c83831d4e250c01d40f79d3e3a943568e6881eb29bc73440f184b23a92076ce7301da005c0088ea281db03b405a8eae81db0044751861301ca101410783f11d8e277476040e78452078a072c72b002d037e18a831903c503762d285970c5605ea060d06500ed02de11483fb0936078c091830b04fa081203bc19500ed02860ca81b710120d4411940979f8a095c71b407784660cbc352407580263dca037c0a1082618e41d682430d75012e7d78ef10a660b7c43386ad14de0abc35089071f5901161f290968083011c094400180963bc402280491b0e3bcc2e180411dea3bdc0008efd0f3e380421e806f1cd201ec0a4825302be3b42037c79f1c023bdc03788c70e39011677880451ded00067788001008a012e01a8ee080030004779404580823bd40db847702f5000602580010089012e7788075024e39a4808804b00ba12ba03acef1005a4044285404b8d82012a02cc3df08ae15dc391404586860114778404b902a3bf2022c41d0092361c0208ef5008a0e0c77080870b863b440118e69024e1e7c2d5404580823be42b585bf02523b8423880ba80831fbc808840502e239a40208ef300b6000c6c385bb001616ac1e481071dc101062e38171008203747348e010b560762009c0df006a1524009403583920034025804901be172c01a847d0c860a1c808809700b2072405b804509863eca02ccdb71b7236ec6ba89e904ba1eb201ac00d0096012406f805903421a2403a803500162734254868900ee000c02d8ea7023e3a8a03bcfbb023e3eda03acdb71aea01d46e04059801a012c024805900ee00d406080d704123ecc0728e9e818302dc06082bf10ae3ecc072c6951f8503067db86951f9901de6db8d750d2a370202cc1c9001a012c02480df0b960064376814f06f6404401182eb07c200b41e582dd0ab6172c2db83a50c7e416408882cf0072196a025c0df001a172c2f180410096044c03b80591f7a0e0c7e24059822601dc00580b701820afc00181d910ae38cc23380591e7903067df806501a238da05bce9f07063a8a03bcd7501a21cf46b0404b8f0e00b40a640458f2627a408e40359f923ed434a8ea0801b037c0258643006a01dc7d38fb503b63ecc05b8fb50c86076c7d980451b6e3edc15f9017063e1ffc0068e31051a13d407d8251006200b4807828280ef037c025864300ee076c7d586431f5202dc7d68465202d01de06f804b0c86076c02580df0c8601dc06080ed01f203d423282b081831ffc15f85f11dee3be405bc5bf09c612e433480d680ef17c477a404b806a037c0258fa71f6201dc7d485bb034205547d685691e7213fc05b896b016e1d7471781d9202e3a6c18f80c104a101de7d5807705621ffc00680f680ef0ad415f80e71f59012e01a80df009616ec07d80df0b7606840aa807709fe114407a82b1063e094412783d312b2094c1f888ef073501de06f81a101e2002c07a82b1063e093c12981cf041e0b8c0728dc08097012c7da8fb300ee01146db8ef315ae132446c8e9c81f7145477940779f760a1435484630652218c855404b809603c400680ed01ea0ac418f8251049e03e403b80f7863e093c129825104de291407b84510cfe38ea07cc5f11ded03de31286c50cb901de03b8e3281db003431f85bf0b6e06e42f88e00809719d407680f5055e0ac418f824f04a6073c0258f3f1e7a3d147a086250dc61832025c2fb06ca160c1908fc30be2086c02540f5857e0382076c0f1001a18fc2df80ed0b6e06e470985831c7503c63ff82bf01c203b615a80e78c7e16fc27184b906aa19c2070c5f11df100d606f80e10c8610740e480e71f56076c7d48035083a01741b4819d13d226044b8900f1b6900d601a815f066a0fb445c40e78392190c0ed8459083a03b407385131de903b62898ef681cf164412e8a4481c3037c0708fab1f62145c073816b1f59039e7d88739095218fc2df81a11f5220542d683c908421242070c0e108463bf2070c4590a2e1ce421284a9086e0bb206fc0610392005c06f80bb1f723bcc53082df13ae2154265831f1f6e3eec118828681bf01840e4801701be3ee47d784231df5037e03081c9002e037c77889d71f5a16fc25c853310aa18ec3208fb081bf220c779876306ea14ec2638855116e298416f8423057603b2030c1c9002e039c030804f1d4a034439e8e3880c3013c09280d100c20384005800d01be3582070c04f0392) (ReplayFast.packedGroup 6 0x154031800d00ea0062006c05500d20034020806e80f300b40f281e304a60312006c055001901b6530802680d700a400b406980d600b43da80f3000a1d9402a8069004e14cc0318faf028a3ce2035c02704e601a402a806b003201b4002876500eb03cc25f8f3880d701d403580050eca0154034806e80eb0b14023406d804e01a4002876500aa09cc7d8406b800a1d9402a80690019015601382db03e609bc170805480d300141d0801680c709cc0134055957e009a007c02d000a003a028c02d0999011e023860480531734014404d819a121471a4029805a001443281950255009e0148027005a001400880511e1a3bcc00b83a120ca0ea4785849b03461894026820f0bc101460288017005a03cc832849b000a0e8401483691dae064c3e3405181e600441b48ed0805300a44578029004e13ba014c02900220004024c02d00c500ae016856f079500a600b80110001009e014802700563c7c790857f0b3100ae02480290056014400b8005074200b478080e503d206cc30983f11b1a381c1078033009e39ba028c017004e18940358f071e121bec278861b04de11443df843504a239ac0b180208057012400b8029079a00ac079802700a209647934051804e096476e8e0d0ce6015479189cb008e364a015c017037200aa014c011002600a405080498022009c00082591df5009e02480110cea00b401480510d821ed4013882f02f6034c77b405180220124014800500a201a40368ef680d300440248029000a01a4036c195036e098c09540699dfa178c0bd81b706e60062028c011009200a42e685c5008705ec77b80d31de900ae0168005088e250428080430fa2123c0ac88128053005c7704027805a3bd478d882f1e31008605081b70b8606543488021004b172411585f903ee1f2411940218b86025406e817b038204fc03a85950f3e02dc20d80d701ba05ec0e0813f0b861e7c05b809500ea165420d88dd032a1a440db877320ca0ea435f82330f0a0d8c3cc827b063e0df402880250042000a012c4dd0a2a009a010c1c10d322374254817b036e04d409f879f016e065404a80eb064a07f40108029004a213c44887d4804b1a6401287db0fb21f743ef87e30fc2139c2ea86c306e10096012806d00f201a40158543108901e62358d628053208441e88d70fae236c45982ff00d20202010c079001200a4010882109fa2074408867b1c1901e603682b3022e36242d38d9280eb254433b4063832e09ec1d4405f806a3dc202dc3951d35014606f905c809b3c2c1fb8d8a8087112c045849d025900de0bf80f300a2013402184b7006e115c0b383350662016c2964037809a03cc003805102fe0c3c01b83310bca016e2cb805b2096170c2a3806301dd016e026803b00930044009404381e6001c2448b33062a010c33e805f014a23740ba404389122ccc18a804d08ae0cb4198804300b609844238049014d013603c805101e6001c03a8037065a02940bf804d034e02c41f0904b019d01e603a805101e6230c008817f201e40440b383d7021e01e4132808e80f303cc4618011202221cc1e080a3011d01d6079800711720cd405e845680a305fc079807500a21c8c0b3843506fa17b2028c0750a4e01440b0839104a101462338457066203cc0c08079049a098402180750a4e001c0bf8109025e035424480510862022c07480c880a30214319805080f3115c124844710e501d60798093000e05fc80787cd00ea1e4403c8457067602cc0c14079817a121c128407582ce02fc21a40659d562a7c756405f82fe211c02480b1012241641cf828e80b705fc04582a110e500de0bf80f30e46115c2bb852d0b3a15342a78489011600dc087404981e6211c01b8006808b037c82c4019808a00c40248fad024236f40098f7900be01247d680131ef2011401881211b7a006400a845f008a00c400c801500b610ac0ce866b1e823f3419a88b9104609bc03c8e3680bf002424c8e36803300647d68049808a00c40248e3700ae3f1421e8a7c809312640098f788033011401881210032004c7bc80491c6e099400384e10e521bf43f78245054a211c14c4049808a00c402b8121139636f2022c0e11f5a3f140098f790b8605ec12a8045086e2a7c02f8fbe808b094c04b81b71ef100c601880d900e900c601880bb1f6d00c601885c300e900c67d980311ee60e0c6db804901a100c67d98647006212a443788dd092a011415782d11de61ab407185151f723e9c2e580a9027a15ec6db83df1c62026c4e54045895223741f882b50c9a0112018cfb300623ee43568ef28063128c25d84a50a1a191c01886a901a2019c0248db70046172c0798fb301e23ed418881410efa0192018d08b0b963e9c3cf8e31013600c407a40d981ee3e9c05d80ad01b2031a030c5bd007a018207bc5bd01f503663de8fbb1f6a16f42e28405139a283406c84a90bee3edc35086e30ca102ee05d8035008e3dca07ac9cb1b6d03c677980e381e23e9c0248db701c6000c2d9800b00121e8c7b940f18b661452071c0e3019601d2071ce3100a6015400a80230509034607d8fa68153053405440bb80ea170401e8061025100c601e85c30b4e018c43280311f71019671880090006026c0328f72815314547d3409b9c6201541428053002a170c779851500463e9a047c01300df026c7b8401b8b86))) (q (ReplayFast.packedGroup 6 0x41e68044800f018402040038006001c000800b0062112430440078002002c018805d0c11000e000800b006200240038015001e06b4001400f8002002c0188009000e005422d80570131001e003800b0062015c000834300060cd445c80bd08f614344948429087a3bda004c037004e004c00c8001079a002c0188e211c6a0a4c2e188650ef6003c00180af0a2e009437184a911ba00241de84c91781003e00980011c42170c2d38e390046008400740278026000401b8e2110de04b401184a907e2003c5208e39004a000c010c7bd0041009600587390061008609b8001004224f426480088047004c0008ad7001202d401d400f806e3582004c0371c01000600480070002004c01a4001801200cc007803d0001003e00780028003170c00484990ef2000405680c68003006400487790056005431080231b7236fc35680008047002c0388030801f002c01880090056064400a4009801600c40118e2f001210f47d54009801600c40118e2f004a00246da800f00b500960058031004638bc02b8025013a000a012c00b00620d1c79c80231c5e015c0af8335004a2a142868428804b094c0b7807e8047126404740219c6600dc79e4005800a1dc200fc00500f900760029062801f00148074007800a001a006c0051185002e00580170b86005c00685d7004100360028017118606540078691036e0094129817b086e0034032801d005e03b42f88e77113239c200ec005002e230c006817b086e065434881b7004a094c03285f104b239d2007c0c1002d0036002890a8017003c089800b001e16f43cf801d001a38bc0db80dd04a6097c0618db5001201ec00a8639013e161479c400f800a0074006800b0b8606dc3cf8253003e40443c3804d002a003c03d8a9f1b75007e0db82531f522a7c7d5401d819a002a006c005001617c4006900f007e010a006c0050016001c0db82530be20f3400e800d000a002c80785bd0f3e05ec0db85f110ee38042d5809f0b0a3b42007ce3300f636e2005c0130076013c0374003800600c40148fb10046009c7a24003801e3ec4002891d001638ec00f802b00060052015c0052021002e023802d001600aa023c5a31ef9011600b808e807308cc00b4035943a025401d400b801600dc7a2400b800a002c56e8014806700143c3402d800a4044015cfb100533bf40148e3b0992144c22884a70cfe00dc3544029816a3df428185f10061008e0118015000a1e1c01b8e3b0007014c2c68002804f009c0438f7c804f001402e80030017002c48e400f8be23bf2006cef7153e3bd2002c00d005a00a4007802700560f2c1e38401027a001400682eb0b9600b40a6804700d212dc29c84d30cf2078c336856c80570154023803300620034007847d000a0bac2e5802b0b360fbc4c98083097611343d887f3056e22c446a402b80660014006800f05d600b40a68027008a11f42e58029091a07d427b813d07760e14065844f106a00ac15a82c300721fe2019c027001e0144006402780aa011c006800f0b96009c018803501e60da4794402782320032007c027008e0154019804700aa009c0078069005a3f1c03c82b505620c7c04680491472075c06d4049801e011c02a80290032009c7e3802d03c2151c02c82531c723f3c438804b006100a602380690082009c0238055005200ce01a8f7a805300342e585e2804f011c0078055004e00b426582df0d5a0064433806d00e60abc25186a1063e190415a84a90512093c09a83ca801f003c006805f0b9e01240198069005204647f9400f8092017c00685cf001e089c0198069005a018c03b83a920064024857827b1162257472b4063809200a402fc05500be00c4034802d001a00cc7e0814d0b960124002908b1f7a3f0c4588e332066099439482b51472160c04682a51e7a0ce4044405f80aa01a400680331f820124028c00502721fdc0bd404980aa005c0348048806701540348033002e012601a8f748067012402a806900663f0c3f6805500960da4018404b801a00b40bd8067103205f2019c049001a01a42e7800f041e014402f804b1fea03940d983f11cb200cc0278ec480bf00b4006893f00d202ac6e74051809200b4301800d0b9e003c113806900ee1ff2024c049008f011c00b4049804e132c588805500d21fb2023c049001b009c006802d00c601a402a8fa9002e0724002804711fa01447f084cb162222b2028c06900aa018c0068fa9002e012e01680c0808f018c006806900aa01ac7d4400d80aa018c013802d00a219d4356800d008e005c00c86410095011e01380510d5a018c02f8fe300be015403180471f5501ce01384cb005a148202fc02700a20b7c15782b500f10036031800d004e01547d8801700a21ab47f580479262011a028c00d00aa018c0288fb100d63fb2028c05100aa018c00b805e80a30144039805500c600b44178faa80e7018c7f2405180aa018c0028079056a0ac418f80511f5e01cc43a807680e700b42da808514261b6437086671442182a028c079056a0ac418f82af05a21894034864300ea01440398081010b1be4101865c8103190c01686df0d3215c41f140738c8602e432f807280a3190c0348051007a02e203ac5cd001e1e34028400d801a01d400b802900c6009c03c8855056a160c4544075802e018c01380291fca132c5888742801b) (q (ReplayFast.packedGroup 2 0xdc0068091030a0024161807705f9002600182650002077c17c8224800f000400680010006001c2eb801b0001001e0008003000e002411390968013001c0018001001216c443280e7003d002600180010ed20004003801d003e0d4c01c40078006000416182b50f4e00e2001c0170003000400380028003) (ReplayFast.packedGroup 0 0x8800300020654003800504ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38733 : (runProg 6 (evenMask 217) (s38733,get4 s38733 0) p38733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h25 h41 h50 h51 h53 h55 h57 h69 h74 h75 h85 h89 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u105 := (R u41 Z2083 41)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s38733 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4783,(R Z7834 u118 118),(R u1 Z4 1)⟩,⟨Z980,Z5305,Z980,Z980⟩,⟨(R u98 Z1845 98),Z5971,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2680,(R Z6919 u75 75),Z2680,Z2680⟩⟩,⟨⟨Z287,Z4950,Z287,Z287⟩,⟨Z1191,Z5442,Z1191,Z1191⟩,⟨(R u48 Z2041 48),(R Z6236 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7076,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z497 74),Z5053,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1425 32),Z5651,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),Z6420,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R Z7364 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R u74 Z703 74),Z5194,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1603 96),Z5801,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),Z6746,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3660,Z7533,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z152,Z4875,Z152,Z152⟩,⟨Z1014,Z5342,Z1014,Z1014⟩,⟨Z1875,Z6028,Z1875,Z1875⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z6946,(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z314,Z4975,Z314,Z314⟩,⟨(R u96 Z1241 96),Z5505,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u169 169),(R (R Z6274 u75 75) u118 118),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u169 169),(R (R u41 (R (R Z2105 u9 9) u33 33) 41) u169 169)⟩,⟨Z3052,(R Z7102 u118 118),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5071,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u25 Z1472 25),Z5686,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2329,(R Z6584 u118 118),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7391 u75 75) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z748,Z5223,Z748,Z748⟩,⟨(R u96 Z1646 96),Z5827,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),(R Z6788 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3763,(R Z7560 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z184,Z4915,Z184,Z184⟩,⟨Z1036,Z5365,Z1036,Z1036⟩,⟨(R u98 Z1951 98),(R Z6082 u118 118),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2924 113),(R Z7004 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z345,Z4999,Z345,Z345⟩,⟨(R Z1333 u10 10),Z5548,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u41 Z2200 41),Z6314,(R u41 Z2200 41),(R u41 Z2200 41)⟩,⟨Z3105,Z7160,Z3105,Z3105⟩⟩,⟨⟨Z628,Z5097,Z628,Z628⟩,⟨(R u32 Z1523 32),Z5712,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2359 48),Z6666,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,Z7420,Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5255,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1755 98),Z5855,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2557 113),Z6817,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3876,Z7621,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z249,Z4934,Z249,Z249⟩,⟨(R u85 Z1124 85),Z5390,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u55 Z1996 55),Z6120,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2988,Z7034,Z2988,Z2988⟩⟩,⟨⟨Z382,Z5028,Z382,Z382⟩,⟨Z1379,Z5588,Z1379,Z1379⟩,⟨(R (R Z2241 u75 75) u105 105),Z6372,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3158,(R Z7307 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z660,Z5146,Z660,Z660⟩,⟨(R u96 Z1561 96),Z5749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2402 48),Z6718,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3530,Z7477,Z3530,Z3530⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5272,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1800,Z5872,Z1800,Z1800⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6876 u118 118),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4749,Z7786,Z4749,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4812,Z7842,(R u1 Z36 1)⟩,⟨(R Z985 u81 81),Z5310,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1850,Z5994,Z1850,Z1850⟩,⟨Z2754,(R (R Z6927 u75 75) u118 118),Z2754,Z2754⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4958,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1210 32),Z5463,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),(R Z6240 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3031,Z7081,Z3031,Z3031⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5058,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1432 32),Z5661,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),(R Z6432 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3259 u119 119),(R Z7369 u75 75),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u74 Z716 74),Z5198,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1607 96),Z5808,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),(R Z6770 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3708,Z7538,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z156,Z4897,Z156,Z156⟩,⟨Z1018,Z5347,Z1018,Z1018⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),(R Z6038 u75 75),(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R u55 Z2844 55),Z6956,(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨(R (R Z321 u3 3) u135 135),Z4979,(R (R Z321 u3 3) u135 135),(R (R Z321 u3 3) u135 135)⟩,⟨(R u96 Z1247 96),Z5524,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6282 u75 75),Z2136,Z2136⟩,⟨Z3075,Z7137,Z3075,Z3075⟩⟩,⟨⟨(R Z588 u10 10),Z5075,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u25 Z1485 25),Z5695,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2337,Z6596,Z2337,Z2337⟩,⟨Z3335,Z7398,Z3335,Z3335⟩⟩,⟨⟨Z766,Z5235,Z766,Z766⟩,⟨(R u96 Z1650 96),Z5832,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),Z6793,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3829,Z7599,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4922,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1070 85),Z5373,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1959,Z6093,Z1959,Z1959⟩,⟨Z2958,Z7010,Z2958,Z2958⟩⟩,⟨⟨(R Z349 u69 69),Z5004,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u74 Z1350 74),Z5561,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u41 Z2204 41),Z6328,(R u41 Z2204 41),(R u41 Z2204 41)⟩,⟨Z3121,(R Z7165 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z5123,(R (R Z639 u9 9) u141 141),(R (R Z639 u9 9) u141 141)⟩,⟨(R u32 Z1533 32),Z5726,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2363 48),(R Z6678 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3451,Z7455,Z3451,Z3451⟩⟩,⟨⟨Z883,Z5260,Z883,Z883⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5859,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2605 113),Z6853,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3880,(R Z7626 u118 118),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z258,Z4938,Z258,Z258⟩,⟨Z1133,Z5397,Z1133,Z1133⟩,⟨Z2014,Z6140,Z2014,Z2014⟩,⟨Z2993,(R Z7055 u75 75),Z2993,Z2993⟩⟩,⟨⟨Z392,Z5032,Z392,Z392⟩,⟨Z1404,Z5610,Z1404,Z1404⟩,⟨(R u48 Z2248 48),Z6390,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3176,(R (R Z7315 u75 75) u118 118),Z3176,Z3176⟩⟩,⟨⟨(R Z668 u69 69),Z5154,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1575 32),Z5764,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R Z6726 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3566,(R Z7482 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z941,Z5280,Z941,Z941⟩,⟨(R Z1813 u97 97),Z5946,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2664,(R Z6885 u75 75),Z2664,Z2664⟩,⟨Z4763,Z7794,Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4839,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z5327,Z990,Z990⟩,⟨(R u98 Z1856 98),Z6006,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z6932,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4967,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1218 32),Z5472,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6244 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3042,Z7089,Z3042,Z3042⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5063,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1446 96),Z5667,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u41 Z2302 41),Z6444,(R u41 Z2302 41),(R u41 Z2302 41)⟩,⟨Z3264,(R Z7375 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z736,Z5203,Z736,Z736⟩,⟨(R u32 Z1628 32),Z5813,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2471 48),(R Z6776 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3716,Z7544,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z161,Z4903,Z161,Z161⟩,⟨Z1024,Z5355,Z1024,Z1024⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6044,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2856,Z6963,Z2856,Z2856⟩⟩,⟨⟨Z331,Z4991,Z331,Z331⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),Z5540,(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u98 Z2176 98),(R Z6288 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3081,Z7143,Z3081,Z3081⟩⟩,⟨⟨(R u74 Z606 74),Z5080,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u85 Z1506 85),Z5700,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R Z2344 u105 105),Z6618,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3392,(R Z7406 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R Z773 u75 75),Z5241,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1654 96),Z5836,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2506 113),Z6804,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3860,Z7604,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4926,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5377,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,(R Z6106 u75 75),Z1977,Z1977⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7015,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z354,Z5014,Z354,Z354⟩,⟨Z1360,Z5576,Z1360,Z1360⟩,⟨Z2214,Z6340,Z2214,Z2214⟩,⟨Z3141,(R Z7294 u75 75),Z3141,Z3141⟩⟩,⟨⟨Z645,Z5133,Z645,Z645⟩,⟨(R u96 Z1547 96),Z5733,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),(R Z6686 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3456,Z7460,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5264,(R (R (R Z906 u17 17) u50 50) u146 146),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5863,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R Z2626 u119 119),(R Z6858 u118 118),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3886,Z7770,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z263,Z4942,Z263,Z263⟩,⟨(R u55 Z1155 55),Z5407,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R Z2024 u119 119),(R Z6152 u118 118),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2997,(R (R Z7063 u75 75) u118 118),Z2997,Z2997⟩⟩,⟨⟨Z405,Z5036,Z405,Z405⟩,⟨(R (R Z1410 u75 75) u89 89),Z5624,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u48 Z2255 48),Z6395,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R Z7323 u75 75),Z3184,Z3184⟩⟩,⟨⟨Z679,Z5183,Z679,Z679⟩,⟨(R u32 Z1579 32),Z5783,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),Z6733,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3615,Z7492,Z3615,Z3615⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5287,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1818,Z5957,Z1818,Z1818⟩,⟨Z2672,Z6892,Z2672,Z2672⟩,⟨Z4772,Z7805,Z4772,Z4772⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5334,Z999,Z999⟩,⟨(R u98 Z1860 98),Z6020,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u55 Z2807 55),Z6940,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z304,Z4971,Z304,Z304⟩,⟨(R u96 Z1232 96),Z5489,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z6264 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3048,Z7094,Z3048,Z3048⟩⟩,⟨⟨Z531,Z5067,Z531,Z531⟩,⟨(R u96 Z1456 96),Z5679,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u41 Z2313 41),Z6572,(R u41 Z2313 41),(R u41 Z2313 41)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7386 u75 75),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z740,Z5212,Z740,Z740⟩,⟨(R u32 Z1642 32),Z5823,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),Z6780,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3759,Z7555,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z174,Z4909,Z174,Z174⟩,⟨Z1029,Z5359,Z1029,Z1029⟩,⟨Z1927,Z6050,Z1927,Z1927⟩,⟨(R (R Z2890 u118 118) u119 119),Z6969,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z335,Z4995,Z335,Z335⟩,⟨(R u25 Z1311 25),Z5544,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z6296,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3092,Z7149,Z3092,Z3092⟩⟩,⟨⟨Z620,Z5085,Z620,Z620⟩,⟨Z1519,Z5706,Z1519,Z1519⟩,⟨Z2348,Z6628,Z2348,Z2348⟩,⟨Z3397,Z7414,Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5250,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5848,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2550 113),Z6812,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3864,Z7610,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4930,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1116 u21 21),Z5381,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u55 Z1989 55),Z6114,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z2976,Z7026,Z2976,Z2976⟩⟩,⟨⟨Z377,Z5018,Z377,Z377⟩,⟨(R u25 Z1372 25),Z5583,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6348,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3153 u117 117),(R (R Z7302 u75 75) u118 118),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z651,Z5142,Z651,Z651⟩,⟨(R u96 Z1557 96),Z5743,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),Z6710,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3512,Z7466,Z3512,Z3512⟩⟩,⟨⟨Z922,Z5268,Z922,Z922⟩,⟨Z1796,Z5868,Z1796,Z1796⟩,⟨Z2647,Z6871,Z2647,Z2647⟩,⟨Z4745,Z7775,Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R Z269 u134 134),Z4946,(R Z269 u134 134),(R Z269 u134 134)⟩,⟨(R u85 Z1177 85),Z5414,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2028 u119 119),Z6164,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3006,Z7068,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z489 74),Z5046,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1414 32),Z5645,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2269 112),Z6414,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,(R Z7329 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R Z694 u10 10),Z5189,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1599 96),Z5787,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z6740,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3619,Z7498,Z3619,Z3619⟩⟩,⟨⟨Z969,Z5299,Z969,Z969⟩,⟨Z1838,(R Z5966 u75 75),Z1838,Z1838⟩,⟨Z2676,Z6898,Z2676,Z2676⟩,⟨Z4776,(R Z7811 u118 118),Z4776,Z4776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z4786,(R Z7835 u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨Z981,Z5306,Z981,Z981⟩,⟨(R u98 Z1846 98),Z5974,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2748,(R Z6923 u75 75),Z2748,Z2748⟩⟩,⟨⟨Z288,Z4951,Z288,Z288⟩,⟨(R Z1199 u119 119),Z5453,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2044 48),(R Z6237 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3026,(R Z7077 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R u74 Z498 74),Z5055,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1426 32),Z5652,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),Z6426,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3249,(R (R Z7365 u75 75) u118 118),Z3249,Z3249⟩⟩,⟨⟨(R u74 Z704 74),Z5195,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1604 96),Z5805,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R Z6764 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3672,(R Z7534 u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z153,Z4877,Z153,Z153⟩,⟨Z1015,Z5344,Z1015,Z1015⟩,⟨Z1886,Z6030,Z1886,Z1886⟩,⟨Z2840,Z6950,Z2840,Z2840⟩⟩,⟨⟨Z315,Z4976,Z315,Z315⟩,⟨(R u96 Z1242 96),Z5506,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57) u169 169),(R (R Z6275 u75 75) u118 118),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57) u169 169),(R (R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57) u169 169)⟩,⟨Z3054,Z7104,Z3054,Z3054⟩⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u25 Z1473 25),Z5692,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2330,Z6590,Z2330,Z2330⟩,⟨Z3331,(R Z7395 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z749,Z5224,Z749,Z749⟩,⟨(R u96 Z1647 96),Z5828,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),Z6790,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3764,Z7564,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z185,Z4916,Z185,Z185⟩,⟨Z1037,Z5366,Z1037,Z1037⟩,⟨Z1954,(R Z6084 u118 118),Z1954,Z1954⟩,⟨(R u113 Z2930 113),Z7006,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z346,Z5000,Z346,Z346⟩,⟨(R u74 Z1347 74),Z5557,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u41 Z2201 41),Z6318,(R u41 Z2201 41),(R u41 Z2201 41)⟩,⟨Z3108,Z7161,Z3108,Z3108⟩⟩,⟨⟨Z633,Z5101,Z633,Z633⟩,⟨(R u32 Z1530 32),Z5714,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2360 48),Z6668,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3436,Z7421,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5257,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5856,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6848,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,⟨Z3877,Z7622,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z250,Z4935,Z250,Z250⟩,⟨(R u85 Z1126 85),Z5391,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2004,Z6134,Z2004,Z2004⟩,⟨Z2989,Z7036,Z2989,Z2989⟩⟩,⟨⟨Z383,Z5029,Z383,Z383⟩,⟨Z1380,Z5592,Z1380,Z1380⟩,⟨Z2242,Z6378,Z2242,Z2242⟩,⟨Z3163,(R Z7311 u75 75),Z3163,Z3163⟩⟩,⟨⟨Z663,Z5147,Z663,Z663⟩,⟨Z1572,Z5752,Z1572,Z1572⟩,⟨(R u48 Z2403 48),Z6722,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3531,Z7478,Z3531,Z3531⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5274,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1801,Z5930,Z1801,Z1801⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6877 u118 118),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4750,(R Z7788 u118 118),Z4750,Z4750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4814,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z986 u81 81),Z5312,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1852,Z5996,Z1852,Z1852⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6929 u75 75),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4960,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1212 32),Z5466,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),(R Z6241 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3032,Z7082,Z3032,Z3032⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5060,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1440 96),Z5662,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),Z6438,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3260,(R Z7371 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z721,Z5200,Z721,Z721⟩,⟨(R u96 Z1608 96),Z5810,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2463 48),(R Z6771 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3710,Z7540,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,Z4898,Z158,Z158⟩,⟨Z1019,Z5348,Z1019,Z1019⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),(R Z6040 u75 75),(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u55 Z2847 55),Z6957,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨(R (R Z322 u3 3) u135 135),Z4981,(R (R Z322 u3 3) u135 135),(R (R Z322 u3 3) u135 135)⟩,⟨(R u25 Z1255 25),Z5526,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u41 Z2139 41),(R Z6283 u75 75),(R u41 Z2139 41),(R u41 Z2139 41)⟩,⟨Z3077,Z7139,Z3077,Z3077⟩⟩,⟨⟨Z590,Z5076,Z590,Z590⟩,⟨(R Z1490 u21 21),Z5696,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2341,Z6600,Z2341,Z2341⟩,⟨Z3337,Z7402,Z3337,Z3337⟩⟩,⟨⟨Z770,Z5236,Z770,Z770⟩,⟨(R u96 Z1651 96),Z5833,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),Z6797,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3830,(R Z7600 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4923,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5374,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u98 Z1963 98),Z6094,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2959,(R Z7011 u118 118),Z2959,Z2959⟩⟩,⟨⟨(R Z350 u69 69),Z5006,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1352 74),Z5563,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u41 Z2205 41),(R Z6330 u118 118),(R u41 Z2205 41),(R u41 Z2205 41)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7166 u118 118),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z640 u9 9) u141 141),Z5127,(R (R Z640 u9 9) u141 141),(R (R Z640 u9 9) u141 141)⟩,⟨(R u32 Z1534 32),Z5727,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),(R Z6680 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3452,(R Z7456 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z897,Z5261,Z897,Z897⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5860,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2615 113),Z6854,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3881,Z7630,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z260,Z4939,Z260,Z260⟩,⟨Z1138,Z5399,Z1138,Z1138⟩,⟨Z2016,Z6146,Z2016,Z2016⟩,⟨Z2994,(R Z7059 u75 75),Z2994,Z2994⟩⟩,⟨⟨Z400,Z5033,Z400,Z400⟩,⟨(R (R Z1407 u75 75) u89 89),Z5611,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2249 48),Z6392,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3180,(R Z7317 u75 75),Z3180,Z3180⟩⟩,⟨⟨(R Z669 u69 69),Z5156,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1576 32),Z5765,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),Z6728,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3572,Z7486,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5283,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R Z1814 u97 97),Z5950,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2668,Z6886,Z2668,Z2668⟩,⟨Z4764,Z7795,Z4764,Z4764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4840,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z5328,Z992,Z992⟩,⟨(R u98 Z1857 98),Z6008,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u55 Z2795 55),Z6933,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z299 u66 66),Z4968,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1219 32),Z5480,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z6258 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3043,(R Z7090 u118 118),Z3043,Z3043⟩⟩,⟨⟨Z518,Z5064,Z518,Z518⟩,⟨(R u96 Z1450 96),Z5668,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2303,Z6446,Z2303,Z2303⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7376 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z737,Z5205,Z737,Z737⟩,⟨(R u32 Z1629 32),Z5814,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2472 112),(R Z6777 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3733,Z7545,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u132 132),Z4904,(R (R Z164 u3 3) u132 132),(R (R Z164 u3 3) u132 132)⟩,⟨Z1025,Z5356,Z1025,Z1025⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6046,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2866,Z6965,Z2866,Z2866⟩⟩,⟨⟨Z332,Z4992,Z332,Z332⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),Z5541,(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R u98 (R u74 Z2177 74) 98),(R Z6290 u75 75),(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3086,Z7144,Z3086,Z3086⟩⟩,⟨⟨Z611,Z5082,Z611,Z611⟩,⟨(R u85 Z1507 85),Z5702,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2345,Z6619,Z2345,Z2345⟩,⟨Z3393,Z7408,Z3393,Z3393⟩⟩,⟨⟨Z774,Z5242,Z774,Z774⟩,⟨(R u96 Z1655 96),Z5837,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2508 113),Z6805,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3861,Z7606,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4927,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z5378,Z1095,Z1095⟩,⟨Z1978,(R Z6108 u75 75),Z1978,Z1978⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7022 u118 118),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z359,Z5015,Z359,Z359⟩,⟨(R u25 Z1362 25),Z5577,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2223,Z6342,Z2223,Z2223⟩,⟨Z3147,(R Z7298 u75 75),Z3147,Z3147⟩⟩,⟨⟨Z647,Z5137,Z647,Z647⟩,⟨(R u96 Z1548 96),Z5738,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),(R Z6688 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,Z7462,Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5265,(R (R (R Z907 u17 17) u50 50) u146 146),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5864,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2628,Z6860,Z2628,Z2628⟩,⟨Z4734,(R Z7771 u118 118),Z4734,Z4734⟩⟩⟩,⟨⟨⟨Z264,Z4943,Z264,Z264⟩,⟨(R u55 Z1166 55),Z5408,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z2025,Z6158,Z2025,Z2025⟩,⟨Z2998,(R Z7065 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5042,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1411 u75 75),Z5628,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2259 48),Z6396,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3207,(R Z7324 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z680,Z5184,Z680,Z680⟩,⟨(R u32 Z1580 32),Z5784,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z6734,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3616,Z7493,Z3616,Z3616⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5293,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,⟨Z2673,Z6893,Z2673,Z2673⟩,⟨Z4773,Z7806,Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z5336,Z1002,Z1002⟩,⟨Z1869,Z6022,Z1869,Z1869⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z6941 u118 118),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z308,Z4972,Z308,Z308⟩,⟨(R u96 Z1235 96),Z5493,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R Z6270 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3049,Z7098,Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5068,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),Z5681,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u41 Z2314 41),Z6578,(R u41 Z2314 41),(R u41 Z2314 41)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7387 u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z741,Z5217,Z741,Z741⟩,⟨(R u96 Z1643 96),Z5824,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),Z6784,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3760,Z7556,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z175,Z4910,Z175,Z175⟩,⟨Z1030,Z5360,Z1030,Z1030⟩,⟨Z1932,Z6066,Z1932,Z1932⟩,⟨(R Z2891 u119 119),Z6970,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z336,Z4996,Z336,Z336⟩,⟨(R u25 Z1312 25),Z5545,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨Z3101,Z7150,Z3101,Z3101⟩⟩,⟨⟨Z621,Z5086,Z621,Z621⟩,⟨(R u32 Z1520 32),Z5707,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),(R Z6656 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,Z7415,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5252,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1749 98),Z5849,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6813 u118 118),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,⟨Z3873,Z7611,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4931,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1120 u21 21),Z5386,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1990,Z6115,Z1990,Z1990⟩,⟨Z2978,(R Z7028 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z378,Z5019,Z378,Z378⟩,⟨(R u25 Z1374 25),Z5584,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6350,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R Z3155 u117 117),(R Z7304 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z654,Z5143,Z654,Z654⟩,⟨(R u96 Z1558 96),Z5744,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),Z6712,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3514,Z7467,Z3514,Z3514⟩⟩,⟨⟨Z924,Z5269,Z924,Z924⟩,⟨Z1797,Z5869,Z1797,Z1797⟩,⟨Z2648,Z6872,Z2648,Z2648⟩,⟨Z4746,(R Z7782 u118 118),Z4746,Z4746⟩⟩⟩,⟨⟨⟨(R Z270 u134 134),Z4947,(R Z270 u134 134),(R Z270 u134 134)⟩,⟨(R u85 Z1185 85),Z5415,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2029 u119 119),Z6166,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3009,Z7069,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z491 74),Z5048,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1418 32),Z5647,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2273 112),Z6415,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u55 Z3222 55),(R Z7330 u75 75),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z695,Z5191,Z695,Z695⟩,⟨(R u96 Z1600 96),Z5788,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),Z6742,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3620,Z7499,Z3620,Z3620⟩⟩,⟨⟨Z970,Z5302,Z970,Z970⟩,⟨(R Z1839 u34 34),(R Z5968 u75 75),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2677,Z6900,Z2677,Z2677⟩,⟨Z4778,Z7815,Z4778,Z4778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4787,(R Z7836 u118 118),(R u65 Z25 65)⟩,⟨(R Z983 u81 81),Z5307,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 Z1847 98),Z5978,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2749,(R Z6924 u75 75),Z2749,Z2749⟩⟩,⟨⟨Z289,Z4952,Z289,Z289⟩,⟨(R u32 Z1203 32),Z5454,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2045 48),(R Z6238 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3028,Z7079,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z501 74),Z5056,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1430 32),Z5653,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z6428,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3250,(R Z7367 u75 75),Z3250,Z3250⟩⟩,⟨⟨(R u74 Z714 74),Z5196,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1605 96),Z5806,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R Z6765 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3675,Z7536,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z154,Z4878,Z154,Z154⟩,⟨Z1016,Z5345,Z1016,Z1016⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6032,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u55 Z2841 55),Z6953,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z316,Z4977,Z316,Z316⟩,⟨(R u96 Z1244 96),Z5508,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57) u169 169),(R (R Z6276 u75 75) u118 118),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57) u169 169),(R (R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57) u169 169)⟩,⟨Z3068,Z7105,Z3068,Z3068⟩⟩,⟨⟨Z573,Z5073,Z573,Z573⟩,⟨(R u25 Z1478 25),Z5693,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨Z2335,Z6592,Z2335,Z2335⟩,⟨Z3332,(R Z7396 u75 75),Z3332,Z3332⟩⟩,⟨⟨Z764,Z5225,Z764,Z764⟩,⟨(R u96 Z1648 96),Z5830,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),Z6791,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3827,Z7565,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z186,Z4920,Z186,Z186⟩,⟨Z1040,Z5367,Z1040,Z1040⟩,⟨(R u98 Z1955 98),Z6090,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R Z2942 u89 89) u105 105),Z7007,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨(R Z347 u69 69),Z5001,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1348,Z5558,Z1348,Z1348⟩,⟨(R u41 Z2202 41),Z6320,(R u41 Z2202 41),(R u41 Z2202 41)⟩,⟨Z3109,Z7162,Z3109,Z3109⟩⟩,⟨⟨Z634,Z5104,Z634,Z634⟩,⟨(R u32 Z1531 32),Z5720,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2361 48),Z6670,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3437,Z7422,Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5258,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5857,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2603 113),Z6850,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3878,(R Z7624 u118 118),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z255,Z4936,Z255,Z255⟩,⟨(R u85 Z1127 85),Z5393,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2007,Z6136,Z2007,Z2007⟩,⟨Z2990,(R Z7053 u75 75),Z2990,Z2990⟩⟩,⟨⟨Z385,Z5030,Z385,Z385⟩,⟨Z1385,Z5597,Z1385,Z1385⟩,⟨(R u48 Z2243 48),Z6380,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3164,(R Z7312 u75 75),Z3164,Z3164⟩⟩,⟨⟨(R Z665 u69 69),Z5151,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1573 32),Z5759,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),Z6723,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3533,(R Z7480 u118 118),Z3533,Z3533⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5275,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1809,(R Z5934 u118 118),Z1809,Z1809⟩,⟨Z2660,Z6881,Z2660,Z2660⟩,⟨Z4751,(R Z7789 u118 118),Z4751,Z4751⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z988 u81 81),Z5317,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1853,Z5998,Z1853,Z1853⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6930 u75 75),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4965,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1215 32),Z5467,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R Z6242 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,Z7086,Z3035,Z3035⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5061,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1444 96),Z5665,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z6440,Z2295,Z2295⟩,⟨(R Z3261 u119 119),(R (R Z7372 u75 75) u118 118),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z724,Z5201,Z724,Z724⟩,⟨Z1624,Z5811,Z1624,Z1624⟩,⟨(R u48 Z2466 48),(R Z6773 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3712,(R Z7541 u118 118),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z159,Z4900,Z159,Z159⟩,⟨Z1021,Z5349,Z1021,Z1021⟩,⟨Z1899,Z6042,Z1899,Z1899⟩,⟨Z2852,Z6958,Z2852,Z2852⟩⟩,⟨⟨(R (R Z323 u3 3) u135 135),Z4983,(R (R Z323 u3 3) u135 135),(R (R Z323 u3 3) u135 135)⟩,⟨(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),Z5531,(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153),(R (R u25 (R (R Z1275 u9 9) u17 17) 25) u153 153)⟩,⟨(R u41 Z2142 41),(R Z6284 u75 75),(R u41 Z2142 41),(R u41 Z2142 41)⟩,⟨Z3078,(R Z7140 u118 118),Z3078,Z3078⟩⟩,⟨⟨(R Z591 u10 10),Z5077,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1500 85),Z5697,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R Z2342 u105 105),Z6608,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3339,Z7403,Z3339,Z3339⟩⟩,⟨⟨(R Z771 u75 75),Z5237,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1652 96),Z5834,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),Z6798,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3858,Z7602,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4924,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5375,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u98 Z1968 98),Z6096,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2962,Z7013,Z2962,Z2962⟩⟩,⟨⟨(R Z352 u69 69),Z5007,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u74 Z1353 74),Z5564,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2208,(R Z6332 u118 118),Z2208,Z2208⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7171,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5128,(R (R Z643 u9 9) u141 141),(R (R Z643 u9 9) u141 141)⟩,⟨(R u32 Z1535 32),Z5730,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),(R Z6682 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3454,Z7458,Z3454,Z3454⟩⟩,⟨⟨Z900,Z5262,Z900,Z900⟩,⟨Z1765,Z5861,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z6855,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3883,Z7631,Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z261,Z4940,Z261,Z261⟩,⟨(R Z1147 u118 118),Z5403,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2018,Z6148,Z2018,Z2018⟩,⟨Z2995,(R Z7060 u75 75),Z2995,Z2995⟩⟩,⟨⟨Z403,Z5034,Z403,Z403⟩,⟨(R Z1408 u89 89),Z5612,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2253 48),Z6393,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3181,(R Z7318 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R Z670 u69 69),Z5160,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1577 32),Z5772,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),Z6730,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3595,Z7487,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5284,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R Z1815 u97 97),Z5954,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2670,Z6887,Z2670,Z2670⟩,⟨Z4767,Z7796,Z4767,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z5330,Z993,Z993⟩,⟨(R u98 Z1858 98),(R Z6012 u118 118),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u55 Z2796 55),Z6937,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z300,Z4969,Z300,Z300⟩,⟨(R u32 Z1221 32),Z5482,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z6260 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3046,Z7092,Z3046,Z3046⟩⟩,⟨⟨Z519,Z5065,Z519,Z519⟩,⟨(R u96 Z1451 96),Z5669,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u41 Z2308 41),Z6448,(R u41 Z2308 41),(R u41 Z2308 41)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7383 u75 75) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z738,Z5206,Z738,Z738⟩,⟨(R u32 Z1632 32),Z5815,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2473 112),(R Z6778 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3739,(R Z7552 u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u132 132),Z4905,(R (R Z165 u3 3) u132 132),(R (R Z165 u3 3) u132 132)⟩,⟨Z1027,Z5357,Z1027,Z1027⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z6047,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z6966 u118 118),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z333,Z4993,Z333,Z333⟩,⟨Z1307,Z5542,Z1307,Z1307⟩,⟨(R u98 Z2179 98),(R Z6292 u75 75),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3087,Z7146,Z3087,Z3087⟩⟩,⟨⟨(R Z616 u75 75),Z5083,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u85 Z1512 85),Z5703,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2346 u105 105),Z6620,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3394,Z7409,Z3394,Z3394⟩⟩,⟨⟨(R Z775 u75 75),Z5247,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1656 96),Z5843,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2512 113),Z6809,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3862,(R Z7607 u118 118),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4928,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1113,Z5379,Z1113,Z1113⟩,⟨(R u55 Z1980 55),Z6110,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7024,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z360,Z5016,Z360,Z360⟩,⟨(R u25 Z1363 25),Z5581,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨Z2232,Z6344,Z2232,Z2232⟩,⟨Z3150,(R Z7299 u75 75),Z3150,Z3150⟩⟩,⟨⟨Z648,Z5138,Z648,Z648⟩,⟨(R u96 Z1549 96),Z5741,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),Z6704,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,(R Z7463 u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5266,(R (R (R Z908 u17 17) u50 50) u146 146),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5865,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2645,Z6861,Z2645,Z2645⟩,⟨Z4739,Z7773,Z4739,Z4739⟩⟩⟩,⟨⟨⟨Z265,Z4944,Z265,Z265⟩,⟨(R u55 Z1167 55),Z5412,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2026 u119 119),Z6160,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2999,(R Z7066 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z486 74),Z5043,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1412 u75 75) u89 89),Z5630,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2260 48),Z6398,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3208 u118 118),(R Z7326 u75 75),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z692 u10 10),Z5185,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1581 32),Z5785,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),Z6735,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3617,Z7495,Z3617,Z3617⟩⟩,⟨⟨Z967,Z5297,Z967,Z967⟩,⟨Z1826,Z5959,Z1826,Z1826⟩,⟨Z2674,Z6895,Z2674,Z2674⟩,⟨Z4774,Z7807,Z4774,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z4862,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1005,Z5337,Z1005,Z1005⟩,⟨Z1871,Z6024,Z1871,Z1871⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z6943,(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z309,Z4973,Z309,Z309⟩,⟨(R u96 Z1236 96),Z5498,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R Z6272 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3050,Z7099,Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5069,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1458 96),Z5683,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2315,Z6580,Z2315,Z2315⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7389 u75 75) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z742,Z5221,Z742,Z742⟩,⟨(R u96 Z1644 96),Z5825,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z6785,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3761,(R Z7558 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z176,Z4911,Z176,Z176⟩,⟨Z1031,Z5362,Z1031,Z1031⟩,⟨Z1934,Z6078,Z1934,Z1934⟩,⟨(R Z2892 u118 118),Z7001,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z343,Z4997,Z343,Z343⟩,⟨(R u25 Z1314 25),Z5546,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨(R u41 Z2191 41),Z6300,(R u41 Z2191 41),(R u41 Z2191 41)⟩,⟨Z3103,Z7151,Z3103,Z3103⟩⟩,⟨⟨Z622,Z5087,Z622,Z622⟩,⟨(R u32 Z1521 32),Z5710,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2351 48),Z6662,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3432,Z7417,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5253,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1750 98),Z5852,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2552 113),Z6815,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3874,(R Z7618 u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4932,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1121,Z5388,Z1121,Z1121⟩,⟨(R u55 Z1991 55),Z6116,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨Z2984,(R Z7029 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z379,Z5020,Z379,Z379⟩,⟨(R u25 Z1375 25),Z5585,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6366,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R Z3156 u117 117),(R Z7305 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z656,Z5144,Z656,Z656⟩,⟨(R u96 Z1559 96),Z5745,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z6713,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3515,(R Z7474 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z927,Z5270,Z927,Z927⟩,⟨Z1798,Z5870,Z1798,Z1798⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6873,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4747,Z7784,Z4747,Z4747⟩⟩⟩,⟨⟨⟨(R Z271 u134 134),Z4948,(R Z271 u134 134),(R Z271 u134 134)⟩,⟨(R u85 Z1186 85),Z5416,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2032 48),Z6168,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3018,Z7073,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z492 74),Z5050,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1419 32),Z5648,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),Z6416,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u55 Z3225 55),(R Z7331 u75 75),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R Z697 u10 10),Z5192,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1601 96),Z5794,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R Z6743 u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3654,Z7500,Z3654,Z3654⟩⟩,⟨⟨Z972,Z5303,Z972,Z972⟩,⟨Z1843,Z5969,Z1843,Z1843⟩,⟨Z2678,(R Z6917 u75 75),Z2678,Z2678⟩,⟨Z4779,Z7816,Z4779,Z4779⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z4793,Z7841,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R Z984 u81 81),Z5309,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1848 98),Z5980,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2750,(R Z6926 u75 75),Z2750,Z2750⟩⟩,⟨⟨Z293,Z4956,Z293,Z293⟩,⟨(R u32 Z1209 32),Z5459,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),(R Z6239 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3030,Z7080,Z3030,Z3030⟩⟩,⟨⟨(R u74 Z504 74),Z5057,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1431 32),Z5658,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),(R Z6430 u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3253,(R Z7368 u75 75),Z3253,Z3253⟩⟩,⟨⟨(R u74 Z715 74),Z5197,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1606 96),Z5807,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z6766 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3677,Z7537,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z155,Z4893,Z155,Z155⟩,⟨Z1017,Z5346,Z1017,Z1017⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),(R Z6037 u75 75),(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u55 Z2843 55),(R Z6954 u118 118),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z320,Z4978,Z320,Z320⟩,⟨(R u96 Z1245 96),Z5511,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57) u169 169),(R Z6281 u75 75),(R (R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57) u169 169),(R (R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57) u169 169)⟩,⟨Z3073,Z7106,Z3073,Z3073⟩⟩,⟨⟨Z574,Z5074,Z574,Z574⟩,⟨(R u25 Z1479 25),Z5694,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2336,Z6594,Z2336,Z2336⟩,⟨Z3333,(R Z7397 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z765,Z5230,Z765,Z765⟩,⟨(R u96 Z1649 96),Z5831,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),Z6792,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3828,Z7597,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z187,Z4921,Z187,Z187⟩,⟨Z1041,Z5368,Z1041,Z1041⟩,⟨(R u98 Z1957 98),Z6092,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2946,Z7008,Z2946,Z2946⟩⟩,⟨⟨(R Z348 u69 69),Z5002,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1349 74),Z5560,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u41 Z2203 41),Z6326,(R u41 Z2203 41),(R u41 Z2203 41)⟩,⟨Z3115,(R Z7164 u118 118),Z3115,Z3115⟩⟩,⟨⟨Z638,Z5107,Z638,Z638⟩,⟨(R u32 Z1532 32),Z5724,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),Z6672,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3439,Z7453,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5259,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5858,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2604 113),(R Z6851 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3879,(R Z7625 u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z256,Z4937,Z256,Z256⟩,⟨(R u85 Z1129 85),Z5394,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2010,Z6138,Z2010,Z2010⟩,⟨Z2991,(R Z7054 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z386,Z5031,Z386,Z386⟩,⟨Z1395,Z5603,Z1395,Z1395⟩,⟨(R u48 Z2247 48),(R Z6384 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,(R Z7314 u75 75),Z3175,Z3175⟩⟩,⟨⟨(R Z666 u69 69),Z5152,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1574 32),Z5760,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),Z6725,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3564,(R Z7481 u118 118),Z3564,Z3564⟩⟩,⟨⟨Z936,Z5276,Z936,Z936⟩,⟨(R Z1812 u97 97),Z5942,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2662,Z6883,Z2662,Z2662⟩,⟨Z4757,(R Z7790 u118 118),Z4757,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z4821,(R (R Z61 u10 10) u34 34),(R (R Z61 u10 10) u34 34)⟩,⟨Z989,Z5319,Z989,Z989⟩,⟨Z1854,Z6000,Z1854,Z1854⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z6931 u75 75),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R Z297 u69 69),Z4966,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1216 32),Z5470,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R Z6243 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3041,Z7087,Z3041,Z3041⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5062,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1445 96),Z5666,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u41 Z2300 41),Z6442,(R u41 Z2300 41),(R u41 Z2300 41)⟩,⟨(R Z3262 u119 119),(R Z7374 u75 75),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z735,Z5202,Z735,Z735⟩,⟨(R u32 Z1627 32),Z5812,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2467 48),(R (R Z6774 u75 75) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3715,Z7543,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z160,Z4901,Z160,Z160⟩,⟨Z1023,Z5353,Z1023,Z1023⟩,⟨(R (R Z1919 u69 69) u97 97),Z6043,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2853,Z6962,Z2853,Z2853⟩⟩,⟨⟨(R (R Z326 u3 3) u135 135),Z4985,(R (R Z326 u3 3) u135 135),(R (R Z326 u3 3) u135 135)⟩,⟨(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),Z5537,(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153),(R (R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57) u153 153)⟩,⟨(R (R Z2162 u10 10) u34 34),(R Z6286 u75 75),(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3080,Z7142,Z3080,Z3080⟩⟩,⟨⟨(R u74 Z605 74),Z5078,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1501 85),Z5698,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R Z2343 u105 105),(R Z6612 u118 118),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3341,Z7405,Z3341,Z3341⟩⟩,⟨⟨(R Z772 u75 75),Z5239,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1653 96),Z5835,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),Z6800,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3859,Z7603,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4925,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5376,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1974 u118 118),Z6100,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2965,Z7014,Z2965,Z2965⟩⟩,⟨⟨Z353,Z5013,Z353,Z353⟩,⟨(R Z1355 u89 89),Z5573,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2209,Z6338,Z2209,Z2209⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7293 u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5132,(R (R Z644 u9 9) u141 141),(R (R Z644 u9 9) u141 141)⟩,⟨(R u96 Z1546 96),Z5731,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),(R Z6684 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3455,Z7459,Z3455,Z3455⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5263,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z6857,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3885,Z7632,Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z262,Z4941,Z262,Z262⟩,⟨Z1148,Z5405,Z1148,Z1148⟩,⟨Z2021,(R Z6150 u118 118),Z2021,Z2021⟩,⟨Z2996,(R Z7062 u75 75),Z2996,Z2996⟩⟩,⟨⟨Z404,Z5035,Z404,Z404⟩,⟨(R (R Z1409 u75 75) u89 89),Z5615,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2254 48),Z6394,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,(R Z7319 u75 75),Z3182,Z3182⟩⟩,⟨⟨Z671,Z5164,Z671,Z671⟩,⟨(R u32 Z1578 32),Z5776,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R Z6732 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3614,Z7488,Z3614,Z3614⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5286,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1817 u97 97),Z5956,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2671,Z6888,Z2671,Z2671⟩,⟨Z4771,(R Z7803 u118 118),Z4771,Z4771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4846,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,Z5332,Z996,Z996⟩,⟨(R u98 Z1859 98),Z6018,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u55 Z2797 55),Z6938,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z303,Z4970,Z303,Z303⟩,⟨(R u96 Z1229 96),Z5487,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6262 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3047,Z7093,Z3047,Z3047⟩⟩,⟨⟨Z522,Z5066,Z522,Z522⟩,⟨(R u96 Z1452 96),Z5671,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u41 Z2312 41),Z6570,(R u41 Z2312 41),(R u41 Z2312 41)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7385 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z739,Z5211,Z739,Z739⟩,⟨(R u32 Z1633 32),Z5816,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2474 112),Z6779,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3758,Z7554,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z172,Z4907,Z172,Z172⟩,⟨Z1028,Z5358,Z1028,Z1028⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨(R (R Z2888 u118 118) u119 119),Z6968,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z334,Z4994,Z334,Z334⟩,⟨(R u25 Z1309 25),Z5543,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z6294,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3088,(R Z7147 u118 118),Z3088,Z3088⟩⟩,⟨⟨Z618,Z5084,Z618,Z618⟩,⟨(R Z1515 u89 89),Z5704,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2347 u105 105),Z6624,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3395,Z7410,Z3395,Z3395⟩⟩,⟨⟨Z777,Z5248,Z777,Z777⟩,⟨(R u96 Z1657 96),Z5846,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6810,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3863,Z7609,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4929,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1114,Z5380,Z1114,Z1114⟩,⟨Z1988,Z6113,Z1988,Z1988⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7025,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z374,Z5017,Z374,Z374⟩,⟨(R u25 Z1371 25),Z5582,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R Z2236 u105 105),Z6346,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3152 u117 117),(R Z7301 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z650,Z5141,Z650,Z650⟩,⟨(R u96 Z1556 96),Z5742,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),Z6708,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3510,Z7465,Z3510,Z3510⟩⟩,⟨⟨Z920,Z5267,Z920,Z920⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5866,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2646,Z6862,Z2646,Z2646⟩,⟨Z4741,Z7774,Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z266,Z4945,Z266,Z266⟩,⟨(R u85 Z1175 85),Z5413,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2027 u119 119),Z6162,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3005,(R Z7067 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z488 74),Z5044,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1413,Z5643,Z1413,Z1413⟩,⟨(R u48 Z2261 48),Z6400,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3210 u118 118),(R (R Z7327 u75 75) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R Z693 u10 10),Z5186,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1582 32),Z5786,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z6739,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3618,(R Z7496 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z968,Z5298,Z968,Z968⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨Z2675,(R Z6896 u118 118),Z2675,Z2675⟩,⟨Z4775,(R Z7810 u118 118),Z4775,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4865,Z141,Z141⟩,⟨Z1010,Z5340,Z1010,Z1010⟩,⟨Z1873,Z6026,Z1873,Z1873⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z6944,(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩⟩,⟨⟨Z310,Z4974,Z310,Z310⟩,⟨(R u96 Z1238 96),Z5502,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u41 Z2084 41),(R (R Z6273 u75 75) u118 118),(R u41 Z2084 41),(R u41 Z2084 41)⟩,⟨Z3051,Z7101,Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5070,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1466,Z5684,Z1466,Z1466⟩,⟨Z2319,(R Z6582 u118 118),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7390 u75 75) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z743,Z5222,Z743,Z743⟩,⟨(R u96 Z1645 96),Z5826,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),Z6787,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3762,(R Z7559 u118 118),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z177,Z4913,Z177,Z177⟩,⟨Z1035,Z5363,Z1035,Z1035⟩,⟨(R Z1950 u34 34),Z6080,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2921 113),Z7003,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z344,Z4998,Z344,Z344⟩,⟨(R u25 Z1316 25),Z5547,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u41 Z2193 41),Z6313,(R u41 Z2193 41),(R u41 Z2193 41)⟩,⟨Z3104,(R Z7158 u118 118),Z3104,Z3104⟩⟩,⟨⟨Z627,Z5092,Z627,Z627⟩,⟨(R u32 Z1522 32),Z5711,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2352 48),Z6664,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,(R Z7418 u118 118),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5254,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1752 98),Z5854,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6816,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,⟨Z3875,Z7620,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z247,Z4933,Z247,Z247⟩,⟨(R u85 Z1122 85),Z5389,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u55 Z1993 55),Z6118,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2985,(R Z7030 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z380,Z5021,Z380,Z380⟩,⟨(R u25 Z1376 25),Z5586,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R Z2240 u75 75),Z6368,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3157 u117 117),(R Z7306 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z657,Z5145,Z657,Z657⟩,⟨(R u96 Z1560 96),Z5746,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2401,(R Z6715 u75 75),Z2401,Z2401⟩,⟨Z3528,Z7476,Z3528,Z3528⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5271,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1799,Z5871,Z1799,Z1799⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6875 u118 118),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4748,Z7785,Z4748,Z4748⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z4949,(R Z272 u134 134),(R Z272 u134 134)⟩,⟨(R u85 Z1188 85),Z5417,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2039 48),(R Z6234 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7074,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u74 Z495 74),Z5051,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u32 Z1420 32),Z5649,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),Z6418,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u55 Z3228 55),(R Z7362 u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u74 Z702 74),Z5193,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1602 96),Z5798,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),Z6745,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3656,Z7531,Z3656,Z3656⟩⟩,⟨⟨Z979,Z5304,Z979,Z979⟩,⟨(R Z1844 u34 34),Z5970,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2679,(R Z6918 u75 75),Z2679,Z2679⟩,⟨Z4780,Z7817,Z4780,Z4780⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38733 ok38733)
