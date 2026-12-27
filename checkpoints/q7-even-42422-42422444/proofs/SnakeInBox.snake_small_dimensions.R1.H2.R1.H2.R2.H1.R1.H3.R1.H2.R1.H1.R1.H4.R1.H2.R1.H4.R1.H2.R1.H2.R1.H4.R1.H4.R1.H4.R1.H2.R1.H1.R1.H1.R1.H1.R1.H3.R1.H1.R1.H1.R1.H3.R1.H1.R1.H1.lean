import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35786 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3359103) (lf 747682203089190932) (lf 1138823)) (node (lf 11879653543) (lf 7527109338470707314718) (lf 11879653543) (lf 11879653543)) (node (lf 61028197556295) (lf 8855419052257054507084) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503521126143666798638) (lf 1157554860163170378) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 113809185431691) (lf 8043483061248158040088) (lf 135247849963540) (lf 113809185431691)) (node (lf 65424633159703) (lf 981877086199955496) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 107760797122568) (lf 1761367) (lf 1761367)) (node (lf 69827377979483) (lf 134148203380744) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7896026205551489900678) (lf 819738703118647320) (lf 108861986488346) (lf 7896026205551489900678)) (node (lf 4228309023) (lf 7600977388355065577518) (lf 4228309023) (lf 4228309023)) (node (lf 122610245001371) (lf 88521021014036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473689) (lf 945866977925742600) (lf 3473689) (lf 3473689))) (node (node (lf 52228882915343) (lf 8043564128240474112028) (lf 137452107808836) (lf 52228882915343)) (node (lf 8486466157489704943750) (lf 8855419040162426601526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925315) (lf 1157554857747251238) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 9224254819355742208012) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 131954482593904) (lf 1044926379994693652) (lf 13355835527)) (node (lf 15906218125) (lf 7896134291938117009438) (lf 15906218125) (lf 15906218125)) (node (lf 5436465225) (lf 981897976920883278) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 1157560359734657128) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 711652312329994264) (lf 107762206408726) (lf 7600842263877932630150)) (node (lf 8120639543) (lf 7600977387255553949740) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 725157614727577612) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732019293) (lf 10334978056) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 50031738724379) (lf 8855337958876459368472) (lf 9076689881661633511450) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 8855401021365870575662) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369941) (lf 141302814277652) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 639588116256112652) (lf 3227943) (lf 3227943))) (node (node (lf 122608365592727) (lf 837755301054070812) (lf 127557442535506) (lf 122608365592727)) (node (lf 127556839325892) (lf 8855364999165921312826) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621361844068098088) (lf 15839010924) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473761) (lf 747675606824828942) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13624254603) (lf 7379481334988652527632) (lf 16778215444) (lf 13624254603)) (node (lf 7583703085) (lf 8855220874082240544808) (lf 7583703085) (lf 7583703085)) (node (lf 133605092925651) (lf 117656200872022) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443654356) (lf 693631310173929480) (lf 16443654356) (lf 16443654356))) (node (node (lf 10403111059) (lf 6420241640352802766872) (lf 7748515298953851863062) (lf 10403111059)) (node (lf 94905178124558541550665754) (lf 94566456688684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385289) (lf 141296640311308) (lf 5973385289) (lf 5973385289)) (node (lf 2105473) (lf 1098969576328445960) (lf 2105473) (lf 2105473))) (node (node (lf 102815008776331) (lf 7896161310237346398232) (lf 135251071254566) (lf 102815008776331)) (node (lf 9445588753034933305504) (lf 8043618184630142189620) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 909815645481811990) (lf 8523604055) (lf 8523604055)) (node (lf 3309875) (lf 1062926485121302540) (lf 3309875) (lf 3309875))) (node (node (lf 12148121769) (lf 981870488995971100) (lf 137455329034356) (lf 12148121769)) (node (lf 120410416439435) (lf 102262903865402) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255299691) (lf 127554154201138) (lf 8255299691) (lf 8255299691)) (node (lf 3285391) (lf 1044913185855258638) (lf 3285391) (lf 3285391)))) (node (node (node (lf 95118293082253) (lf 954842293893496848) (lf 108859033698324) (lf 95118293082253)) (node (lf 168229171789875) (lf 7896107275837910876200) (lf 168229171789875) (lf 168229171789875)) (node (lf 46734814781461) (lf 141304022384673) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259798) (lf 882783596853706760) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47832447049751) (lf 6715425574329711493144) (lf 9076843001849941131286) (lf 47832447049751)) (node (lf 8389107765) (lf 819750798014988334) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 891801246435426318) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 111055640870920) (lf 3383707) (lf 3383707))) (node (node (lf 85835946946058649289785356) (lf 8855148809891132719132) (lf 13556596786) (lf 85835946946058649289785356)) (node (lf 1468220762757857351) (lf 8855337975369133785142) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 106390194915959185433296928) (lf 1157540563290570778) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178821) (lf 747674507313201164) (lf 3178821) (lf 3178821))) (node (node (lf 100616656707719) (lf 774706005782396958) (lf 891820485741428804) (lf 100616656707719)) (node (lf 100344827939109294114947084) (lf 981894677983346760) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873069) (lf 1157559257807093828) (lf 132507057873069) (lf 132507057873069)) (node (lf 3449251) (lf 9224434964440348983310) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 878288798956634136) (lf 891797393312530452) (lf 1597579)) (node (lf 128105521160359) (lf 837756400163045406) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197523471) (lf 1080976069077368908) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695761) (lf 1157560357721391178) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938927759) (lf 6420178589958019465240) (lf 84672461881366) (lf 96217938927759)) (node (lf 105015642742935) (lf 92367433433128) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 111061479538696) (lf 47834326425623) (lf 47834326425623)) (node (lf 13946306041455445884986) (lf 10066509832) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 48929945346057) (lf 7527109335172172431384) (lf 134150754304026) (lf 48929945346057)) (node (lf 8523341855) (lf 918829989951537198) (lf 8523341855) (lf 8523341855)) (node (lf 138003407790235) (lf 141298384551956) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244315) (lf 1044950569250865160) (lf 3244315) (lf 3244315))) (node (node (lf 52231030431767) (lf 7822230220953321111580) (lf 129755660517446) (lf 52231030431767)) (node (lf 57729796874311) (lf 100063880609846) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1157562554328760358) (lf 15638257863) (lf 15638257863)) (node (lf 3227987) (lf 9529622542) (lf 3227987) (lf 3227987)))) (node (node (node (lf 891803995751956615) (lf 684626316653428752) (lf 1107976775717404692) (lf 891803995751956615)) (node (lf 61027123585039) (lf 8855419026968287068190) (lf 61027123585039) (lf 61027123585039)) (node (lf 7583965261) (lf 113258154360910) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 1157560360003092588) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 6715371531134182948888) (lf 127553416003606) (lf 1187857)) (node (lf 8120639529) (lf 918828890305691692) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 141296639574028) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792889672658419772) (lf 945840589646282760) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1270064576834289691) (lf 8043699234030272217112) (lf 9003056027753991962650) (lf 1270064576834289691)) (node (lf 1564833) (lf 8855419035764380090414) (lf 1564833) (lf 1564833)) (node (lf 8389369885) (lf 141303619682324) (lf 8389369885) (lf 8389369885)) (node (lf 3408169) (lf 7748272099076415275020) (lf 3408169) (lf 3408169))) (node (node (lf 8191210140627843104918) (lf 8043699236229295472668) (lf 135254024044626) (lf 8191210140627843104918)) (node (lf 50033081294923) (lf 8855392020763685584954) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404841) (lf 16375881844) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162467) (lf 9529868302) (lf 3162467) (lf 3162467)))) (node (node (node (lf 909811796654784651) (lf 783705508455759888) (lf 127550328553492) (lf 909811796654784651)) (node (lf 11879702701) (lf 7379508369780556333096) (lf 11879702701) (lf 11879702701)) (node (lf 133604958691475) (lf 1080983765792981082) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443408564) (lf 882782497342062600) (lf 16443408564) (lf 16443408564))) (node (node (lf 1946361877) (lf 774702707247513624) (lf 8707754997987748134934) (lf 1946361877)) (node (lf 137451705696443) (lf 8855247898978539700270) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973286937) (lf 1125988426924900364) (lf 5973286937) (lf 5973286937)) (node (lf 1056881) (lf 13153894408) (lf 1056881) (lf 1056881))) (node (node (lf 8043492070650799079562) (lf 963853891597418520) (lf 8560172046994641551398) (lf 8043492070650799079562)) (node (lf 1728707) (lf 963869284760207412) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 1157554856673509398) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 1125976880844013580) (lf 3359031) (lf 3359031))) (node (node (lf 1474728) (lf 1080949680932519964) (lf 107759522054194) (lf 1474728)) (node (lf 8634058123378647646346) (lf 918844283468480584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726091) (lf 141303619682354) (lf 15906726091) (lf 15906726091)) (node (lf 3457393) (lf 8560172033800502018062) (lf 3457393) (lf 3457393)))) (node (node (node (lf 774704907479523466) (lf 1080943083862753296) (lf 111058056986644) (lf 774704907479523466)) (node (lf 11363464596172608782356) (lf 900812292907139112) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 102762974726246480931749908) (lf 141296773742600) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805122822326) (lf 1098956382188716040) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1252047979033116695) (lf 7822230218754297856024) (lf 9224434968838395494422) (lf 1252047979033116695)) (node (lf 12685107381) (lf 7822257252446690033710) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 1157540562485264398) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 7382384648) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736230924) (lf 6862945485923151052828) (lf 901170) (lf 85837127663781805736230924)) (node (lf 179226167328839) (lf 918834387863830582) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 1107974029354909722) (lf 1826977) (lf 1826977)) (node (lf 3260743) (lf 108861046964236) (lf 3260743) (lf 3260743))) (node (node (lf 127005875364007) (lf 8043564129339985739806) (lf 8560199086184591867974) (lf 127005875364007)) (node (lf 112713566560397) (lf 1080973870188331080) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957302050988) (lf 1157540566243360838) (lf 131957302050988) (lf 131957302050988)) (node (lf 3187075) (lf 747680004065902612) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 172041) (lf 900827138058944536) (lf 84669777526804) (lf 172041)) (node (lf 1417261) (lf 8043681222930297585694) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 112158642765900) (lf 122609439694991) (lf 122609439694991)) (node (lf 111225898279995991730552880) (lf 141301337931858) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113810124955787) (lf 7379409281792660979736) (lf 8707556839604143472662) (lf 113810124955787)) (node (lf 1107989974287311014) (lf 783720901618548780) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 141302814277640) (lf 119311441748167) (lf 119311441748167)) (node (lf 138004481663163) (lf 945838390622994440) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 101165808427158) (lf 8855274908481676066840) (lf 1044919782925025306) (lf 101165808427158)) (node (lf 12819292335) (lf 927837188803641390) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029609626) (lf 10804936724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391773) (lf 1099008059235991560) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614550765582) (lf 8043600157037493141532) (lf 137452242026566) (lf 86441664369572614550765582)) (node (lf 57729796874249) (lf 900822188377571386) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 13288874054) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 78072707710990) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899151881) (lf 702640715162943504) (lf 13288128532) (lf 4899151881)) (node (lf 96768768655502) (lf 1080950780041494558) (lf 96768768655502) (lf 96768768655502)) (node (lf 7583965201) (lf 1080980467258097748) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 141303753916526) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361882121) (lf 7600815246673852039192) (lf 135249997512726) (lf 44531361882121)) (node (lf 12416639129) (lf 954857687458938924) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 17248124940) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243729007) (lf 1107970178647539720) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 120407194837147) (lf 918817895323631640) (lf 9076861018447473901594) (lf 120407194837147)) (node (lf 1548449) (lf 1080959576134516782) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 747686058896179222) (lf 14832804045) (lf 14832804045)) (node (lf 3375405) (lf 747674506507747340) (lf 3375405) (lf 3375405))) (node (node (lf 270367) (lf 8043708243428550230044) (lf 135255500439656) (lf 270367)) (node (lf 1486246157188972619) (lf 963872583295090746) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 131957033582760) (lf 16778535034) (lf 131957033582760) (lf 131957033582760)) (node (lf 3309923) (lf 115458251046926) (lf 3309923) (lf 3309923)))) (node (node (node (lf 42333143965709) (lf 819734305474789392) (lf 137447141163028) (lf 42333143965709)) (node (lf 11879686313) (lf 8855256902879259574312) (lf 11879686313) (lf 11879686313)) (node (lf 133605361344659) (lf 131949717815408) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440148023) (lf 1098955282677071880) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5704458261) (lf 7379481339386699038744) (lf 8560199059796312801302) (lf 5704458261)) (node (lf 137451705688218) (lf 6863008546213539004462) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384921) (lf 725162012908371982) (lf 14564384921) (lf 14564384921)) (node (lf 3285391) (lf 15570108424) (lf 3285391) (lf 3285391))) (node (node (lf 8043618172539877081226) (lf 1080947481909264408) (lf 9224254833649393369126) (lf 8043618172539877081226)) (node (lf 1459212463857270853) (lf 981883683269722164) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 1157560354231730198) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 7748308127873434304524) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348211239) (lf 6715371534432717832222) (lf 1044950569250865202) (lf 1324087980348211239)) (node (lf 51132458688581) (lf 927851482857455688) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930667) (lf 891820489163980868) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277173) (lf 8560199055398266290190) (lf 3277173) (lf 3277173)))) (node (node (node (lf 918828892453732493) (lf 5829873772398985314328) (lf 1062964968028782612) (lf 918828892453732493)) (node (lf 16443220149) (lf 927833890268758056) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785989) (lf 141297310679048) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440295481) (lf 163848) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 118208171532435) (lf 6863008534118911098904) (lf 9224470997635414523926) (lf 118208171532435)) (node (lf 12685058205) (lf 837765196524503086) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 1157554856136638478) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522833) (lf 891820483057057800) (lf 3522833) (lf 3522833))) (node (node (lf 990895282853224602) (lf 6862963500321660567580) (lf 108864805060676) (lf 990895282853224602)) (node (lf 127008023060679) (lf 8855364996966898057270) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 17248337958) (lf 2105561) (lf 2105561)) (node (lf 3457353) (lf 9396142092) (lf 3457353) (lf 3457353))) (node (node (lf 1035927981128999046) (lf 8043591150937750011934) (lf 9076707920249398837318) (lf 1035927981128999046)) (node (lf 130306960629957) (lf 8855365009061525962828) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 1157554859894734918) (lf 69826572574827) (lf 69826572574827)) (node (lf 3309947) (lf 891795194289242132) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 565269) (lf 927851487487967304) (lf 882796790993436692) (lf 565269)) (node (lf 11879686285) (lf 8855355976573503766558) (lf 11879686285) (lf 11879686285)) (node (lf 113813011087502) (lf 963883578277150798) (lf 113813011087502) (lf 113813011087502)) (node (lf 140753663525040) (lf 1157554862176436328) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 113811198697607) (lf 7895918115857467949080) (lf 91269531746326) (lf 113811198697607)) (node (lf 1107989974220062870) (lf 8043618180232095678508) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415255) (lf 141303619682312) (lf 135804250415255) (lf 135804250415255)) (node (lf 138004414546106) (lf 1098960780235292680) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 118759605141657) (lf 7600959361861928157208) (lf 7748515301152875118618) (lf 118759605141657)) (node (lf 516145) (lf 8855392014166615818286) (lf 516145) (lf 516145)) (node (lf 6241869901) (lf 141300532297748) (lf 6241869901) (lf 6241869901)) (node (lf 3359007) (lf 1126034055449444360) (lf 3359007) (lf 3359007))) (node (node (lf 122606218076303) (lf 8043618171436002656284) (lf 13556891722) (lf 122606218076303)) (node (lf 128107668906183) (lf 918836586618650682) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 14094180434) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 7453160223793056235534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 711647914417700880) (lf 15838576660) (lf 40134926016521)) (node (lf 3288719405) (lf 7379481348182792060968) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 8855419057754612645974) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768820) (lf 1157562559563251828) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 82209907429036952849055752) (lf 8855193843688383250456) (lf 82470754467862) (lf 82209907429036952849055752)) (node (lf 1531963) (lf 981879285223211052) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 945844441829752844) (lf 1777753) (lf 1777753)) (node (lf 69827243663423) (lf 891803990382395400) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 120407060603019) (lf 8855364980474223640600) (lf 108862791794726) (lf 120407060603019)) (node (lf 2105529) (lf 95665968316462) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 88520752775190) (lf 6376087639) (lf 6376087639)) (node (lf 3506477) (lf 891789696731086860) (lf 3506477) (lf 3506477))) (node (node (lf 1319071) (lf 8855401011470265925660) (lf 16375513198) (lf 1319071)) (node (lf 129207314784459) (lf 981886981804605498) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 141300532297778) (lf 1925227) (lf 1925227)) (node (lf 3342697) (lf 135249460641806) (lf 3342697) (lf 3342697)))) (node (node (node (lf 112709673787531) (lf 900799098364952592) (lf 1098986069003108372) (lf 112709673787531)) (node (lf 16174686377) (lf 837761897989619752) (lf 16174686377) (lf 16174686377)) (node (lf 8929206032956583854226) (lf 141300398063649) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1684412239320891446) (lf 675618010907656200) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1237015) (lf 8043564126041450856472) (lf 8560235088593331830806) (lf 1237015)) (node (lf 4094124061) (lf 7896026214343152943150) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 10805690382) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 16509747208) (lf 3449251) (lf 3449251))) (node (node (lf 51129237069845) (lf 6346391615862070296604) (lf 1107976775717994534) (lf 51129237069845)) (node (lf 116561655931074) (lf 8043618185729653817398) (lf 116561655931074) (lf 116561655931074)) (node (lf 778321) (lf 10805788698) (lf 778321) (lf 778321)) (node (lf 3473729) (lf 9076473701182937939980) (lf 3473729) (lf 3473729))) (node (node (lf 161631833538599) (lf 8043537107742221467678) (lf 1108013059601662002) (lf 161631833538599)) (node (lf 59928551710733) (lf 963880279473832008) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 1044942876494856260) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342711) (lf 945833994456023054) (lf 3342711) (lf 3342711)))) (node (node (node (lf 43433863553039) (lf 6715317487938654404632) (lf 127550731649044) (lf 43433863553039)) (node (lf 30239992635415) (lf 963862687690440744) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406084) (lf 10804936712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445145505848) (lf 115454224007176) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6715326495144419672198) (lf 7822239225953552613400) (lf 747682207921127450) (lf 6715326495144419672198)) (node (lf 4228341807) (lf 8855337970971087274030) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 1107974028549603342) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 107759522054152) (lf 3293463) (lf 3293463))) (node (node (lf 17044242358287) (lf 774704906270769180) (lf 129755526299716) (lf 17044242358287)) (node (lf 8486466157489772093634) (lf 954863185017077814) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 909818394999078950) (lf 1925351) (lf 1925351)) (node (lf 3260747) (lf 882782497342373900) (lf 3260747) (lf 3260747))) (node (node (lf 57727649128457) (lf 8855256897381701435422) (lf 9224471026222716846154) (lf 57727649128457)) (node (lf 990904631520952460) (lf 954875279644983372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856700463) (lf 1157562556476244038) (lf 62129856700463) (lf 62129856700463)) (node (lf 3441021) (lf 82470754238484) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1204359) (lf 3383707) (lf 10334978068) (lf 1204359)) (node (lf 12416524455) (lf 7822257243650597011486) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 981896877275037772) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503584176538449985582) (lf 141300801060938) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 87420906365063) (lf 702645113209454616) (lf 1126034055449444372) (lf 87420906365063)) (node (lf 93696104730989123407757334) (lf 1080956277868068904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587159) (lf 141300398063624) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827377979451) (lf 135247849226248) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 7896026205551422750854) (lf 819738703387082776) (lf 127553684439066) (lf 7896026205551422750854)) (node (lf 8523341879) (lf 8043699246124900122670) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 84671052595220) (lf 138003407855819) (lf 138003407855819)) (node (lf 3490073) (lf 1062960569982205960) (lf 3490073) (lf 3490073))) (node (node (lf 52231030431771) (lf 8855220867485170778140) (lf 111063962566726) (lf 52231030431771)) (node (lf 1646665) (lf 981884782647132214) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 141298385141798) (lf 1990851) (lf 1990851)) (node (lf 3490125) (lf 9076707888363561631756) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 13087244408) (lf 1062940778772611092) (lf 11208417415)) (node (lf 1062952877965025420) (lf 8855364983772758523934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965263) (lf 1080977168320561230) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 1157562558757945448) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842271574581174410) (lf 711652312464211992) (lf 108861718052886) (lf 7600842271574581174410)) (node (lf 3825639449) (lf 7896125292435443646508) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1157503178955145228) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 84665750994952) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50031738740763) (lf 900803496411463704) (lf 8707809043382299934746) (lf 50031738740763)) (node (lf 1564861) (lf 963865985822670894) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 141303082745876) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 7231763265011608305676) (lf 3260711) (lf 3260711))) (node (node (lf 122608365592719) (lf 7600959364060951412764) (lf 129756465823826) (lf 122608365592719)) (node (lf 127557845983430) (lf 927843786141843514) (lf 127557845983430) (lf 127557845983430)) (node (lf 1621357445551554600) (lf 17248911468) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490145) (lf 8707610878401625505806) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10403045515) (lf 7600842263873569800208) (lf 107756703334420) (lf 10403045515)) (node (lf 3288670225) (lf 783718702192640040) (lf 3288670225) (lf 3288670225)) (node (lf 118211795902611) (lf 117656200904790) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443654324) (lf 747674506507681800) (lf 16443654324) (lf 16443654324))) (node (node (lf 14161207443) (lf 7379472332187444281368) (lf 7453376400973216923670) (lf 14161207443)) (node (lf 138001394393243) (lf 94566456721452) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 1157559254048997388) (lf 8120901717) (lf 8120901717)) (node (lf 1056895) (lf 1107976775717404680) (lf 1056895) (lf 1056895))) (node (node (lf 120407194820747) (lf 954846692342661144) (lf 137450094542886) (lf 120407194820747)) (node (lf 1614019) (lf 900818889976905780) (lf 1614019) (lf 1614019)) (node (lf 8523604047) (lf 1157540563022135318) (lf 8523604047) (lf 8523604047)) (node (lf 3326259) (lf 76973196083212) (lf 3326259) (lf 3326259))) (node (node (lf 12081004712) (lf 981870489130188828) (lf 137455463252086) (lf 12081004712)) (node (lf 8634058124478226456770) (lf 102263038083130) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960523) (lf 141302814277682) (lf 7449960523) (lf 7449960523)) (node (lf 3309935) (lf 1107963581577969678) (lf 3309935) (lf 3309935)))) (node (node (node (lf 112710479126669) (lf 954842294296150032) (lf 945866977925742612) (lf 112710479126669)) (node (lf 168229171806259) (lf 8043681228427855724584) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158293) (lf 88520081375240) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805928259766) (lf 891790796242665480) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1252030385236410391) (lf 7379508360984463310872) (lf 1062931982814380054) (lf 1252030385236410391)) (node (lf 4094009373) (lf 819750798149206062) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 1157533965415399438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 115454224252936) (lf 3211535) (lf 3211535))) (node (node (lf 85837127537679366701088780) (lf 711654511084814364) (lf 14093533234) (lf 85837127537679366701088780)) (node (lf 1468220762757857351) (lf 900819989085880374) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 1157552657918656538) (lf 1827037) (lf 1827037)) (node (lf 3162439) (lf 7231871351402665394188) (lf 3162439) (lf 3162439))) (node (node (lf 127005875314855) (lf 6862972508620426952734) (lf 9076707919149887209540) (lf 127005875314855)) (node (lf 100344827939109294114897932) (lf 981894678251782216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 1157560357318737988) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473785) (lf 1107963581578461198) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597587) (lf 878294296514854936) (lf 909811792090447892) (lf 1597587)) (node (lf 15637815465) (lf 837756400431480862) (lf 15637815465) (lf 15637815465)) (node (lf 100948774286038799349235726) (lf 1080976069211586636) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 1157562556744679498) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124972175) (lf 6641539518842936737816) (lf 693636809342795798) (lf 113810124972175)) (node (lf 135802505322663) (lf 92367433465896) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 141300800765960) (lf 65426781003799) (lf 65426781003799)) (node (lf 13946297033705294348346) (lf 82466727706632) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 84628054252200188107210772) (lf 7600896311467144855576) (lf 135250265948186) (lf 84628054252200188107210772)) (node (lf 12819325111) (lf 7822347324439237607470) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 1318932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 1062964968028782600) (lf 3277083) (lf 3277083))) (node (node (lf 86441664234464075638292494) (lf 810733703155580956) (lf 13288456262) (lf 86441664234464075638292494)) (node (lf 57729259986953) (lf 100064014827574) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1318962) (lf 15638257831) (lf 15638257831)) (node (lf 3277139) (lf 78068681179150) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677860873) (lf 5829873768000938803216) (lf 1125991174495322132) (lf 1677860873)) (node (lf 105015105872015) (lf 981871588239163422) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 113258154393678) (lf 5436448785) (lf 5436448785)) (node (lf 1126035163149394130) (lf 1126029660020228204) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 9346855575561) (lf 6862945483724127797272) (lf 129752439291926) (lf 9346855575561)) (node (lf 8120639513) (lf 918828890439909420) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 1157507577001721868) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658288700) (lf 1044919782924828680) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421711769747) (lf 8855355973274968883224) (lf 9076843004048964386842) (lf 87421711769747)) (node (lf 2105535) (lf 981880384332185646) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 141303753916436) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 8559928838321111941132) (lf 3424553) (lf 3424553))) (node (node (lf 8191210140627843104910) (lf 8855355975473992138780) (lf 137453047332946) (lf 8191210140627843104910)) (node (lf 12175328519692063703115) (lf 8043744288718243676218) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 128108608430249) (lf 17248977012) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195235) (lf 107761669537806) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1155085) (lf 7600878292670588829712) (lf 7382384660) (lf 1155085)) (node (lf 11879702697) (lf 7379517376979811090472) (lf 11879702697) (lf 11879702697)) (node (lf 133605361377491) (lf 119855089909850) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 945832893064773640) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 6641611576436974796824) (lf 891795196973989910) (lf 29139004497941)) (node (lf 1126004373065261210) (lf 810743598491795502) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 1157562552583929868) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 13288128520) (lf 2105585) (lf 2105585))) (node (node (lf 8043618172539944263826) (lf 981868290106933272) (lf 882796793812254758) (lf 8043618172539944263826)) (node (lf 1613893) (lf 8855419039062914973748) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 141297311399958) (lf 14967070927) (lf 14967070927)) (node (lf 3506487) (lf 6124994649384040972300) (lf 3506487) (lf 3506487))) (node (node (lf 1474732) (lf 85770363666460) (lf 1107993268392067122) (lf 1474732)) (node (lf 8634058124478159274122) (lf 918844283602698312) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 135250735710258) (lf 16846250187) (lf 16846250187)) (node (lf 3482023) (lf 882783599672721422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918820095555379338) (lf 79173159682064) (lf 1107996566926999572) (lf 918820095555379338)) (node (lf 11363716799950966136882) (lf 918826691416653864) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 102762974726248130400518164) (lf 10804690952) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1112522164304265398) (lf 1107963581577674760) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301511) (lf 7896017195049270280216) (lf 1107967979624972310) (lf 87421443301511)) (node (lf 12685107373) (lf 8043618181331607306286) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 1044923633766301710) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 134148203626504) (lf 3440913) (lf 3440913))) (node (node (lf 103914386186381) (lf 7379454319987958022172) (lf 16375513138) (lf 103914386186381)) (node (lf 118211393167559) (lf 918834387998048310) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 1157560354500165658) (lf 1810649) (lf 1810649)) (node (lf 3293511) (lf 111060070252556) (lf 3293511) (lf 3293511))) (node (node (lf 819750800968704134) (lf 8855220868584682405918) (lf 8707773038774536716358) (lf 819750800968704134)) (node (lf 130306960629963) (lf 109959485259848) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080994218401956012) (lf 1044943976006484038) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3219847) (lf 10066509844) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 565257) (lf 963877532842246168) (lf 1107970178647539732) (lf 565257)) (node (lf 1351112876781576204) (lf 900806794946347038) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 122609439662223) (lf 8043744299713359953998) (lf 122609439662223) (lf 122609439662223)) (node (lf 111225898279994892218925104) (lf 1157559258746617938) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113811198697611) (lf 7526983234382605828120) (lf 693636813369327638) (lf 113811198697611)) (node (lf 1107989974287310998) (lf 7822230229749414133804) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311441748119) (lf 141303082745864) (lf 119311441748119) (lf 119311441748119)) (node (lf 138004951548122) (lf 1044917583901540360) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 118757994471574) (lf 837753101628162072) (lf 1062934181702942746) (lf 118757994471574)) (node (lf 12819292319) (lf 927837189072076846) (lf 12819292319) (lf 12819292319)) (node (lf 9224362949183415074970) (lf 17247387668) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3440925) (lf 1108015258624950280) (lf 3440925) (lf 3440925))) (node (node (lf 87421577519247) (lf 819740902544556060) (lf 115462277578826) (lf 87421577519247)) (node (lf 99135754527527676485861384) (lf 900822188511789114) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1108013067185733798) (lf 17248600134) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3424597) (lf 1098956382188765198) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899282953) (lf 6862900443329807499280) (lf 13556596756) (lf 4899282953)) (node (lf 104465417232526) (lf 1080950780444147742) (lf 104465417232526) (lf 104465417232526)) (node (lf 1728595) (lf 116556555026516) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 137449758998638) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82208726765350394861289480) (lf 7822176175558769311768) (lf 137449020801046) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 963864886713696300) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 88520081686540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243728991) (lf 11140382728) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 102814874558611) (lf 7822347312344609701912) (lf 1125984577426145306) (lf 102814874558611)) (node (lf 2105533) (lf 1080959576402952238) (lf 2105533) (lf 2105533)) (node (lf 14832803997) (lf 1157516373765963798) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 9395404812) (lf 3391789) (lf 3391789))) (node (node (lf 270365) (lf 927827293601644572) (lf 15838593132) (lf 270365)) (node (lf 120410416455883) (lf 8855419042361449857082) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080992019110232232) (lf 17249026170) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3342691) (lf 127552879132686) (lf 3342691) (lf 3342691)))) (node (node (node (lf 42334217707533) (lf 8043618164838932889616) (lf 909834881834975252) (lf 42334217707533)) (node (lf 11879686289) (lf 819747499211669544) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056162730178) (lf 131949852033136) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69826975031351) (lf 1107962482066030600) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 46732801155093) (lf 7600842268271616311320) (lf 8707773012386257649686) (lf 46732801155093)) (node (lf 1548349) (lf 7379517380278345973806) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1157507577135939598) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 15838576648) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 83571206193176) (lf 891803993067012134) (lf 1286173)) (node (lf 117111747322053) (lf 1080962875072053300) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 1125988427595989014) (lf 14966972575) (lf 14966972575)) (node (lf 3375425) (lf 8559964867118130970636) (lf 3375425) (lf 3375425))) (node (node (lf 1324087980348211239) (lf 6862945487022662680606) (lf 1062964968028782642) (lf 1324087980348211239)) (node (lf 59928551710789) (lf 954873080219074632) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 1157533969039278148) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211639) (lf 8707773007988211138574) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1171471) (lf 6198808653873847435288) (lf 115456103563284) (lf 1171471)) (node (lf 134153036562613) (lf 954855488435683368) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704470319301) (lf 141298384551944) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077753) (lf 3355607048) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 118209782145171) (lf 7379517368183718068248) (lf 91269800181786) (lf 118209782145171)) (node (lf 12684992669) (lf 837765196658720814) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 88520216395790) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211543) (lf 909834881834975240) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939724) (lf 7527046286976412385308) (lf 111063828348996) (lf 8117414157133615939724)) (node (lf 118210990497927) (lf 927841586850152502) (lf 118210990497927) (lf 118210990497927)) (node (lf 1777825) (lf 141298384650278) (lf 1777825) (lf 1777825)) (node (lf 3539273) (lf 134149814779916) (lf 3539273) (lf 3539273))) (node (node (lf 1035927981531652230) (lf 7600878300367170224158) (lf 1062958371093446726) (lf 1035927981531652230)) (node (lf 121509793800333) (lf 927853681478058060) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929871) (lf 141300532625478) (lf 62129856929871) (lf 62129856929871)) (node (lf 3375485) (lf 909809593067159572) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1170973287853948936) (lf 1080973874818842696) (lf 891803990382395412) (lf 1170973287853948936)) (node (lf 15906250925) (lf 918821193455861790) (lf 15906250925) (lf 15906250925)) (node (lf 122059683872910) (lf 963883578411368526) (lf 122059683872910) (lf 122059683872910)) (node (lf 140753663492272) (lf 141302814326888) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 113811198828687) (lf 8043492068447412797464) (lf 747680008897871894) (lf 113811198828687)) (node (lf 1515577) (lf 837764097147093036) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 135250735710216) (lf 122609976631495) (lf 122609976631495)) (node (lf 1130536563082215610) (lf 1107967979624251400) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1269787) (lf 7822320290746845429784) (lf 9076680874462378754074) (lf 1269787)) (node (lf 499761) (lf 954858786567913518) (lf 499761) (lf 499761)) (node (lf 8389369947) (lf 111061479538708) (lf 8389369947) (lf 8389369947)) (node (lf 3490079) (lf 639588114242846732) (lf 3490079) (lf 3490079))) (node (node (lf 122608365592731) (lf 8855274910680699322396) (lf 134153975529546) (lf 122608365592731)) (node (lf 128107668906181) (lf 918836586887086138) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 17248698450) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375457) (lf 9076473702282449567758) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926082057) (lf 7895963147455695224848) (lf 901140) (lf 40134926082057)) (node (lf 3288719377) (lf 7600842277067709333544) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 1080981566367072342) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 1157562559697469558) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 792721505079378060) (lf 756688308335345688) (lf 1098960780235522070) (lf 792721505079378060)) (node (lf 34638576115739) (lf 1080958476622889004) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401685) (lf 1157540562351046668) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 909818389160312840) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073885339) (lf 927825094175735832) (lf 127554489745446) (lf 120409073885339)) (node (lf 1450145) (lf 95665968349230) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 141297310908438) (lf 6376087631) (lf 6376087631)) (node (lf 3162419) (lf 909804095509004300) (lf 3162419) (lf 3162419))) (node (node (lf 1319069) (lf 963856090620674076) (lf 16509747310) (lf 1319069)) (node (lf 120410282221707) (lf 1080966173204283450) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449976939) (lf 141300800766002) (lf 7449976939) (lf 7449976939)) (node (lf 3178861) (lf 137448483930126) (lf 3178861) (lf 3178861)))) (node (node (node (lf 95118293049483) (lf 900799098767605776) (lf 1107993268392067092) (lf 95118293049483)) (node (lf 32439284441139) (lf 837761898123837480) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206034056095482002) (lf 141300800765985) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1684415537855774774) (lf 747675606019325960) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 30238650343447) (lf 783709906099617816) (lf 8707809041183276679190) (lf 30238650343447)) (node (lf 8389107771) (lf 8043600166933097791534) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 17248141326) (lf 51133398278219) (lf 51133398278219)) (node (lf 3482023) (lf 16778215432) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025421) (lf 6862900449926877265948) (lf 1125991174495911974) (lf 33537051025421)) (node (lf 116561924366530) (lf 837769594571014198) (lf 116561924366530) (lf 116561924366530)) (node (lf 761937) (lf 17248239642) (lf 761937) (lf 761937)) (node (lf 3506497) (lf 6125012663782550487052) (lf 3506497) (lf 3506497))) (node (node (lf 100617059377319) (lf 6862963501421172195358) (lf 135247849963570) (lf 100617059377319)) (node (lf 44535388872717) (lf 963880279742267464) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408012) (lf 1157552660737228868) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3375481) (lf 1044913186258354190) (lf 3375481) (lf 3375481)))) (node (node (node (lf 43433863667727) (lf 6862891440528599253016) (lf 1126027458379579412) (lf 43433863667727)) (node (lf 65424633258023) (lf 8855419032465845207080) (lf 65424633258023) (lf 65424633258023)) (node (lf 990910679573217476) (lf 17247387656) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 113643749955257345633878072) (lf 127550328307720) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7895918115861830975622) (lf 7896026202248525037592) (lf 9076545766473557393434) (lf 7895918115861830975622)) (node (lf 4228341791) (lf 900815591039369262) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 1157560353694859278) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326231) (lf 1098986069003108360) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870935) (lf 6862972507520915324956) (lf 13154238532) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 8855401025763917086774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 1157536166049300518) (lf 1990887) (lf 1990887)) (node (lf 3293515) (lf 1044912086343630860) (lf 3293515) (lf 3293515))) (node (node (lf 10920724719606218145800) (lf 819742001653530654) (lf 9003074072938827055186) (lf 10920724719606218145800)) (node (lf 1062970472097464460) (lf 8855401037858544992332) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438324303) (lf 1157540566511796298) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473789) (lf 1098960780235292692) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 1597575) (lf 3506559) (lf 84665750994964) (lf 1597575)) (node (lf 15637749927) (lf 8043618172535514284062) (lf 15637749927) (lf 15637749927)) (node (lf 61028197556239) (lf 981896877409255500) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 1157559258209747018) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96216999387271) (lf 6198817661073102192664) (lf 1126035154961088532) (lf 96216999387271)) (node (lf 101717107859607) (lf 1080956278002286632) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641470487) (lf 108862456250376) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 137447140917256) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 13745439023113) (lf 819738703521300504) (lf 129752707727386) (lf 13745439023113)) (node (lf 4228243487) (lf 8855355985369596788782) (lf 4228243487) (lf 4228243487)) (node (lf 120410684874907) (lf 141297579147284) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 111058056986632) (lf 3522841) (lf 3522841))) (node (node (lf 34636696838159) (lf 783712105525526556) (lf 115462009143366) (lf 34636696838159)) (node (lf 57729259987013) (lf 1080963974181027894) (lf 57729259987013) (lf 57729259987013)) (node (lf 133056612319426) (lf 1157559255793827878) (lf 133056612319426) (lf 133056612319426)) (node (lf 3359055) (lf 675618010907705358) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 13087260796) (lf 91266847391764) (lf 13355901063)) (node (lf 1433647) (lf 927828393113272350) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1080977168588996686) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 141303082762348) (lf 16846348531) (lf 16846348531))) (node (node (lf 7600842271574581174406) (lf 6420223625954293252120) (lf 111060741341206) (lf 7600842271574581174406)) (node (lf 8120639541) (lf 8043699245025388494892) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 88520081440780) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 882790193923571720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1270046982769180699) (lf 900803496679899160) (lf 945840591525789722) (lf 1270046982769180699)) (node (lf 1564857) (lf 963865986091106350) (lf 1564857) (lf 1564857)) (node (lf 8389369933) (lf 10805428244) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 7305550241306580729868) (lf 3309863) (lf 3309863))) (node (node (lf 7010483411371519295630) (lf 8043681221830785957916) (lf 14093762642) (lf 7010483411371519295630)) (node (lf 127557845983428) (lf 927843786276061242) (lf 127557845983428) (lf 127557845983428)) (node (lf 1621361843598065704) (lf 1319022) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3514795) (lf 9076545759876487626766) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624270987) (lf 7822203192758487072784) (lf 108856349179924) (lf 13624270987)) (node (lf 7583703081) (lf 783718702461075496) (lf 7583703081) (lf 7583703081)) (node (lf 133605361361107) (lf 1080983765390327898) (lf 133605361361107) (lf 133605361361107)) (node (lf 134706416484532) (lf 9395339272) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 14161240211) (lf 7527046284777389129752) (lf 7748524306153106620438) (lf 14161240211)) (node (lf 138001528610971) (lf 6862999539014284247086) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973385241) (lf 1107974028415385612) (lf 5973385241) (lf 5973385241)) (node (lf 1056893) (lf 1125991174495322120) (lf 1056893) (lf 1056893))) (node (node (lf 120409073901723) (lf 8043744270026546003992) (lf 882796790993535014) (lf 120409073901723)) (node (lf 1630403) (lf 918833288486420532) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 1044923634303172630) (lf 6375989279) (lf 6375989279)) (node (lf 3391797) (lf 1098955282677137420) (lf 3391797) (lf 3391797))) (node (node (lf 12081004712) (lf 1080949680529866780) (lf 891820483057057842) (lf 12081004712)) (node (lf 8043708269824413548682) (lf 102263038115898) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255266891) (lf 141303082745906) (lf 8255266891) (lf 8255266891)) (node (lf 3408241) (lf 7305793436785970806798) (lf 3408241) (lf 3408241)))) (node (node (node (lf 112711552868493) (lf 981863892060422160) (lf 1044946171204288532) (lf 112711552868493)) (node (lf 1482805) (lf 900812292504485928) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 141296639508488) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928128694) (lf 945833992576417800) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1252047977422454807) (lf 7527082313574408159256) (lf 9003074039953478221846) (lf 1252047977422454807)) (node (lf 8389107757) (lf 7379535394676855488558) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 909815644944941070) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244303) (lf 127550328553480) (lf 3244303) (lf 3244303))) (node (node (lf 85837127663781805736280084) (lf 711654511353249820) (lf 15570108466) (lf 85837127663781805736280084)) (node (lf 179225630408775) (lf 900819989488533558) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 1157554856941944858) (lf 1827033) (lf 1827033)) (node (lf 3211591) (lf 9395650572) (lf 3211591) (lf 3211591))) (node (node (lf 127004935774343) (lf 7379481342685233922078) (lf 9003056050843736145988) (lf 127004935774343)) (node (lf 121509793849541) (lf 981894678385999944) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057627309) (lf 1157562556342026308) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506553) (lf 9224480000436622770190) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 106662426919046) (lf 878297595049787416) (lf 1044919782924828692) (lf 106662426919046)) (node (lf 15637881001) (lf 837756400565698590) (lf 15637881001) (lf 15637881001)) (node (lf 122609439695047) (lf 112158508515404) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129722499121) (lf 1157552661676752978) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 113811198713999) (lf 6715326495137909162008) (lf 7231817313704694988822) (lf 113811198713999)) (node (lf 135801968320663) (lf 8855220876281263800364) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907479) (lf 141301337702408) (lf 65427317907479) (lf 65427317907479)) (node (lf 13946306040904549089338) (lf 882787994900283400) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 84628054252200188107210760) (lf 7896044216647034552344) (lf 137449289236506) (lf 84628054252200188107210760)) (node (lf 12819325103) (lf 7896134300734210031662) (lf 12819325103) (lf 12819325103)) (node (lf 8191345281055680184474) (lf 1056788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293467) (lf 115456103563272) (lf 3293467) (lf 3293467))) (node (node (lf 86441664369572614550798358) (lf 810733703289798684) (lf 134153707094086) (lf 86441664369572614550798358)) (node (lf 57730333745221) (lf 100064014860342) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 2105394) (lf 16577781959) (lf 16577781959)) (node (lf 3293523) (lf 882783596853755918) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2751602697) (lf 6862891436130552741904) (lf 409620) (lf 2751602697)) (node (lf 855780697969049742) (lf 981871588507598878) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965257) (lf 963886876946251860) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 1157562559026380908) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 7379454317788934766616) (lf 10067230742) (lf 26939175854089)) (node (lf 12416639157) (lf 8855364991469339918380) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 1157509776025010188) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672121417788) (lf 1062934181702746120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87421711769739) (lf 918817894920978456) (lf 1062934181837635610) (lf 87421711769739)) (node (lf 1548473) (lf 981880384600621102) (lf 1548473) (lf 1548473)) (node (lf 14832853197) (lf 141304022384660) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 639588120282644492) (lf 3457321) (lf 3457321))) (node (node (lf 8191210140627843072142) (lf 918820094212669468) (lf 129757942218856) (lf 8191210140627843072142)) (node (lf 1486246156383649867) (lf 8855401027962940342330) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 132506789159081) (lf 16510099574) (lf 132506789159081) (lf 132506789159081)) (node (lf 3228003) (lf 108861181181966) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1946296333) (lf 7896026197850478526480) (lf 134148203626516) (lf 1946296333)) (node (lf 11879702673) (lf 7600878305864728363048) (lf 11879702673) (lf 11879702673)) (node (lf 120410953375891) (lf 119855224127578) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511255) (lf 1044912086343319560) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 46731190542357) (lf 6715398552731947221016) (lf 9002902903167637831702) (lf 46731190542357)) (node (lf 1126004373065261210) (lf 810743598760230958) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 88520215658510) (lf 14564384981) (lf 14564384981)) (node (lf 3219847) (lf 13556596744) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539944263818) (lf 1080947481506611224) (lf 9002893904764476096550) (lf 8043618172539944263818)) (node (lf 46734412161093) (lf 981883682867068980) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 1157559254720086038) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 82472767504396) (lf 3359035) (lf 3359035))) (node (node (lf 1368103) (lf 85770363699228) (lf 909835981346619442) (lf 1368103)) (node (lf 1679437) (lf 8855365006862502707272) (lf 1679437) (lf 1679437)) (node (lf 137454793089226) (lf 141303753916466) (lf 137454793089226) (lf 137454793089226)) (node (lf 3506545) (lf 9076680867865308987406) (lf 3506545) (lf 3506545)))) (node (node (node (lf 918828891648401546) (lf 79173293899792) (lf 1126010965704917012) (lf 918828891648401546)) (node (lf 11363716799950966136852) (lf 7896134297435675148328) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311307530437) (lf 17247141896) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 1125977980355592200) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118208171548823) (lf 8043591147639215128600) (lf 1125982378402889750) (lf 118208171548823)) (node (lf 12685107357) (lf 8855274920576303972398) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 1157552657113350158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457297) (lf 135247849472008) (lf 3457297) (lf 3457297))) (node (node (lf 121506572230797) (lf 8043537106642709839900) (lf 16509747250) (lf 121506572230797)) (node (lf 127007486189767) (lf 7822347328837284118582) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105565) (lf 1157562553523453978) (lf 2105565) (lf 2105565)) (node (lf 3342663) (lf 115458116829196) (lf 3342663) (lf 3342663))) (node (node (lf 1035927981531660455) (lf 6715425577628246376478) (lf 909835983762571334) (lf 1035927981531660455)) (node (lf 121509793849485) (lf 109959619477576) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307833036972) (lf 1157552660871446598) (lf 130307833036972) (lf 130307833036972)) (node (lf 3244411) (lf 82466727706644) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 172045) (lf 900827139535339566) (lf 11140382740) (lf 172045)) (node (lf 1351139265865973805) (lf 900806795349000222) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 122059683872966) (lf 8855401038958056620110) (lf 122059683872966) (lf 122059683872966)) (node (lf 132507057856689) (lf 1157560358258262098) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 96217938911367) (lf 7600770210677578252312) (lf 9002704744784033169430) (lf 96217938911367)) (node (lf 1107986675685179542) (lf 819749698637578284) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804250415303) (lf 10805428232) (lf 135804250415303) (lf 135804250415303)) (node (lf 138004951548090) (lf 1062931982679457800) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 972878685320454294) (lf 837753101896597528) (lf 84669777723418) (lf 972878685320454294)) (node (lf 12819226783) (lf 927837189206294574) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 107762944606228) (lf 1810525) (lf 1810525)) (node (lf 3473693) (lf 1126029657402867720) (lf 3473693) (lf 3473693))) (node (node (lf 105014032031895) (lf 7379535384781250838556) (lf 127556905664586) (lf 105014032031895)) (node (lf 119310502125765) (lf 8043699252721969889338) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 13557309514) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 6124994650483552600078) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541666230281) (lf 7379409277394614468624) (lf 14093533204) (lf 22541666230281)) (node (lf 855780697969049742) (lf 86869741076510) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 50033618231379) (lf 116556689244244) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 141304022384750) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 7895963151853741735960) (lf 1044917583901769750) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 8855419034664868462636) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 141296639819788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243728959) (lf 91262820859912) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 120407060603027) (lf 7896134288639582126104) (lf 11140481062) (lf 120407060603027)) (node (lf 1515697) (lf 1080959576537169966) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 10805755926) (lf 14832738461) (lf 14832738461)) (node (lf 3440941) (lf 76969169551372) (lf 3440941) (lf 3440941))) (node (node (lf 270361) (lf 8043735265026314502172) (lf 135255768875116) (lf 270361)) (node (lf 129206509478091) (lf 981886981401952314) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108541313192) (lf 141300398063666) (lf 128108541313192) (lf 128108541313192)) (node (lf 3178857) (lf 129751902421006) (lf 3178857) (lf 3178857)))) (node (node (node (lf 42334217805837) (lf 837748703984304144) (lf 1044942872669356052) (lf 42334217805837)) (node (lf 16174686381) (lf 819747499614322728) (lf 16174686381) (lf 16174686381)) (node (lf 8043744303020015894674) (lf 131949852065904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1684415537923154006) (lf 1125976880843948040) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 46732801187861) (lf 7822203197156533583896) (lf 909809595483504662) (lf 46732801187861)) (node (lf 4094124085) (lf 7600878309163263246382) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 1157509776159227918) (lf 14564368537) (lf 14564368537)) (node (lf 3391749) (lf 901128) (lf 3391749) (lf 3391749))) (node (node (lf 15944730714125) (lf 83571340410904) (lf 909818391576526886) (lf 15944730714125)) (node (lf 954875284611965122) (lf 98964503199796) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1004422578034032798) (lf 1157562553255018518) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408193) (lf 8707538819708075819020) (lf 3408193) (lf 3408193))) (node (node (lf 161631296618535) (lf 7379454321087469649950) (lf 115456103563314) (lf 161631296618535)) (node (lf 42336231399437) (lf 8043744296414825070664) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 1157536168062566468) (lf 68727060930605) (lf 68727060930605)) (node (lf 3252619) (lf 9224281842053018107918) (lf 3252619) (lf 3252619)))) (node (node (node (lf 25840603766799) (lf 6420169582758764707864) (lf 1098993765584617492) (lf 25840603766799)) (node (lf 1499191) (lf 8855401018067335692328) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1318920) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528305946681) (lf 107756703088648) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118209782210711) (lf 7527091320773662916632) (lf 747682203894595610) (lf 118209782210711)) (node (lf 1564735) (lf 7600959373956556062766) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 141296774529038) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227927) (lf 1044942872669356040) (lf 3227927) (lf 3227927))) (node (node (lf 990895282853224588) (lf 8043555121041219354652) (lf 115461874925636) (lf 990895282853224588)) (node (lf 127007083520135) (lf 927841587252805686) (lf 127007083520135) (lf 127007083520135)) (node (lf 1153043565163249824) (lf 1157532867514368038) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3195211) (lf 135249326424076) (lf 3195211) (lf 3195211))) (node (node (lf 1384489) (lf 7896026205547059920926) (lf 1062960570116702282) (lf 1384489)) (node (lf 130305886822541) (lf 927853681746493516) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 1157559257941311558) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391869) (lf 1044917583901540372) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 10134610055) (lf 112163273293900) (lf 909818389160312852) (lf 10134610055)) (node (lf 12684992653) (lf 918821193724297246) (lf 12684992653) (lf 12684992653)) (node (lf 122059683840142) (lf 8855419053356566134862) (lf 122059683840142) (lf 122059683840142)) (node (lf 1153054011597586608) (lf 1157559260223012968) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 6420178585566483398790) (lf 8855148807692109463576) (lf 9224119716864478986262) (lf 6420178585566483398790)) (node (lf 3825655861) (lf 7527172396562072010796) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068499) (lf 141303753916424) (lf 135804653068499) (lf 135804653068499)) (node (lf 1130536563082215610) (lf 1125982378402168840) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 32437673631771) (lf 7896107267041817853976) (lf 8560181047596826542106) (lf 32437673631771)) (node (lf 1056829) (lf 954858786836348974) (lf 1056829) (lf 1056829)) (node (lf 6241869853) (lf 141300800765972) (lf 6241869853) (lf 6241869853)) (node (lf 3522847) (lf 6124958620587021942796) (lf 3522847) (lf 3522847))) (node (node (lf 105014031999119) (lf 837755300651417628) (lf 135253487173706) (lf 105014031999119)) (node (lf 1044953874296258756) (lf 918836587021303866) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66527500509225) (lf 15570575464) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 84671925010446) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597722763) (lf 756683910691487760) (lf 16375513108) (lf 9597722763)) (node (lf 7583703087) (lf 7895990182247599030312) (lf 7583703087) (lf 7583703087)) (node (lf 185823505596499) (lf 1080981566769725526) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407238955171892) (lf 639588113840177160) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 96767761850510) (lf 756688308603781144) (lf 1107967979624480790) (lf 96767761850510)) (node (lf 67624193450035) (lf 1080958477025542188) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901719) (lf 1157552656979132428) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186097745982) (lf 945847186716147720) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 102815008776339) (lf 927825094444171288) (lf 129753513033766) (lf 102815008776339)) (node (lf 2105521) (lf 7896026217641687826484) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 891801246972297238) (lf 8523604059) (lf 8523604059)) (node (lf 3195187) (lf 945832893064839180) (lf 3195187) (lf 3195187))) (node (node (lf 1319065) (lf 8855419025868775440412) (lf 16778215534) (lf 1319065)) (node (lf 129206375243915) (lf 1080966173472718906) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255283307) (lf 115459526115378) (lf 8255283307) (lf 8255283307)) (node (lf 3211631) (lf 882783596854001678) (lf 3211631) (lf 3211631)))) (node (node (node (lf 112710479093899) (lf 918813497277120528) (lf 1126007667169984532) (lf 112710479093899)) (node (lf 1378133375436881971) (lf 7600959370658021179432) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1744981) (lf 141303082745889) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 9529573384) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836387863) (lf 783709906368053272) (lf 945838392502534166) (lf 47830836387863)) (node (lf 4094074925) (lf 8855256906177794457646) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 88520215904270) (lf 67626206978123) (lf 67626206978123)) (node (lf 3514795) (lf 107756703334408) (lf 3514795) (lf 3514795))) (node (node (lf 51129237069837) (lf 7526983236581629083676) (lf 13153894450) (lf 51129237069837)) (node (lf 1630279) (lf 837769594705231926) (lf 1630279) (lf 1630279)) (node (lf 1056861) (lf 1157532866709061658) (lf 1056861) (lf 1056861)) (node (lf 3522881) (lf 84671790792716) (lf 3522881) (lf 3522881))) (node (node (lf 96218610196615) (lf 7527046288075924013086) (lf 137447141654578) (lf 96218610196615)) (node (lf 59928551661581) (lf 963880279876485192) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749316948012) (lf 1157554859760517188) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3408249) (lf 9076842997451894620174) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1216014783430770703) (lf 7379400274593406222360) (lf 1108015258624950292) (lf 1216014783430770703)) (node (lf 65424633258007) (lf 981877085797302312) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269854716114) (lf 107756703195144) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2056315) (lf 129749619998728) (lf 2056315) (lf 2056315))) (node (node (lf 7896026205551489900690) (lf 8043600154838469885976) (lf 10335174682) (lf 7896026205551489900690)) (node (lf 8523341883) (lf 900815591307804718) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 1157562552718147598) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408153) (lf 1107993268392067080) (lf 3408153) (lf 3408153))) (node (node (lf 52228882915351) (lf 7600842270470639566876) (lf 134153572876356) (lf 52228882915351)) (node (lf 8486430125394151096454) (lf 963870383869182006) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 1157540564095877158) (lf 1892547) (lf 1892547)) (node (lf 3342667) (lf 1098955282677383180) (lf 3342667) (lf 3342667))) (node (node (lf 89464347826477860678582280) (lf 819742002056183838) (lf 1126029657402884204) (lf 89464347826477860678582280)) (node (lf 1062970472097415308) (lf 963882478497087564) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438094895) (lf 1044946175029739594) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506557) (lf 1107967979624251412) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 1204363) (lf 3539327) (lf 882790193923571732) (lf 1204363)) (node (lf 128104984289447) (lf 8855274911780210950174) (lf 128104984289447) (lf 128104984289447)) (node (lf 61029271330887) (lf 1080976068808933452) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856946257) (lf 1107996569813041226) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113809185431687) (lf 6346391613663047041048) (lf 6125012669280108625942) (lf 113809185431687)) (node (lf 135802102669479) (lf 92367299215400) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 141300532297736) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827243499579) (lf 747680004065902600) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 48929945346069) (lf 7379535382582227583000) (lf 10335666202) (lf 48929945346069)) (node (lf 8523341871) (lf 918829989817319470) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855771) (lf 91270269943828) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195163) (lf 1107996566926999560) (lf 3195163) (lf 3195163))) (node (node (lf 52228882882575) (lf 6862999529118679597084) (lf 127556637229126) (lf 52228882882575)) (node (lf 40136939708425) (lf 1080963974583681078) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1157560355305472038) (lf 16577798375) (lf 16577798375)) (node (lf 3195219) (lf 747675606019375118) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13356032135) (lf 7600743184681767469072) (lf 1098969576328445972) (lf 13356032135)) (node (lf 61026049777679) (lf 954849990877544478) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 1080977168723214414) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 1157559260491448428) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842271574514024582) (lf 6641584554839210524696) (lf 115458787917846) (lf 7600842271574514024582)) (node (lf 3825541145) (lf 918828890037256236) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 76974471151628) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329366077) (lf 909811792090447880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1270064576834273307) (lf 900803496814116888) (lf 9002956948562189631514) (lf 1270064576834273307)) (node (lf 1564849) (lf 963865986225324078) (lf 1564849) (lf 1564849)) (node (lf 6241755165) (lf 17247879188) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 7453124193896525578252) (lf 3326247) (lf 3326247))) (node (node (lf 8191075032088930599054) (lf 900805695837372444) (lf 134154512400466) (lf 8191075032088930599054)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 2105454) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539297) (lf 9224119712466432475150) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13624369291) (lf 8855220860888101011472) (lf 111055640870932) (lf 13624369291)) (node (lf 7583703057) (lf 783718702595293224) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 1080983765658763354) (lf 120410819158163) (lf 120410819158163)) (node (lf 134706416484532) (lf 76969169485832) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 115459056910483) (lf 7600833261072361553944) (lf 8560181045397803286550) (lf 115459056910483)) (node (lf 104466222637210) (lf 7822230230848925761582) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901705) (lf 1157560353560641548) (lf 8120901705) (lf 8120901705)) (node (lf 1056889) (lf 409608) (lf 1056889) (lf 1056889))) (node (node (lf 6862900449933387776138) (lf 963853891194765336) (lf 91266847490086) (lf 6862900449933387776138)) (node (lf 1663171) (lf 8855364995867386429492) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 1157552657650221078) (lf 8523603999) (lf 8523603999)) (node (lf 3424565) (lf 1107962482066096140) (lf 3424565) (lf 3424565))) (node (node (lf 1409192) (lf 1080949680798302236) (lf 909834881834975282) (lf 1409192)) (node (lf 8634004080183119200394) (lf 8855355999663247949896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 134151224066098) (lf 16846266603) (lf 16846266603)) (node (lf 3441009) (lf 7453367389375915655182) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112711552966797) (lf 1080943083460100112) (lf 1062960569982205972) (lf 112711552966797)) (node (lf 64324987412501) (lf 900812292772921384) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 88520215609352) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1112522164304265398) (lf 1044913185854963720) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1252047979033067543) (lf 7600869289869380583448) (lf 9076861016248450646038) (lf 1252047979033067543)) (node (lf 8389107741) (lf 7600896323561772761134) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 1157536164438687758) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 129749620244488) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663781805736280076) (lf 711654511487467548) (lf 15838576690) (lf 85837127663781805736280076)) (node (lf 179226167279687) (lf 8855355989767643299894) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 141297579835418) (lf 2105567) (lf 2105567)) (node (lf 3227975) (lf 107761535320076) (lf 3227975) (lf 3227975))) (node (node (lf 100617059360903) (lf 7600842271570151194654) (lf 9224434994127162933316) (lf 100617059360903)) (node (lf 130305886871749) (lf 1080973870054113352) (lf 130305886871749) (lf 130305886871749)) (node (lf 131957302051020) (lf 1157536168196784198) (lf 131957302051020) (lf 131957302051020)) (node (lf 3539321) (lf 693636807732150292) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 106505) (lf 878301993096364056) (lf 1062934181702746132) (lf 106505)) (node (lf 1044936280432255142) (lf 7600959365160463040542) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 113813078204559) (lf 112158642733132) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 1157554860700041298) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 96217938911371) (lf 6862900447727854010392) (lf 8559982887014198624278) (lf 96217938911371)) (node (lf 855785096552431766) (lf 783720901484331052) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426780905495) (lf 127554154201096) (lf 65426780905495) (lf 65426780905495)) (node (lf 138005018534075) (lf 909809593067159560) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 84628054252200188107194376) (lf 8043618169236979400728) (lf 891797393312727066) (lf 84628054252200188107194376)) (node (lf 12819325087) (lf 8855364992568851546158) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675162) (lf 2105364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375389) (lf 1126027458379579400) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614550798350) (lf 7896026204447548293148) (lf 135253218738246) (lf 86441664369572614550798350)) (node (lf 57729259970569) (lf 8043681238323460374586) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 17248583748) (lf 16577781927) (lf 16577781927)) (node (lf 3342675) (lf 909805195020632078) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4899086345) (lf 8043483056850111528976) (lf 13153894420) (lf 4899086345)) (node (lf 104465417232550) (lf 981871588641816606) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436416017) (lf 981901275455766612) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 141303619682414) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361898505) (lf 7527028270378879615000) (lf 134150485868566) (lf 44531361898505)) (node (lf 12416639145) (lf 927836089694666796) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 1157516373094875148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792886373586534460) (lf 84669777526792) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102815008792731) (lf 918817895189413912) (lf 9003074042152501477402) (lf 102815008792731)) (node (lf 1548465) (lf 981880384734838830) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 1157509776696098838) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 9076437672385918910476) (lf 3522857) (lf 3522857))) (node (node (lf 1318945) (lf 918820094346887196) (lf 15570157672) (lf 1318945)) (node (lf 1486246157188956235) (lf 963872583160873018) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 131957033582792) (lf 17248993398) (lf 131957033582792) (lf 131957033582792)) (node (lf 3260771) (lf 111060204470286) (lf 3260771) (lf 3260771)))) (node (node (node (lf 24740957921293) (lf 819734305072136208) (lf 135247849472020) (lf 24740957921293)) (node (lf 16174686383) (lf 7896026211044618059816) (lf 16174686383) (lf 16174686383)) (node (lf 133605092909203) (lf 119855224160346) (lf 133605092909203) (lf 133605092909203)) (node (lf 69827109511223) (lf 76973196017672) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3556974613) (lf 6862972505321892069400) (lf 9076689879462610255894) (lf 3556974613)) (node (lf 137451571470490) (lf 810743598894448686) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564384969) (lf 141296773791758) (lf 14564384969) (lf 14564384969)) (node (lf 3252619) (lf 14093533192) (lf 3252619) (lf 3252619))) (node (node (lf 8043618171440365453450) (lf 1080947481775046680) (lf 9076680881059448520742) (lf 8043618171440365453450)) (node (lf 5167980613) (lf 981883683135504436) (lf 5167980613) (lf 5167980613)) (node (lf 14967038159) (lf 1107974029086474262) (lf 14967038159) (lf 14967038159)) (node (lf 3506491) (lf 7453160222693544607756) (lf 3506491) (lf 3506491))) (node (node (lf 30239724216359) (lf 6641584558137745408030) (lf 945864778902454322) (lf 30239724216359)) (node (lf 59928820162635) (lf 927851482454802504) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 141304022384690) (lf 1941613) (lf 1941613)) (node (lf 3178869) (lf 9224254820455253835790) (lf 3178869) (lf 3178869)))) (node (node (node (lf 918828892453707914) (lf 79173293932560) (lf 1044950569250865172) (lf 918828892453707914)) (node (lf 16443187381) (lf 8855364989270316662824) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771155) (lf 88520752545800) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440295513) (lf 91262015406088) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 100615985488019) (lf 810731503863889944) (lf 9076897045045469675542) (lf 100615985488019)) (node (lf 12685058221) (lf 837765196256067630) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357895706) (lf 1062938032275816462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490065) (lf 137447141163016) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730843) (lf 756690507761254428) (lf 16778215474) (lf 121508719730843)) (node (lf 113812943986823) (lf 7896134305132256542774) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810593) (lf 11141390374) (lf 1810593) (lf 1810593)) (node (lf 3424585) (lf 127552744914956) (lf 3424585) (lf 3424585))) (node (node (lf 1035923583082487942) (lf 7896017198347805163550) (lf 9002920943954426413126) (lf 1035923583082487942)) (node (lf 130305886871693) (lf 109959619510344) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957301805228) (lf 1062958374515998790) (lf 131957301805228) (lf 131957301805228)) (node (lf 3277179) (lf 882787994900283412) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 565261) (lf 107214598553654) (lf 91262820859924) (lf 565261)) (node (lf 11068532865974057410572) (lf 8043699237328807100446) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 999912930287337614) (lf 963883578008715342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011597586608) (lf 1157562557281550418) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 113810124955783) (lf 7822131139562495524888) (lf 9076491721079005593622) (lf 113810124955783)) (node (lf 9076653869361651826838) (lf 7527109346167288709164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 17247879176) (lf 119311441649815) (lf 119311441649815)) (node (lf 138004951417018) (lf 82470754238472) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 972878685320454294) (lf 837753102030815256) (lf 1107970178647736346) (lf 972878685320454294)) (node (lf 860289795624386718) (lf 8043735274921919152174) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241869909) (lf 141300398063636) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 135247849963528) (lf 3490077) (lf 3490077))) (node (node (lf 105014032031887) (lf 7527109337371195686940) (lf 129755928952906) (lf 105014032031887)) (node (lf 128106595147973) (lf 8855355991966666555450) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 17248632906) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490139) (lf 82472901722126) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852274697) (lf 8043492064049366286352) (lf 15570108436) (lf 40133852274697)) (node (lf 104465350049934) (lf 86869875327006) (lf 104465350049934) (lf 104465350049934)) (node (lf 1522266157846528083) (lf 116556689277012) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768852) (lf 1157560360539963508) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82209907429036952849072136) (lf 8043537104443686584344) (lf 1062931982679687190) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 981879285088993324) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 1157536164304470028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243663455) (lf 882796790993436680) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 102814874558603) (lf 8043708241229526974488) (lf 107763280150566) (lf 102814874558603)) (node (lf 1515681) (lf 95665834098734) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 17248206870) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 882782497342128140) (lf 3457325) (lf 3457325))) (node (node (lf 270353) (lf 954848891365916700) (lf 137454792163436) (lf 270353)) (node (lf 113813212455051) (lf 981886981670387770) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957033337000) (lf 108862456250418) (lf 131957033337000) (lf 131957033337000)) (node (lf 3211625) (lf 9530359822) (lf 3211625) (lf 3211625)))) (node (node (node (lf 95117487743115) (lf 7600959357463881646096) (lf 107759522054164) (lf 95117487743115)) (node (lf 11879653521) (lf 8043618178033072422952) (lf 11879653521) (lf 11879653521)) (node (lf 8929188018558074372242) (lf 8456732792) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1684415537923153974) (lf 78066667864072) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 5704687637) (lf 7895990173451506008088) (lf 9076707893861119770646) (lf 5704687637)) (node (lf 4094124077) (lf 7822239238048180518958) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1157516373229092878) (lf 14564270233) (lf 14564270233)) (node (lf 3416479) (lf 16375513096) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 83571340443672) (lf 9224281855247157641254) (lf 33537051025429)) (node (lf 112163609419970) (lf 98964503232564) (lf 112163609419970) (lf 112163609419970)) (node (lf 778333) (lf 1157516374034399258) (lf 778333) (lf 778333)) (node (lf 3440961) (lf 675616917301673996) (lf 3440961) (lf 3440961))) (node (node (lf 161631833489447) (lf 7895963155152276619294) (lf 1098993765584617522) (lf 161631833489447)) (node (lf 59929625469003) (lf 8855401035659521736776) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 1157540566109143108) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277175) (lf 8560235084195285319694) (lf 3277175) (lf 3277175)))) (node (node (node (lf 43432789811215) (lf 6641530511643681980440) (lf 1126015363751493652) (lf 43432789811215)) (node (lf 31339772796951) (lf 963862687287787560) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 2105352) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950812216) (lf 108856348934152) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782145159) (lf 7600878297068635340824) (lf 7231871359099246788634) (lf 118209782145159)) (node (lf 4228341815) (lf 7822320302841473335342) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 1157559254183215118) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277079) (lf 1062957271447273480) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 774704906136551452) (lf 127556503011396) (lf 1302559)) (node (lf 118211393151111) (lf 8855392018564662329398) (lf 118211393151111) (lf 118211393151111)) (node (lf 2900074) (lf 1157533967026012198) (lf 2900074) (lf 2900074)) (node (lf 3244363) (lf 137448349712396) (lf 3244363) (lf 3244363))) (node (node (lf 57727112241161) (lf 8043600158137004769310) (lf 9224434997425697816650) (lf 57727112241161)) (node (lf 1062970472097464516) (lf 954875279510765644) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574767) (lf 1157560357452955718) (lf 69826572574767) (lf 69826572574767)) (node (lf 3416479) (lf 1062931982679457812) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 11208351879) (lf 131954482577520) (lf 945847186716147732) (lf 11208351879)) (node (lf 15906349229) (lf 918821193858514974) (lf 15906349229) (lf 15906349229)) (node (lf 5436465229) (lf 981897976518230094) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 1108013062487457896) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600770206283894702214) (lf 711652312061558808) (lf 10066739222) (lf 7600770206283894702214)) (node (lf 3825655833) (lf 900814491930394668) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 141304022384648) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732084845) (lf 747682203089190920) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 50029859676187) (lf 8043681219631762702360) (lf 9002902905366661087258) (lf 50029859676187)) (node (lf 466993) (lf 954858786970566702) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 141301337702420) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 78074720927756) (lf 3211559) (lf 3211559))) (node (node (lf 122606218043535) (lf 837755300919853084) (lf 137452510462026) (lf 122606218043535)) (node (lf 118760746303684) (lf 8043708259921224646714) (lf 118760746303684) (lf 118760746303684)) (node (lf 1621361844068098120) (lf 17248878696) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3440993) (lf 91268994875406) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10403029131) (lf 774698309201002512) (lf 16509747220) (lf 10403029131)) (node (lf 3288702993) (lf 8043564134837543878696) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 117656066654294) (lf 120410953392339) (lf 120410953392339)) (node (lf 134706483601589) (lf 76967156219912) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 96767761850508) (lf 756688308737998872) (lf 1125982378402398230) (lf 96767761850508)) (node (lf 67623924949019) (lf 94566322470956) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 1157554856002420748) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711701987074490430) (lf 91266847391752) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 120407194820755) (lf 927825094578389016) (lf 11140972582) (lf 120407194820755)) (node (lf 2105505) (lf 819754096684089396) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1157533965952270358) (lf 6376087583) (lf 6376087583)) (node (lf 3277107) (lf 1044912086343385100) (lf 3277107) (lf 3277107))) (node (node (lf 1319057) (lf 981870488727535644) (lf 135256305746036) (lf 1319057)) (node (lf 129207314800843) (lf 1080966173606936634) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 141301337702450) (lf 7315742795) (lf 7315742795)) (node (lf 3244399) (lf 909805195020877838) (lf 3244399) (lf 3244399)))) (node (node (node (lf 112711552835723) (lf 8855364976076177129488) (lf 909835981346619412) (lf 112711552835723)) (node (lf 168228903354419) (lf 7822320299542938452008) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135158341) (lf 141303753916449) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805189939383) (lf 78068681129992) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447000599) (lf 783709906502271000) (lf 9002956946363166375958) (lf 47832447000599)) (node (lf 4094074909) (lf 819750797746552878) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 141296774037518) (lf 52232909905995) (lf 52232909905995)) (node (lf 3547567) (lf 108856349179912) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 8043492070646436053020) (lf 13288128562) (lf 51129237020685)) (node (lf 47834058006599) (lf 7896107283534492270646) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056849) (lf 1157536165243994138) (lf 1056849) (lf 1056849)) (node (lf 3547567) (lf 91268860657676) (lf 3547567) (lf 3547567))) (node (node (lf 127005338443943) (lf 8043555122140730982430) (lf 1108019656671526962) (lf 127005338443943)) (node (lf 100344237589254090412032012) (lf 8855419050058031251528) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845393964) (lf 141300398407748) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3424633) (lf 9076861011850404134926) (lf 3424633) (lf 3424633)))) (node (node (node (lf 96216999387275) (lf 7600761203478323494936) (lf 1126029657402867732) (lf 96216999387275)) (node (lf 65425170161687) (lf 981877086065737768) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098999269854716100) (lf 107762944606216) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827377979499) (lf 7382138888) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 7896026202252887867526) (lf 8855256894083166552088) (lf 107762474844186) (lf 7896026202252887867526)) (node (lf 4228309039) (lf 900815591442022446) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356811) (lf 141297310679060) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424537) (lf 1126007667169984520) (lf 3424537) (lf 3424537))) (node (node (lf 34636696870927) (lf 7822203199355556839452) (lf 135253084520516) (lf 34636696870927)) (node (lf 8486466154191170060422) (lf 963870384271835190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990891) (lf 1157552658723962918) (lf 1990891) (lf 1990891)) (node (lf 3391821) (lf 9076680866765797359628) (lf 3391821) (lf 3391821))) (node (node (lf 10920940896786848227336) (lf 7379535385880762466334) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1695823) (lf 963882478765523020) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573198) (lf 1157552661139882058) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3539325) (lf 1125982378402168852) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p35786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224410281cb04e640bc31683f506a6187444b889d0a461b240b487170dba1ff435588a0a5f3036497b8179023601cc96a888f06160c348428079112a40540f9859108314bc697b811b25d24bc416c9015110e2214102820125ba0ccc450852902d21c5436d8737042e173c2ea861d11394bde0de8110a5e34ba497883310222223c17481caa5df0ca403981a7062a15942a6855325ae236403c8936a5db08141d252e983720692972c35307494b862e38584a5ab0ca403981a7061e0c542b2855325ae233e4858079119d2426391817902360364017802b005a01cc0088909064a0cdc0d2901504062214961c9d51a1b135c089492993a60adc4474909843208740bc811b01b200ac01680731212070497692ef022222140d3830f0a9a22ac09088b692130724008822125864b7c10c821d0e4605e408d80d9005e00ac05681b700e6003c48482d902424b7417a83290222405497089290a4e05a438886d70eaa40b4686832104ee038c37986cd0eea4b541d8492991264ba449452e1879a017c1d792e50eea1b343b2903108060d92484c21d023600ac05681b700e6004400792f105ea0ca408892e11212223c449888b0616149c16f888d114605a414e86c325eb1c5c19086dd0eb5242619481a7061e15342a98909121e0ea448552e180e600ac08d821d25e20ca408880110026017c9798205205e046c017802b00e600441a1800d004e07942c292f5111e2244167869106a6226c22c92e0a5eb0ca40d3830f0aca0e8c48352f380224052978c2c725e20694088888ea5e306e40de888e9a0f341c684834094cf22f496c8a66a5df4bb40d28341110a15c496b52ed837206f444252eb9b1a362c1a052e98a9a069a6b7cd6f1ae20d02961c0112586010481952c382a602a4961806aa5cf0c2c16352c38022004c96152e5868a4b8e013800ca10b279496c8888a0ef421483b848b01ca10f490fd21f0de54b862739034a5bf16fc81c52dd9a16343c1a052db8b22161296cc1bd09ae045a96bc1bd022d4b56202903a8dc71b8c3f58774a5a715f42c7858d25a300a400652cfa43e1c7a966c7770f114b2e00780111e691fc63cc87f0a59300440078f32a58f01f439087d50dc9121624284830ac14b16008903aa58740cc1f4902e8def0a0437b52c187520f7a1bcc34506f14afe3e587148d7f1b0c2a186bea57b1b0c35f52bb8d8a14a419081690eaa4ae63fb8710a56f1b2430883210f921f2c3ac472382f200ac016872304f21bda391c01120591b46094870b0da21de41d846f781c61bdc368872303ad4ad63c492b38faa1fb2958c00100120e023ddc7e90f754abe93a81d48f571eac2bb52ad8b1a199a2aec7450e8e1b5c36c87550e260c842ae816883a30744071872325571f0437b52a98d9630ac2fb8c24a54f089c66d52a58ada159c19f832b027e143c06181a8a5471b2c59d8b350ba62c22950c33d065608ba94fc33f067a019405d525d8c4e49723b5c7990ed52f4e2b8856d0c5a11fc2328bd2a51b1b2c946529da4520d92369c6d30e4d4a6e393836925331b4c3b65297894600940815257a4ae076294ac6cb0b5e16c41c181f506ca07543b587990e494a4e1c1838506ae378a948c6cb0b3616745c2528fa50e0da2946c59b0b3a30ea945c0c300194a261b4843d250f1d9490fc7eb0f0d1dde3ea87768e7f0ccc195921f0e7e0b1c34c52858b7615da941c47d16f11cfe39f8d8ca4e31b2c9385281868e0fa41ad527f802e32c2093c155024d49f62fe85f716e149ee2f98576a4f3120421e52778c6218bc939c26124d349b421d478d8f321e323d7c7af0aed499e31a92598aee10ec3d7c7af0f171f043c5473fa4d2487c93386210c4a1cfc6cd4b6d872e16ba39fcdab0ada159c2869273039a0cac19c82911b4e136439f86d10f5e15dc0e686cb0ae215b419e832b045e47fc2f383b307ce11e46c7845f16d91cfe39f878b04be496421d52758aee1c7c3f587aaa4e709ec6d7527187ce179a933d21f24cd49be21e826324db1e343cc8740a4d7089c0ec5269a43e18a4933d2230d29499613d924ca4c71fac39e52619c6210046fb525f84f648fe2bb923f04c5497619c832b0cc2198c252828ea4b7111c00652598c6618d45c452578e3e1b3439e8262a4ab034c6944b6d96da2b5c2fc8b76a4a71b2c2b88589073e16da928c2730391493e12f873d0d9a1c7c0eb524d84f23542925c27b04c549263d78576a48f48fc2bb52458b7e48c2921d2090eed4906133857704c248fe3d7923d8f821cfa91dc3cd246148e62e18d96a46f194c59c52358ca230a2917c03d245d48b691683b0951f15dc20087b124660ec2546c6cb151e2a32919c7990ef548c691683aea45f0084006522da4261dda90fc57f0b8e172c9118697243e368a915c27503b1487e6cb856d0ace14342dc85810af2487c3d686cf0eee13646d383af07620f341e983ff080a10046c78cdb1b2600841ad843f070148a690a8774a44f1fa43b0522589421982547c6cb0bae17645994a8d951e174c546522386660cac16352219a4e004464b521f8b7215da90ec01d0019486e01e800ca43315dc1b492178f5648563f58764a4271b3c908c7ad0aed483e2c0857f241b128c22d520b8bae176462352098faa1eb2903c38b192d48163f5871ea40710041b45201887a366a8ffc5bb1b45) (ReplayFast.packedGroup 6 0x4bec169887711da2424482890110f2240c17e930e91db21ec48988f1122e24541528303257521de476887711d623bc9a3c51d02c212f438353458dbe1e9a9a1c00f002201cc06c92e9037206b42b393330a9a053c9a0c03f1e6513b6116820503be0e041d144858e1e1c4437086d70f2a1e7424284ed0d0222f299fc6c326714cf60ed828ea67323cc4718909120d4cce0dc81cb04a20bac1a04513837203640398513064a06b42b28112a4c7498c37953298db21f7a96ac1630e0f158438887f70f39144e0dc811088cf145c23341a5a5ea0582092c0d9005e00ac01680ad015e06dc03980110026046c0bc8513034a0c94196833725d24b54438888505660abc445888d113e1b1c48481250e0e1b3437980e502e2145628a852f0a66226c44b84678a72119a990c35300d9242617b8908863b0774116427f8d8e09b43a286d70eaa1f74190827f0ced06962898179023600bc015802d015a02bc009800f25e206944388885112206ec9908323064e0cac18e81710a6614d444b88931142070444382e50a3e4ccc44e85ad0c3a173c9944469837614d40338172863b4c8419181790056003c0098011036e02bc056811b0a264bc40d288710376222c0b885150a5e14cc29a889b112e224c450831d0d8a18d499c86850d561fe43fd86d90db61e4c3c0846909ce0f7a233c4bb086a1584233933b8f3a1fdc3c8533985ea223c092830b0e0e223445186cd053a1b0c379832101ca1d6c25d85410f471b743d18560a66f0c3499b888e863b147c99082f5034a003c00981b7015e00ac01781790a264bc406c831d05aa223c092830b061a1c1c44688a3210a1b3403c86f301ca12ec2a086530ac21e6c3ce86e10dae20043bf92bd0d760f7c2e084eb0da14cde17a8311111a228c3618908a64305e4015800f002602bc056802d0236144c97881a510e206ec442932105e205c429a81c111262284443933585ca4caa999c51f0bae4ca2997c36f00511cd636588a1113e227429082e50c5e130c2ea846b042e1e4c3f08734a643003c00981b7015e02b4016802b023605e428992f1034a2214438888b26424cbc998c2f303954cbe0dd8171068214d412888931142221c170932aa65b12e426784d31132227c44b82a50c661484391532b8a4a1764994c21707c61ce43c1c7a50f054c9e19092bd264b1d4c991c80310014c8600886c11146228444f82e10c620a9413687450dae1d5419082fd060604940718707263f1fac379531d8d82228c450889f060e4c6e17082a5139f18c44e741a58056046c28992f101b201cc0dc81a5034e0c5419185630aa605c483b531991a201e448c53178c9e194c4a3531586864c4402e835a92130b5414e825b0642242413448df91be01e449f5313919a01e447b53118686003496892ed841e009c1d152d1840a0d0c1cb92d0a57f232c03c88e6a0ef21d403c887e939f09b419089098e8a1fdc3aa47238d8e11ac3c886d70f3a1f742b0848d0ced144e0bc811b01b200ac01680ad036e01cc008800f121219f4289829b064a0cb49748723110a0acc157888b111a4c0416689288e470cb419282b7139e0b344e945138022003c2898f328e131f5438445138056036483b8179005e003c0098011005a24249788723015a144c05481b702f2036483b92f1110a22440a981c100e2221c97682e3112e148c95f53098e2a1b6c39b82128a2700ac4458011002640bc015802d110a0b7c0178891101219f408d81b70022004c007931106b64a0498483f3086613a4289889aa62302a40a9802b005e224401688850cfa046c05781b70022004c00792ed00d6224c020852702d21c5436d878107c60f7c275889b0a56144c45084730d3e40f2987c2a525754c3615f915ca5ab0cdc06c92d4a617171c2f64909801e00444848f32822303640885303994a0d0295fc21302d24afc39b52f181b24bda484c72302f2046c06c802f005600b405681b700e60044009800f12124c0c14d8325065a4ba4978888505660abc445888d26020b1c494530185be4c02981c0a902a6001c0358069036e41dc981832902222214448811b018e10cc0e0888b26130b7c97688970a4605a438986d90f2611a431a88a0a5db134c1a992ed20314c1e0de92d70ae20d02981d2f726062212982c16904da1c4c3f08746a5f318942c252f1866e4b5615b92c2a0ef046c03981b925aa0692484c17902360364015802d015a06dc0398011001e242414d8325065a4ba4163892905b2273c44282b3055e222c980888c92132424391815302f20364017802b005a02b40db80a900e60044009800f25e20c8c194811125aa2214448930500d2072c000804104e64be430f86210c46048483b53058b06054c08d81c111164c144478121202a226c983806b00824c241ad902ea613134c222852b0a26188423e53078b06017c00681e103ba0c5a982c2df05ea0c2c44688a1053a4aea96ac11b25aa048497752f18236036497492f7110a4bc4981c251043a4b724e7c2d905360ad415b82b1139e2744980c25b05ee15762ae8268a5ff162c2c252fd85de4bee128834092131c8c0bc811b01b200bc015802d015a01cc0088013001e242497d832525d2405410181c3056a221297dc153015201a4020800100e205e408d80d9036e01cc97b92f106460c9c19592f905b2048480a92ef110a)) (q (ReplayFast.packedGroup 6 0xb7c0b087110dae1d5419088bd854a4bea3a7c24b0465157609280112005144e98785748583223403a88cc84ef115422b86290a2105ae0b5807900ee27920b5ca0f00ea2bd20a0c34306b104b609280d9005e00ac01680ad015e06dc03980110026003c0dc851302d60a6c19292e9035a14dc2a685510aa60504097812b025a09dc45688bf116e22d445586c305fa1a1c16082ad1176229c32682d509db1aec242d32506410b0645f86c3116a119c459868705fa22a432986bb10021b8445d866520b61e6c25e83530ac214644574277866a0c940db807305660abc98488ed04ee13b42b28343068a0e7a13bc1b7257e4c4c48488ce8283036403981b9064a06b42a8854d0a6e06dc24280d900e606e419281ad0aa615442b292e9066a0a6c0db82b3055e23b413b82c110224c2409e814109db0c7400642c1866a0c941608003001613b2160c335064a0b04000800909d90b0619a8325063a08b410488ee84ef06dc46f9077257e4c4c16f8303122a15720b5c51303720364017802b005a01cc0b5831504ee0b0445688a500f222c42a981a7025604b437b42c184ee05ac189830f05ea144c0dc80d9005e00ac05681b700e600441608553034e04ac09681310dee249c48388f32612247c36186870a7a248c32782a10d762004370875306420b5c0e088c2858309dc0b5832303720b042b1819b02e11d3698a911a858300ac289816b062a0044189931311be00bc98c832704ee0cac0dc80d900e6004c00781a7025604b416084cf262e199481f42c180e60b02379c66525a6198c2c18627001a0dcc25746cd9e8e070403642c18aea05b4366427782d60c4c18782f50a260494015802d015a06dc008800f0de621cc45f88ab11521b0c16c81610e1e1c4437086d70e9a1d54190827705821a0c45e46f382d60c54189830f06560c9c19182f50a2606e40bb812501b200bc01580ad036e01cc008800f25764bd43a785530de6069a3a7c31506260c3c17a80d9036e237c467907726661b0c16c92ef02c22454343871705821b743a752f590fa249c48388f30d860b640b0870f0e221b8436b874d0eaa0c8413b82c10d062492379c6f3099e199497a80110026003c98886f7a5fa1072379c0d901520044009800f0aea1bdc99f86f30006231c13985ab2687187c331533f8002011c46384170b560dac33446f781b200ac01680a90022004c007933f0de6000c46381c1040a244c79886f71e8d4cfe015802d0026003c000803f008e231c20b85ab072e07cc7bf86f71ec54cce05488df119e41dc36182d9122a07044898f34a5f724ec03c88daa57705ac18a8313061e0cac193851303720364017802b015a06dc05480730022004c00783752612154c97d81a7099e0dac2578575018a4aea984d33f124d4bee06c81b9034e05dc0088013001e4bec332931126124bd6001841d072a0db40f992f4a62300fc0238f37261f0e5420b530989a602a40088013001e053c98092fd082d4c061a383b300d60d6c79b52fd868a0dbc00652fb81b202a40088013001e15d495d8003118e16ac0f9866525ea0e5c20e52f5805600b4008801320321bdc82d48c7918e0e8a95dc6f3000200fc0238f37082e0e5c463c36d03e6083a379c14f0a5a01ac3664375836e4c4c4679077257e074614e930082d7144c0dc80d9005e00ac01680ad015e06dc05480730022004c00792e9035a158c2b285670a9a15442a981d1025604b4097816b05e20d041ba88ad117e22dc45a88b10d86119c03c88b3114a09241278175117201b42fa835320ad0dd6178834101b201cc125931906ea0a4c14781e10de6231a477c00d068a0e8a463d2d30cc121e62e6858486eb092c46f9313262e0dd2332c6650af619a21bac20104160e8c1a2800d06ea19a4827887784f240a20b5c1b702d6202c45388bf116222ac00686c300f2242445288a903ce0a3a0b5c8ed036e05ac98c933d267105ae0db807302d6092c95f88cf12124c4c149828f0b1e078433086f38b0600320b5c34102d61b369888f3683a3036403981b9035a15442a685370a260494015802d015e06dc008800f03a2121643988bf116e22d4361851d090a058a0e8c513005623b4054807301b24ba40dc81ad0ace21dc97e89130aa615442a685370a2605dc092802f005600b405681b70022003c46386cd263223bc11281db04ea0742366c00f002202b401580d9024a144c43b88c7015201cc97481b9035a159c97e89130aa615442a6856502ee21e413a80e30de61b3439e82650022003c12f8f3490f34bf40db887901524bf4489807306820b4c97a800100124aea97ac2d30152244c039814f0006002c95dcf3509da24560db88df20ee4c4c0b0830304ee4bd20e8c1d11e61244e01f806891df247443e891f124e241c47986530a3a0bf434381630d764c8c38748c780e606e40d685530ace06dc174834104a221e6125907710f20b8c9848160918318943304879918201e4463487781b201cc0dc81ad0aa2153429b8513024a00ac01680af036e004400788ed10ee229c43988bb116e22d416f934690ef00ac28980d900e606e40d6800f002202bc056812511da15442a685670a6e06dc99993430006002c43c887691db1b0c363895490f3036403981b9035a154c2a885650a2600bc015933d05260a3c98c858f070208141d148778396) (q (ReplayFast.packedGroup 6 0x221a467c2f1037614cc0b88175007e233c0f0d2fd001a078401448cf807e21f606286e588f60704990455d8d7e2264446889f0ca21574367c6651a55157644686bf1132227c32886c705e206ec28a889b08ce225c299817102ea070401f806d0cca0d4c82d451583761572169c013002202bc056802b02c204440db80730a2a06140c380770dca1b3c25c8571099e134c43e88cb0dea092c0dd88cf11f6251c4a0829d0d8e18cc484827f121a0b4c50748cf81c2240447c86c7054a18cc233872311fa147c48a88f4919724d437a88ce8d9f092c46586cf0d7e1bd40dd88e711f6251c3638909121a0bb418683410cca25243278d2a91cf038448088e711e2241433289038c9a34aa478c1bb06820c3448288f10c9a13b447e855d8a5e1572473c2a50d8e0b4c19089030eaa18c436b874504d91b3e37a88f7053a24ec36386cf1279232e47386bf10fb23ac07088e10deb0c4443e46e580ea232c03a8185036e236c36382a511ba1b3e17089ce89db0a9436384ec8d7f153c1b5841c8a2b004c00880af015a00ac017812d02c204440db807311161454112824b266e21f4446889f02c204b401580ad036e004415286bf00fa1b9436786f5114203941708631097a09fa43ec24b03b608d235fc2a50d8e06ec484888f05da0d0436588a311422274181864f05c217d424286be8a2b222c06c81b700e605348428515265a228228ac88b263a20240dd88751132145444f86c710f9145640488751132222c446889f0d8e2424447851511270bb40dd8171026604dc97e83a325a20e7a234c469112521f643e85150ae921f615286c70a6e152c44d88a30c9a0c1c43e896b111e13b616a868709d925ae0dd82ed06160d0243ec307054a1b1c1288259110e227416e85f7264d21d60dd854f06d615d41cf853310e714d41ad4111837604420d2c2770a1905860968125005e00ac01680ad036e00440078161053621d443988ad13aa25ac15a818514920694532487385360acc15b88e3112221f4439892290eb058419a8325025a00ac016807310ea279444280750466229252fc6c71175279619b888981b2343243ac161066a0c9414d812d024a00ac05680730022003c15982af056e21d4101822c90eb06dc160887500ea0bfc438888b034a227a43ac88910ea232c46d8873830a069616f86c70349058e03c807711110586096812501b200bc015802d015e06dc008800f02c2058c45689d512d64b5c0c384b909aa297c53285230d8e4b520b1c161025a049406c802b005a06dc05480730022004c00792d9110a21cc03a8185030e01dc45288b102c627946548f37194a07240e388bd05de09240a58a0f861a0d024f2c00f0026004406c92d9110a21cc4588163007e01ac4f2832906560c34188814b1152152c29680e10aea133c45a49e59226092411949398c4216120b1c0d91a0234148038d030392071c45e824905de22dc1a0851d061a0c440b188bf115622a4387868701c21b8445a8801099e153c1b584b50c961aea46fc24904451d3e1a9839e82c304b4092802f005602b40db80730022003c9788161112201d40c288d1141e1d3a463c22d03b64ce22aec54b0ae905860b0800f002202a42ae81c112263cca134c4d308f9053613492d282970534003814a917b0d0c2a583750a2615d41d984d306b521fe2a485748e8f092c4f246178c4a0a4a0e8c3530a620fe20b0c55d25e204b401580ad036e02a403980110026003c0b080070016185c43f832906560c34188814d118e01dc0e8854b122a01ac79b835b06ea1d1a43fc617039601cc45e41d190fe239c48581d111ed231e438888d111e074444548bd84a208ca30ec6cb0c39185e0078013002202a4978855d02c2072c0058007000604b406c802f005601cc13492d30c2e0ca419588c71e6e237c45e48c780e602a406c812d0aba4bc40b08007005600bc13492d300d624e40548161000e01cc06c812d0aba4bc4001800b039600ac017826925a6185c128830b05820044463841d06da07cc65348c7802215944638205194f405413c902c8c2f09440088013001e185c6548f37194a0d0417588bd829a152c1ba88bd0a25185e128806b0c2e24e60a689158a9623361d9841a8c2f004417592dc84d301e403b908482c34bc42ae812d024a00ac05680110026003c0b08269061a4d040a3426986560ca403982690002002401f8047194e3cdc46688df0c2e052a46fc30b1e6a0b0413c827d1e624ba47a3426986560ca40548073029209a497e854b082e13dc45ed3010e8f134c2ba4269919a1b0c46f4161a5e21574096812501b200ac05680730022004c00781612682092c0a381cb05d6279468b8d150681058606c807302c2002401f804719523cdc0e58ca51e7609441a0821f05d6052c13486178a96144c1bac52b0a5a0d6a134cf4119520dd414782051e7e3d0c30b893882c305240a381cb05d609440b08ca9260505860398251015201ac13482eb04420582134d2fd0a960ecc20b41618a5a03640db807320ee4afc16f81610e261b643a38269059214241fb88df06864b44361800d041e078448a4269917a09a2977c30d06224c22974c58f03e54b4e44a807511a54aee3aa8320941f0c3418892f492731014302893893cb0d0c968800d03ba083a477c6050c01233e07088f6919b0bd40db9077257e) (ReplayFast.packedGroup 6 0x2dac0e0842914aa09142cc8612897715fc5c58b8d167e190c31884bb08cd1b365c586cb170e2d942d785971b3d1afe090855d8d0a35b228acb750a8a27f225dc04b0b9e2e2c3658b87171a1b042b8856d04422a542f7824105ca085c1fa873708fe1b6c5bc87fb0c5e148435744b9a5721f72234c5770ec21fa43d444679a52005466143818ae20cfc19c811885db15b419f833302e90b76062800c85af0ccc195873f059509fe314827e85a737e42008e348537010c0a8427f8d26141c39f41e18e4e4a641b341c3867a0cac01380210459058e19e832b004600741164161894602ba0a6c025015d04b6062812580860032088c11105b60b5c4bb411192e20b944cf40af868a0e02056c567083900be1958567035500b6017802b005a02b405781b700e60044009812d02c206ec088829b067204940a68885115a01d40c2818700ee22944588a5f02c622cc0f084b90aca15ac26788b51176038423388a9116e0ab445386330e46147c45783b30a260fe403381c282c7202c19c81bb01b214cc26985750a2a153c45b88bf116a038445482ad1176229c32684ed115612ec160827e829b01cc0b1814c84ff14cc13f42c1826e04cc006427f865a0c0a0b1c335064a08ca0a6c2af024a01cc0b182c125a6053403a80e111a21afc46b414d824a058c96982af05820acc19c832d053603640db88911116227c36389091252053444b84c30c6609fc16e888705a6133c44c84670e46226c28f813b08d10b4e40488750a2a2264233889a829b058c96980730a66134c44941258376036415b82b1029a049452580e114c21344089414d856e06ec06c92c2824b06ec444411182c204b406c802f005600b405680af036e02a403980110026003c0928111110a22b403a8185030e01dc45288b1029a0b4c3608a6711760bb43a388b285db1b2c45c8ca91a2e0d4c0e388af0442174c69142d385e2202c0dd80d914be0b4c45981e10aca15ac26788b501c2119c45488b7062223d41a0824905da04e400684bb83ce4cba176c1bb034a05cc1e083b300d90b4e17881bb0a66134c2ba854f116a03844548311068209240e3414d81b2229c0a686c114ce4c6c45d414d914e22b452f814d1166078425c8565099e22d445d8467054a18cc45b87230a3e233445741e19166202c28a81e1116e119c45a414d915a134c0a641e18376153c1b5857510e60e7a0a6c1bb0a6615d42a788b501c222a41889331068209240e1412582c206ec096812501b200bc01580ad015e06dc05480730022004c0078111029a20444488075030a061c03b88d11232092c0f082f105da0d04169830d062212e42b58927120e23cc070891d099a246c491864f13ca247c47a84bb027200341bb81dd005112ee2b582f1060706ec0b842ed8d9624844928ca91a0a345c0e0803f118601b42ea83f51a450b4e178824b03760d041868311124e241c47980e1123a153c491864f05a6246c26189e50a2a247a169c1bb0a6615d20f0c24b0376238c97781e106821b04492931b12450786977824b05da249436288c6829b003c0098011015e02b4015802f025a058408881bb024a03640db80a900e60b4c1788303030a061c03b84bb097215942b58571099e134c0a6824b11960d0418683110cca1d4c2ae881311f62524486931713ca251447a891503c11576188866511da0bc406c80e10e9a203c482890111ea245432681e18d9e04e4366414d80ea03640db8073029a203446b88db11aa038436382c108ce236447a81e0897701dc0c38185036e02a403984bb0aba1b0437286f50d7e24ec49e89330e8f130c3a346f58dea199440088fb12924c5c695480181c2241448189008ea723e407089408dcb32a46828d17038200fc990455d84960bc40dd80d906820c34188855d0d7e24fc48588f71276193c37289330986279443f89368abb0bc40dd824b06820c3418888ed119614542ae874d11f6251c4a4890d12822514261931713c91d3607088f908ce23f22aec2f1037614cc0b88175007e21f40a844bb830e01d406c81b7015201cc0a6880d0d7e235c07082c1119e235425d855d0d82237446d87478c5e148439ac561267611aa2aec51511b2119c36288dc86070bc40db80a900e620242ae86f5111a0c0c2b2856b099e134c44c889f112e1b1c32884670cca226c47a89cf0d9f06ec0b981a5223601043a343038dea223418188950d7e226444f86510d9e223444c889f0ca21b1c28a889b0cca119c39a889686071bd4446874d0d821b2c45188a1113e22742a183030542193c2fa92bd10021b843a9832105ca239a3a6c6f5111a092c17881bb06820bd418688a3111e150c3a6889f0c9e1b9444b84c313ca226c43fc52f10fd279636185170d0e24d62b089350d751b9617881bb0a661cd40b88175007e1b94379854902a11b9601f84430dc91d3612588a30d861bd444688990ca6199439a889708ce226c29788f50e9a273e09c874720b51d3617881bb0e9a05ca49ad3230f351cd617881bb0a6605c40ba905b007e0d4c366455d836e02a4039814d0aba15942b584cf09a6226444f88970d8e119c39a889a83c3078409c83c103491cd647a88090e6923d617888f1837604d40b847358e6a04e437b473585e206ec0b981a500821bda2aec8090d7e22642ae889f0d8e233c44b84671136145439a88e78382)))) (q (q (ReplayFast.packedGroup 6 0x1d3436585150b5e15ec321880b838216da404c04b0d962e1c5c5851516ca165c263842d0d820aac33d87df0db220240da86eb1326018442882470171202602586cb170e2e2c28a8b650b2e131c5c686c11022225c2e9885100ca2daa3a6c6cb170e2e3425d8b8b0a2a2d942cb8e190ba62dac2ea8a950c5a131c2b8833f06721d34025806500ce21444c98801112d1d363658b87171614545b28597171a12ec70c85d5152a0cf419982228e47145440b8359171a2e2c5bc862f0d962e1c28a8b650b2e12ec2b6872316d60ff4025880b10121d34713480b8ada12ec5c686cb170e14545b2872316d60ff40258b8b0b2e38643a6c5d5152a019403388511326226415482a50e9a2952404c6cb0c8215ec2d747238ba60d346ee451589762e2c3658b87171a205c4048b6b0ba614545bc862f1c4e0d6c6ee86410c46383c37ac4611a4514562b8851507461654391834b0d962e1c4048b6b08522e342e9852517161b04444804b07c61dfc3c086d70db61f143fd86130636090412286af152a2954318874c8a2b1c8c1a584bb0d962e1c5c6880916d6174c62e84290a4a2e2c360833d06720cac1cb88731c32166452a820f0b2207cc444804b07c6202c3bf86d70dd21e742b0851510a2091c37a80b48a2b0cfc19e80bd011a022428a488990122dac19f833d017e222442847238e4615c41cf88730d962e1c5c6880916d6174c25d856d067e0ce4691811908f624140828d490186128c07f48738d962e1c5c6880916d6174c25d8567067e0cf419c8333065600840128373035a4c1c6a48b7f13fa037448248098d9615c4439880906a60e9492985b090131b2c5c3887314aa1c8c5c68571067e0ce444985d510122a52449cb8d17162de431786cb170e21cc52a85990976386444f8e2690e71c8c25d88170ae215b419f833d06720ccc43988930b2a0e941d1820f06a6009c5bc8d2302322414066810513263524450c17500ba05c444ec0c10019224e43984bb1126389c70c889d113f1c8c25d85710ace190430f86231c52383c0098ddd072e37c4256848716fd227625d88730e460d4c0098ddc91272e2c5c685710ada18b43178b79110f0d4c23f487389761b2c5c38b8d0ae215b42ea8893152a1d4c428887307fa0e9402580670b2a264c44c8b791016221c44bcb8d05ce14a43658b870862091c0db8b8b0d820cfc44b4899971a0b9c29486cb170e10c412381b717161b0419f862f0986225e33d87dd0fbe1b5c36c87110dd61e7c0b380b50ac2046c0c08073005e27f2439c6cb170e2e342ea8a9511262e2c36085710ada0cfc19c833306960d4c5bc862f0986148444b85950cf61f7436b879108d6046448280cd10e5225e5c6835316f22e2c31786cb170e175454a81c10c923874446c6051c5d1c8e25d8b8b0d962e1c5c685710e4616542cc8a5519260e942ea85d3152a2dac0e08353167e19243188c9891131b2c5c38b8d0ba612ec65f805105da264a43fc04700191d8606c8b8d0d82159c19f832b0a520b9c2b081670642062408d81a913f91c8e25d8b8b0d962e1c5c6856d111217542e98a9516d6224c446887f07fa012c032806710a2264c0db82470a520b9c37286e90dae1c440b381690ec21c8a449cb8b0ae20cfc19c88009123017c006488d97162de45c6862f0d962e1c44485d5152a324464c86490c8215ec0e085b08dcb012c0328851036e1b92444c4bb1925221e316847e90ff12ec3658b87171a0d4c5b585d319251c8e08d84bb17161b2c5c38b8d0d8215c42b6833f066611fc0b8862d132619ec40881550fbe17542e986d9152a2dac37583fd00ca214412386e5886202e225dc4bb17161b2c2b8856d0bce1c8c37284c3098e2de45b2835308f521f62758dfa90eb091c218861290270b8435746e58e461b2c25d85e70bd215b419f833310261b94439c99300ce05d2372c6e50b9e2e2c5c686c10ae20cfc19c881110030aac400481397162e342b8856d0c5a18bc941481185ce14a433d86af101f1f74406c7f70fe9202e5c5876189960e04482472390161c8c52a8b8b05521b943608571067e0ce43b0867b09962002405cb8b171a0ce4199862d0c6209cc59f48098ea6214401a8801823224123a9c33f067a1d4a3b0c6cb170e091425d85e70bd21b942e786c1067e0cf43ef86d90f8e184c21888510ea7019405f474d83822cfa391c6cb097617a45c58b8d0e9a188c39146e589762e2c3658b870b32295437287530c461c8c2f447538d962e1c5c5859914aa12ec5c685e90e9b070459f87478c6236aa37ac07304651b963658b871716165c5b284bb0dca17a42f386f507ea0d4c5c68b8b16f218bc23346f58d962e1c5c5859914aa070437a47058dbe1c1237acb8b171a2cfc3188e130ae215b423c8de116f2118469446e58d9612ec2f486f50dc91c8e0e086428dcb15c42b6847b17161b2c5c385990dca295237ac6cb0976179c2f48b871716165c5b2859914aa0d4c372c1c10c911b367118dff09ca383225dc339066612ec366862d04e51b3e695866d1a411b3636785790b9e1b2c5c38b8d0d8215c40258221152a17bc366824105ca085c1fa87330e6e1b5c36d87c50ff61abc2ad86130b2a0e92367c4bb0b9215fc2bc85cf17161b2c5c38b8d0d8215b419f833302ea264c29482e70d5e1fd436b87c508ce190436681d10bde) (ReplayFast.packedGroup 6 0x22ce36588b30b2e22da459c6cb11662fa20c5c599031523b636585af0af217a2473c56111c71bfc3f0879e91bb1b6c37640eb8ae20ce407592d691b71c640c7480390061c6246cc10f102e05a246bc65b0e7a1f4e3f587d291ab0afc91f48d18c3e19843318643090209d413288cf887249b412f48cd9a92371419c832b052638a4465c27d0975231e2c68662918700fc01748bb86720cac14782910c3e163440ec4ab0cc11d1e3e2838f0e8d1b9636586e5103a3152455cdc51c520ce419588aa917302fc43448b78b3a2a1245acde307a63822459c59914d100e601c8c90916325543288948914b315c3658c550ae20e945f788978b2e00dc64848898ca230f2439cc570ca2310a40ec5d71585202e59d85f918551b9636586e48fc70cf419c83330656008c9834747870e37b23a2c2ab10211cc636585b718a625445428be90b3a00ec64846e99b9a49346c346e58ba6176455e45d18ca235422abc63124a90d8633d87450fee1f7215ec279097509ae36f86f0831700d4648406180c229ac3a38c0f18221b2c605833d06720cac0c588ad0b6e16c41c185890b0e08bc1488b090976368c0e785d11b06361c6bb85f90ca208a61b081ffa42e15da0c5cc0f0d96302c444806183fe012c40e8c0f18221b2c60586c100c22f2c263842d0b2e062c55581c1168a0d5c31882e1054a19ec3ee86d70e8a09ac0ee8e1d114a16ba0eec5710ada190c324862308f5062e12085d50dc901866078c1106720ccc030862d0c6209cc5a24163803a02f2098c33f067a01c4037803d017901860ff804b181e30442b8833f067a0ce4098885d017a00f403089af00de14a417381c1168a0a940b180cb1015058e0d9930480c30cf419f80bd00e607fc025874718221b2c60586c10ae215b419c833300c22aac12085d505ca317464982170e621cdc37086db0e321fec08c8d2302e21abc49881050236155c6a4818b0326287a098c1ff0ada0cfc19980a902620704038806d007e05c2098c571067e0ce45a2880b181e0a9460882e10d96302c12381b703fe2074360856d067e0ce4199832b099608a406589af02e200fc37486d70e8a1fd4135813106421d5c36c87df0cf619dc2ca864b0e520b040068b9d0182096c14984ba826330443608163143e04bc0988b9d180a0af428d86aa82c7207419c832b05f60c141808b9d161212ec16081dd02c60a3a374cc0f054a304417086cb1816091c0db881d0d821d543ee83210cf6165439482c1001a2e7409582fb143d08a660784cb054a304417086cb181610c412381b703fe012c3608567067e0cac13687450dae1ba437e8755016a042c190807301b206140d68a1e83ff1d1c60786cb181615c42b6833f06720ccc0ff859914d608a40e08b4502ea26bc08c89310196349c3028d228e5315c419e833925d90916013820e84531b2c60588a710ba1d1c608856d067e0ccc55585d5197e013c11441ff8ada0cfc19981ff0fc608a60ba89ae83ff08a444b88ad0e8e303c60886cb0ae215b419f833d067229ac2d8857903fe18bc5fc847d017e046442e8931006a31cc649827f0d3e327a0ffc897181e29ac15488ad03fd08a644b88ad181e15b419f83330c5a05d44d787e314d60aa40ffcc11066615b419f8175135e0b9c29481b30ae20ce4453885d10e61b2c6058431048a3044360833d065607fc394872b0dae1b643fa86eb0eae1f1c35780b7064218440398229046a4a8a453c33f067a02fa3f1c8a7168a1d1c60886cb18160cfc19e81c1155602fc3f1885c915b1b2c2c582050b61229e44b8747181e304436583390656099431888a71c4e190c6e2857b0c3e16c471482051157227c6c048a798221d1c3658c0b067a0ccc2ea82231555229619c832b0b16161c6c28e37113f0a4444cc27b0975225e65e80151a411ea63d48576912715dc92183ac8e8f303c3658c0b0bde1d1c2f38579038216c4444ca6b0b32367a439c03510151d1e6078c11168a1d1c428c6cb0c8615fc2f348178e221fdc37e47c98db61f22405c1191261202611085ee9003132c40847e382a608442ea804f00e232fa3e2cc8719060e1464847718cf60e4c3f187cb0ee11dbe11085e88e9b034c066898c8113022459d472f803e0032391c33d0a2b0ce410744bb8d961b042b8856d171a2e1c5c5851516ca10b426385970e461d3425d8a950482175430987c70db21dbc3e2872f07251f163e2804b0702241428a8b65067e0cf401b80bf10a11f163658b870a2a2d942168b8b0b2e2e3425d8a950baa1b0412086e58c261f1436b873305ca085a25dc6cb170e2e2c28a8b650b2e12ec5c688090c622cfc3728b6b0ba638643b0c6cb10151cbe1a5847e8dcb2e2c1c08905055606d428a8b65098e1b2c5c3842d10021cbc025806700ca264c42882470dca1ba437586ed0dae1b6436d87110dfe1d643d0876102191cbe4008b8b171a20243188b3f0702241415586cb170e14545b28597098e10b425d856d07fa0d2c0e0839314aa1dcc12281ff0dbe1cba404cb8b07022414155874d0d962e1c28a8b650b2e131c21684bb171a1b042b68e270cf6174c3f18b6b0db61dc4400839310120d2c1fe48018702241428a8b65006e1d4c428474d8d962e1c5c5851516ca165c263842d171a1b042b8833f067218b43a68a950482175430987c70db21f7c400867a8e9b)) (q (ReplayFast.packedGroup 6 0x7e619f833d011a02f2077c26d01061b2c4108339065607e425c829301de003225cc26d01061b2c410800d0d960cac2b3833f03f2025414681a90236192c629838112a20aac26581b5009631543608407018a27240fe852905ce18b40b384b90ced07e604a86cb070225440fc858f0cc6187c31381fd8d96315462985710ada0ce4199827308fa07f20fcc4bb04da020c365882103f20032376c9c90a52032c0b48817021515663ab83208aaf32640828d2883f31b2c62985710ace0cfc19581f90ca230f407884b1018a06a2136c33f007a230a0fcc6cb070225442b8856703f203040628d51096209b20fcc567067e0cac0fc81a8880f15b419f8333025605c20fcc0d9012a07343658c530702254415584cb18aa1b042b6833f06660cac20381710c5a272433b852905ce1f6c3ee86e10dae1d243fa82830d560bdc33e80b385962efa04ac0830d96208462980950166003406081f9146603bc07884bb187a19943288d6b1b0e373439f82d71c760afc5df41f98d963154199809501062084059800d018215b419f817113920b9c1c08951080e18b406c8c530556132c0da86c1067a0ce419585570dae1bf43aa87dd021a19ec33b85950c96083c1488a85097607e440945578d963154199809501062084059800d018215b419f817113920b9c294838112a2101c31680c3036a012c36085670e221fd40b386ab023e19f42878c4881671b2c19f833d065600f401f80b3045a00bc59a8a3300ea21a402c805700c217bc3728da2880f1b2c62a8c530ae215b419f83390666030c060827308fa05c45a98c310e9a18c4694409581061b2c1c0895110420ce41998d37012a02cc006855704e61b2c2b8856706720cac203828f0c8212ec06f8c3d088612bc46384b08aaf1b2c5a985570d963154629863111e5155e32184078d9615c42b383390656187c311829709622462136c0df187907f6618855716a502ce3658c550ada159c199832b007a00fc0208cd70e7e0b342888cfd177e1a1462440959a6e1b2c1c089510ace0cfc19c832b00e606b40598a3281070254056801d1a6e1b2c04a838112a202b40418a33003e007419c832b0167036c14784ba815b0cfc19e80bc812b07f4365886907022544395809517d200dc0568c69190e1b2c2b3841d192e102461340ad8d96007400f872318e2246c04cc5870b5d02560fe826d0d9621a4629838112a20aac26581b518aa1b042b6833f06661ca42ca80ad00e6007400f8099184e10942ac8b35012a28cc2a280b3063208fc55e81c116a618c4065867b13921f6c0b886e10236236a059c6cb18a60e044a882ab099606d402586c106720cac05a86eb080e1b6418080b28ab31b2c629838112a20aac26581b500961b0419c832b047602d437584070db20bfc059c7df097619e43258296813302b403981fd0e521654365838112a221a4395826d18a60aac26581b5009631543608571012e02645198b35060a08ec20380b501661564215810500c206443a7871918621b8431787db0cf5101e3658c530556132c0da8c550d821bac37686d90db61f7c3ac867b064218c41728b5303822af2056c6cb0702254443481fd0e5615c41cf890b015a07f4365886918a60e044a884cb036a012c62a86c1184e221c59a8079047633d467180b5080e10043768ce70db60fa43d08061121b14942b04887867a0cac18e472b800600043658567067e0cf419c832b004a008401381ad041e28cc2c4890d0b5e30f497e80dd184e01dc66941fd8d9621a40018001070225440da804b150a00d4121873103fa1b6437580b9016610940398c2725fa242a0fec243006a1b2c62982ab099606d436085710dfe1cac3ef810d01b20d841d1859503fa19e40e6864b12350d8600180010d96159c19f832b25fa00846138c69035a01dc519426d8d9621a41368361085610942178061184e2fa4000800325fa15c42b3839f07d21052136c6cb0702254411f8abd04da31b21b0c6cb10d20004629838112a20aac265804b18aa15c42b6891d006e00d45f48a850e5216541368abd00da0d84316862f110e30c21b0c6cb18aa0b94629838112a20aac265804b0d8219ec3ee82138dae1ccc109426d8d9600d4542803717d21ca42ca8c530556132c62a86c1123e07045a9863106c209b248fc6cb18aa0b840e08b52923b06d408780b90dfe1f84375491b8d9615c42b38339065612d414b8919987a037c25d491589d63122486c6cb067e0cf41bb8373184e02f45f48869006e01dc634490b8d960cf419f80bd10d215c42b38425085e10ac6138be900c2105c1f4839e920f1b2c62a82e70a5206cc360856d0ace0c0448381670e1e1c5c37086dd0e321ff40c686ab0a7e19f42888c48920f1b2c199832b023a0b1c5df4903867e0ce42b881148e0f1b2c62a86c10ada159c19f89030096017c02e803d007e01640208abd139200bc43483f705ca14a4519842f0e0e312428889058b8e17a2383c1b3023e14fc383816692071b2c2b6833f067a0ccc1fc83bb008a011c1db8c49017605cc0178c2710d227245198077023e3352480c489187923f63f288f98f4a1c0a397c0450e5d00e62cd803891ef37b46ff84011c35204e180832082d30b9c0b447c58c62204a3a3c7470f8a374c1c58dda91e737246c283390656353414782bc916f1b2c320857f0bd1) (q (ReplayFast.packedGroup 6 0x159c25884af0b1a0df204bc0b3008e03bc06c86cb104215c42b3833f065605a429d853f0a72309c5198c3d035a025c20782dd095d05a63658c5502d22efc342830082d305a430b40eb8ace0364195833f035a1b2c2b880eb0042007c4a884af0cc2246a30bc33306560b2217fc2a105fe0c822a2c33906560a3c2c78292860302cc08d83a70d963154173852918a61b0419c833309de1e5437087f30d5618b4318827316a505a626c80ef01b21b2c2b88567067e0ce419585cb0d2618943148293096212ec61e80df0dd902ce07780d90d96159c19f8339065606a451981691892047c38c895101b612ec0598d6d0b96185c34940b38d963154199832b0cfa1a14059416981de03643658571067e0ce437681690d960cac2b380ef01b20cfc0d48a330ae215b406e80db187a12ec1808701186210fc28784b10b96197434a43018d9605a42a2830118621c060668d0482d31b2c195856701de036419f81a914660ccc0be811d177e1c04618871912a203340b4867d05991c6607780d912051c06365832b0ace03bc06c833f035228cc08e8bbf0a8a15c419c83010ddb04544a843018d960cac2b380ef01b20cfc0d48a33104215c406e80db187a12ec21f84b10cbe0c022aec2e70a521aac1edc80f0ced05a63658c5505ce14a40d9808318a61b0419f833d0c5e130c35587f50ff21ff436b86d90dba1e743c987170ac211ac0b483db00c20ecc613842511711516199832b0b960b32180c65d0b0907f62e7856d067a0ccc023822307f61b9403040ef81de1b5c3658c5518a61574316863116a60c042a280830d960cf419f80bf10d2315429481b301de1b5c388855d0c5a314c3188b53060205a4028806105c230c42b881fd25c90c0636582e118620cf419f8083017e21a43bf8c550a5215c42b683390602046423f895106960d4c030805108561bb41f1455d8d9603bc36b82e118620cf419f8083017e21a43fa871118aa0b9c29486c10ae20ce435785cf0aba04644a880cb16a60c040fe83a506a6018402886ed8dca31940e0803515090c06365833f067215c408c895101962d4c19e8083017e21a45f4873106021b3e0e0804f15791576365833d067e020c05f886918aa14a40d9856d02d2014403083fd06a615165f486cb067a0cfc04180bf10d215c419c811918da00dc4a842e18d960cf419f8083017e21a43fa87910e22315417385290366314c360856d0c5e130c35785cf05c205a4235805106960ff403042e18d9615c419f8339019a0b82180c6cb067a0cfc04180bf10d215c419c8c65006e0b8608c895083fb22b4365833d067e020c05f886901de1b5c3bf871118aa0b9c29481b30ada159c0fe834b06a60184028842b02ce32bc1ef811b0e7e0e9c6658511122907f645686cb067a0cfc04180bf10d203bc36b87f518aa14a462986c10ae215b41cf85890b6207f40278051157a01840e083fd16a6173c3e241fd8ae215b419f83391956009408c847b08fe030c25188bb01fd03be3658c5505ce06cc0418c530d8215c42b6833f067a1bf43ee80ef16a60e044a884cb0556043408580cd017e30c44348035006e2a145f481c1157a013c17083a503fa11fa170c23f06960d4c030842b265507f631685950cf503be3658c530dfa02541c08950812b0a940d984cb0196042a041c6cb18aa314c025838112a206d426582ab012a2d4c0fe86ed03fa1b2c0778a3301060e044a881b5104215b419f833302e2046c01f82c105c200345df87f3026a0bec3708c490e3214fc0c642e18d963154629809516a618c4170808310421b0401f82c1001a2efc09a8c490a361a1435541fd8d963154629809516a618c40778a3301060e044a882ab0996012c41086c106720cac06c80dd01b630f425d82930c96197433b87dd0dae1c4420f89c9060200fc00680c50c8607f220fc1b50a52032c0b443018ada0cfc19981708427047c2ae41f98d9e34a204ac0950d96084c0fc81fb8b1616c20fcc339066609cc04180950d96084c1808571074616440f781f10eaa2a140778a3318a60e044a882ab099606d462a86c106720cac31681f90526192c30f86610cee19041b587df06a6309c36c80610a8a107c3cf890c83f302542c881cd01061b2c629838112a20aac26581b5104203640fc8869006a090c08681fb0e021f2c39641f9867e0cf405e81f9243603cc057475584260c042b883a48e9b06d446c430187021cc211cc4a10525084e36580ef14660254041838112a2012c2b6833f06720ccc13988ad038218b455e8301042612ec06d82390e924d0c3a680f9000e03040b889c900de0fa4483474d8d96314c2b885671aa212c4444474988e61746311864084731b2c0778a330702254425d80db012a020c62985710ace15ec2c8858f0c8211cc2568c3d02021742109c6cb18aa0b940778a33012a314c1c08951055606d402586c103b62cd418282390642084c3aa473381821c1e01f800c86031b2c62a8abd05ca03bc51980950106314c1c089510556132c0da804b10421b042b8833906560e945f487470b220df41bf830103b62cd4182823906421d543ab86d70db21ccc3ef82170cee1b94325806105261c1c079800c86031b2c62a82e501de28cc04a808318a60e044a882ab099606d436084bb03e6036c18081f910d208fc01b8321021a1d5c25cc7e10dfd) (ReplayFast.packedGroup 6 0xccc19f817306560b1c1b0804d1ab6048461085f919821b6e0aa8d2686c301344e689b3138626842fc8360842b0ccc19582c7008a0c1407780730122024c1548215139a259c4e189a10d0a048c6b643058ada159c288850d0b8e18a434a421586660cac16385cf03a206cc3608bc51772283429482e70d5e14fc182811f0ffe063c109c6df0e39074631f8d5a81032ee4506811f1abe35842728d6c80ff0c04022856d06660cfc04181730c5a0d143658567065601fc2bc857f0c821aa42e785ef0b8e074428882cd06fa02040488215042632c436cc04d0d8215c419f83390232013c436886f10b620a42cb84c70e89084e56189e11572084c54d46a9808a15b419f833d07f602fc076407f808a15b4199833f02e60ef41fd806101da1b94354808100fe26140268e250bf226ca1dec6cb0bd10c062b68333067e020c0b986cb067a0cac05d8301009203b41dd83b7077a08cc36785e91b451b3e2b68333067e05cc02686cf139a17544bc46cf867e00bc19e80bb009a1b3c2ea886f167630ac027807919451b3e0268aaf1522278455c85f9023e359a076c6cb00c217bc37280ec8d53359465f81551a45085602689cd106225e408882470baa1aa43fd86db0e6e0852354c9cd0d8215b42b386af0d52146c33e851113851afe0268bc30b32296a31fc121023a28ba2d5c61f118d155e1a286cb0b1216c41be83970a7307040ee430181060d143658571067a0ccc02482230b9249c42f383b7060212364568591074a0df2180c0830ada0ccc19f817306560cf416380490d96088c2e485e707761a6411982a9117612ec18081cf1ae10c06199833d0106088c02485c924e2077419e833f01760704180883c85530aa44c24301867a0cac1998223010601242e486cb0bce0edc11983bb058e1a640e08301117611ae2c881ee860312ec0268247086206dc2b68333067e05cc19e8339065608cc0f5830119620aa42358d5702aa341a235c1cf254e2a045458a5b06c31a1471a42a996762cbc35f8af283fb04846b64083809a1b2c2b68567067e0cf4199832b03fa011c02180bb02ea020c030842901da21442f781c10bce15e42bf85c7083608cc16485b103de22ec25d8663055206dc123830100a232bc65a827b198d0c0602689cb139a26844b789b3130a0a8416d82f70b3217e495b42a9809a21b441e88490b32073c6bf40ed867a0ccc65f8223012e20c402a883e812f0144029897881070ccc2b6833f008e05d419e8043017607f408d8345009a1b2c2b8856706560fec1fc87490106074418085e90552190c2bd86210c3e16bc1bf850b059212c40a580ed01ea12ec1b0846b0b2e315c5aa886d1396255429482e701960a742648037012d11ae02686c110b6269c4938b93168606dc12380cb12110d862b3856d0a160cf419f80bb197a37fc6488ced1c1a388c05584e510c90c061a285670af2106c1be42a98c7e0d142f181c10b0a1d842c68591117612ec15488b305c335fc710827b1b850aa60268bed10da00e454440838ada0fec1fc874906660cfc0ba862d068a15c42b383390656192445b83590c8207041cb86210232142c16480830552315c61a886d1512255429482e7098a033401a82a7012d0aa619f83390ae2046402686c10552132c15582e110de0c0441e42a9809a1b044a188bf12ae130c15483018b322042170c04d03162a045398a8b14b61a140668d2c810701344e5896f1062062c441404d8d9615b419f8333010601340ba89c881df171c34c404d81061b2c19f833d06720ccc19580ef01b202fc983886912a20134030805118ca041465440b18bde1b9465f404d8d96314c19e832b06660ce407780d9260e254419f8083017e21a40268c55016218bc3188c3116a607445f48731006e1b3c63240b181621b2c19e832b06660ce407780d9260e155c4a840b1810601342b683f907f6173c3658c53067a0cac199833901de036498389510556132c19f80bf10d23154173852903661b042b885670c5a1d2435787f50dae1e743ee86770c9612c461e848b091a32ec64680b10ac102ce6af83d91959025e0d9810f102e0592026c0b30d96025c6248509008e03bc06c808310420cfc19e833906660cac05f930710d225440268003254a28cc06d80dd097630f414985450cba16142e483bf0772088c613809f00c21b94075c07719e1013636580b301de025c6248505008e2084026830100190136365833d067e020c05f886901d6013463240eb8d9602cc08d82e1186203ac629833d06560ccc19c80ef01b24c1c4a882ab09960cfc04180bf10d2025c62485050a12011c62a82e70a5206cc41086c1020a00d40b28a850e221b5c3ee83610b2a19ec33c862d0c9618aa1b0c72900190b863658c53067a0cac199833901de036498389510556132c19f8083017e21a462a82e70a5206cc36085710c5e033417081650dae1c4c37e87dd0db2043c33d8793006e16542358be906960e92075c6cb067a0cac199833901de03649838951067e020c05f88690166025c6248505008e20842b88567001a0c041b08035150a1ca439585ab095e03ac61e80dd14650d86365833d067e020c05f886901de03642b88c6506c201443a7806086031b2c19e832b06660ce406c930712a20cfc04180bf10d215c42b38be90e6200dc3958c8d095e240464341698ae2))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c1de8021017a01aa0b1c38112ae102c1a58c57055618b402686c1067e0cf42cb83611a4200dc082886f02c6351a205c33f0ae20cf41d288a517de21bc3a3802101790aee62b8825009a0cfc2b8833d06720aec08c83a512ae2fbc45285970e8e21bc690840b1922015405e8105007a4a2c6a3440b8ae215b423d82e5186d0aee15d8b570e92102c5f7804d18ae165c7068d21104a0cfc2b8856d0ace0cf419c81191922255c01d8037020a2a2c4378d47038202fc05e813124360fa40608dff0a1a358c2738c4e88171d241a582bb16ae27340d9862d18ae209402686c1067e15c42b68567067204641d1895700aa0aac265804b077a304409884290a4e07045458599031634846488e0d0cf621bc08287dd0fbe015c6a387f70fc200343bf879f01820f7c2b08d63074e13842868c4e877b1d242b6856706a60fa461b8641019a188468f8d2d1a3a142c2728c4e8577273419f857106720aec08c895686c310b42cb84c70ee10aee13286430c3e18840ee87490c920b7c62b82a50366013436084cb019634846898d2d0b2e2fbc1a98c1110a2149c2058d2301b2182c2de810b0aee1c0c37f87ad0f4a1f843ea875b0e261fb4190816505761a2211cc29304710b966908ddb08c2383215ec5710ace12bc2a28b8d0cca0f6a11cc3db171905a630f85870b0902062b3841a807300e45f7407f98ae15c42b38339065612c41498c43097619440708d5080ab020403f8345113a0152058c4a301f5025e36580b100c10156199856d067e05d419c832b00aa12ec11c82930a8a187c320845d012e32ec4688cb4812f15b42ab8333067e05d411c8097068a015425d833906560b94149861f0a8a1614330864106a605a41da83fb0b9e0cf405f86cb0b5e0af42b881150c5a0d842d586d7009e0ef401b8a9e8daf01344e58897134d16ae41f86d910610ef62ab83330ada0cfc0ba809705ca015425d804d158225e40668ab106a62a7c2cb8c91115a22ea1b0c8c91106013c4144097867e0ce42b88115066615b40ba86cb067a01842f786e51a46352465f8097017e324c08288288473155c040807f0d96159c19f832b018a1d2417280610bde1b9465f8ddd07aa3804282814906c206b202ac55704ea16ac02a874905ca0184372823905cb15b41fc83fd0b920ef211cc6cb0bde233202ac2750b560cfc19c8571022a0ccc2b681750aae18b4026856709620b941ed86d70baa01544e5823913751b5e5608ab30473194411c405584ea16ac2b88567096218b42ab83330ada0cfc0ba8339022a0b941ed81b50102046c1a286cb0d8201543808c41019a037c61a8d4908f617bc1de83530af20dfa1edc8730472310a02ac4cb053e06d402686c10ae215b4380852905ce1b8406686af0b2e1fd43fe86d70dba1f7438b867702ce19445598c2d17ba013c02a847b114e0d4c42e42e5809a1b04464888312aa255c4a488b105ca14a415085d5097a0f6c3574557810201fc31683450d8215c42b68567067e0cf419c83330446173c0ba800d018203142ab81150e32220c4aa89570a520b9c35787f50dae1f7439584bb0b560a842588949116212f433b472b867e0ce41a2807f01020ccc19e8571001a030408a856d02ea155c38c88830366255c29482e70236088c2e7862d0d821abc3fe86dd0e2e059c19582930a8a187c2c280bf0bc620a402880608aaf020403f8345001a03140608339065634ec6a1855709760a4c2a2871c8aaf0ccc19e8d3b044615c42b382750b5612c49328d330b2207c40e088510aae077238cc333067a0d1403f8081001a030406282bd0ada0cfc0ba82230b9e18b402686c10ae2159c0828719097616ac06f84b1188631044dd86e1019616645a481c114f11c6619c832b0526151430f864108ba32344688c7a857b0ce41958d1319fe347c15e85910e3212ec149871d8c3e234422e86408e3309d413e85ab1a550af668988bb057a3422388c1b50556132c08588fd0cf51c0629482e70d5e05943fe86ed8f4a1c5a370c2ab10011b7e30f85848db716241d2463f8d9616242d84557868a192432183530af60dfa205c04d0ae2159c19f8339065612c446681150526174c25d88731886255c11cc0df1aa102069118080842b08544e189a10246259a10ac63f141a047c5dc40818ada01fc1a2856701020854287862324b6190210ac0810ada01fc1a285670c421a542e5864124b61432040c0810c421a5a040c56d06660cfc0b9833d065602040418bb9042a02ec0178855141a047c66a807504660aa210ac083177215b4199833f02e6020403f85710ace0ce419582151ada0d846af84e51ac2074408a81a91a5e245c50680db01ba12ec11c8bb086c30d142b6840f078a0f2c2bc857f0b920df4320835307f908560398bc505ce14a45dc862d06ba01343608567067e0cac08f8a0d0352074410a8e170d56139c27087f31c161b842078785174a108c205421589d232ec0aa8d1e83a30d1406186232419020e6ad8db3057e3632040c9cd138626843428db280ff18b42b6833f067a0ccc195808302e60c04022807f04460b1c18280ef042a155c1b082a9011e02044e189a112ce048c6ad408186660cf4111832b058e0c1407781d117722834040811f0e92358c29c86be86c30ccc19582c70ada0cfc0b9804d06c21b7c5d285f919821b6c6b346df8ada) (ReplayFast.packedGroup 6 0x33461b847f072e01c41de4079867e0ce42b8811912ae01fc62b804d006e04d464c816318d900e619f83390ae204644ab805b00fe01342b6833302ea07744e680cd019630dc5ab847f00f2013c0288ac3182207041a98a8b0c7e00e203cc34b18ae01346328135006a2fbc545835307bd016e19f8571067a02f4437805b00f20e8a02dc05b067a0cfc05e886f18ae01345f78597072633b464880ab19790e4e19e833f017a21bc03cc8ad00f107766548c6d0156333a075c3e9008201aa02dc05b139a012c19e833f017a21bc62b804d0ae20ce408c895701d60d2c09a8bef03ba00d45458071085107766348c8703ba325a09ac4cb0862091c0db8597006e02e41c986f10ebe1dca075c33f067215c408c895700fe15b41cf847f17de30dc01b80cd18d9016e044882501d604d451b805b001904d60448825067e159c19581ad0e6606aa075c4e117de0cf419f80bd10de022403f8825067e15c42b6856706720ccc08c817112ae1ccc0628135006e11f42578c4f191a30dc21a8c4280b70cf419f80bd10de013436585670082016c02e8417158617bc6088c2b0bae03aa270c089084610a66678d1903ba349a211c07f104a0cfc2b8856d06720ccc08c817112ae00fc00680c504d209cc205cc3701a62d5a18ec0c50e0d01c64e680cd019630dc5ab8353038201c217fc9cd01962d5a15ec0cd0a461d320eec567081207720b1c07f0ae215b41a5846502c501e62b3833d065601e211ecb570c6630da0eec41d1855058e23f8c3680f3107411a8078811302245f7833f0ae2159c19e8339065602f44378163004e009408b81ad12ae28dc01b8c6900ea08d459d4163809a315c0448bef0b2e159c0ee8ced1bda058c6ff8417080630aa0eec33d067e02f443780890d96159c19585b7083a0c7403ccc2b009a2cec2fc807882c70cf419f80bd10de013462b808917de165c4128ced19221d1c055835707d232f2044c2bd015a21bc19e832b185602240b18023046a01e66158b3b00f233d20b1cc2b011202b4437833f0ace0cac0d68a3700ee33d204ac7a50ddd02260018001009a15c42b3833d065617e459d82350fc6079c011802712ae2e34379816280ff315c02686c10c5a01fc2ca80890702255c0da82ab099619ec3ef87e10dd61f1c04a804b047a02b443782470862184405c8037006a2fbc54582bd1856221c0ee42bd8ace0dbc20e423d812a012c62b862d01120e044ab82ab00fe165436084cb0cf61f7c3f087c70dd606d4026807302be21bc0428087167630ac11e84230bf218420afc247086202d204acc570c5a02241c08957055601fc2ca86c1099619ec3ef87e10dd606d4026833f0ae215b41998175139a229c4378247086202540398021016a02dc0278051006e00d45618c1117de2a2c0e0874f0c9102560268089114e21bc12386c118ae18b41c08957055601fc2ca84cb0cf61f7c3f087c7086218442b3833d065602540af80250046107411a880a83bb17e459d415f82be02ac667810519a5057e654810519550256453886f009a10c4199856d067e05d44e68c570c5a0e044ab82ab00fe165436084cb0cf61f943d287030fbe1f843cf81b50ace0cac6348c6518da04340af80d90ac206b40c38a36811301fc2ca862d18ae1b0419f8571067204644ab808903ba03643888095073e01544ab8825067e15c42b683330e6605c44e680cd186e11ec06184a3001a09b407d409598ae0cfc19c85710232255c26582ab0c5a01fc2ca86c10cf61f943d28703036a077406c810d01121f7c3f0879f0fba1fdc3bf856d067a0ccc1a58749057a0d4c60882ff02ea02fc4e6886f012a00d40288b5715160f7e0e0809685ff013421488250d820cfc2b685670666012c3998171139a149c2b083df074e143462784df09c6358215ec8250d8218b403f8595067e0ce42b8811912ae315c0ee80d90e2215b41998c3706b6033445089cc83bb022462b862d067e0ce42b8811912ae0aac03f85950d82132c33d87df0fc21f1c15e83970c7e0bfc1b58c2b009a108c0ee807f0b2a1b0410281c11586090430885f925422cea17fc07f057a162419f83390ae2046417f8956857b022419f83390ae204644ab839f0e920af21edc5870cc10af62b88567095e0af417fc2390577187c330423986720cac11c408998ae18b419f83390ae204644ab82ab00fe165436084cb0cf61f943d287030fbe1f843ab86cb0ace0cac5f785b70b5e15ec2c385890b16190c0e08ac311da0a444558b8d0dca30440448163896a0f6a044cb8d009a090462b895709960aac0da88250d820cfc2b88567067a0364086803710de02fc05e805900c600344e680c305c612b417f8089020101fe62b8825009a0cfc2b8856d06720ccc15d817102ea00fc0b1811912ae01fc5f785971a423244082889d1a8d01fe62b833f067215c408c895709960aac0b183330ada0aec0ba804b02e200fc3168825009a1b041d283a306961d240068407026a030451b8c4f00fe192c30f858d0cee190433087dd06a60dac3fb8c1118561dfc21485192581062e6f68d47091238320b1c38112ae315c026833f0ae20cf40b18bef0e520e8c545802103160d8605e886e8577315c026833f067a0aec1c0895702c60d845f780bf0e5221bc1dec18b15150d8615d838112ae00044e6833f0ae20cf4205816317de)) (q (ReplayFast.packedGroup 6 0x1a4c15c84d9024e4b721ddcd5b1b2e15b42b38db30a2213ac3588c20872715b4199833f05fe010c0b98d5b0d9615e405d8da30bce00bc1f38d971b4e170c1e68567067a0cac0e6873f045e36cc166851109d60ebc3ba87eb0eca0e4c3588daf0b0e16346cf8d93082a10041b28c1d0b2e307a1c9c043009a0aa410a85f901223082180cc031802175455240ed8aee485c1b240bb867a0bfc19985cf044600bc2bd8579067e15b419c832b1b4e0c04022804719b608cc6ad8173084602ec1dd86930d9e36cc3588daf0b1e16346b78d9308120e4a05dccdb067a0cfc05d83330b9e088c36580ed0852364c2048361151a17dc1e092a888531b2c19e833906660cac2c485911b3e35bc63b820f0c0a4a9c0fb8a40884701142be8567076e10741b683568603369c19e83330b9e088c658857d0ada159c6cb83fb07b20d5c180836106da10521b0c0610d960d845f843019b4e0c042008d9f00f2364a1b0c5f5154217545fa42ff805e159c19e833906660cac020803d1b2e336c6d3841b0466101417f8da3084618146cf858b0b0e0d82211c26d0d962c3c5118c2500ea217c02c805717e20f062ec8aac85ff15e436583f50bcd00be017803d19b601046cb82ff1b3e363c36585710ace0cf41958da7083608cc20283c11b260e741c2840b95ea2f442fb8bcc87830cf401e832b04660ce419985910b1a0d866b783611b5d00be17f8d9f1b1e15e4365856d067a0ce4199832b196200bc6cb83f907aa179c0308da304460f042c8858d1b4e35bc1178daf0c0a2c1435892a71b66010c39f43c19b3e363c36585711b260e741c28bc9153a17545e343018d9615e42f38da300c20cf41958da70c0a10042fe8d93160a1644117402f85fe367c000833f0ada0cf419c83330656011402380bb19b605cc1e0802f1b4e08cc2048d930b2216346b78daf254e1cfc6d986b116720c041fec66d1b550f062b68333067e011c0b9833d008a02ec2bd85790d960edc1e085e70d26088c6d980ed0ace369c20e86b107bf16346d7402f9ab6336c19f802f1b3e363c2b8833d0656369c11983931ae216446c9839d070a0ef60b5885687270cfc017833306564a9c39f89e712fa0b3408e8ae685ff363c2b3833d06720ccc19585890b16161c1178da71b2635bc6d7836119620e4c6cb8045008e336c20e92a70e7e102417f43938d9615b42b383a708020f5420a83f917e201842fb8b0086c3369c2b38041007a00fc6cb841b19b64a9c39f840505ff2c543588db2847b170c30083ad24661f0a11ccadf246e2c8a0fcc52d0ae905d60dd817483c30b9c3564171899e153c2ba4117869a109c1f140cb803a027204bc06705e6237a044c2ab09961584471810a80ff01041e24039812e01fc19c83330ae202242b6847f186e315c065833f067215c408c895700fe02242b6847f186e00e44128333193234a40668105139a35340b8801d0e6502a63128694812f022462b804d0d960cfc2b8833d066602fc43780a91822025c1118117074a179c5f785c90b2e37fc6ed83d51979025e6088ac300a6025a08bc5950152304419e833f017e21bc0db8089007201cc02686cb0d82173c43a85e70f9a17243d286ef02be363c1ea8d9681530cf419f80bf011200e441285710ada0cac1fc83fd008a02a4010840f014212341174115915a0e92054c5cf009a0cf419f80bf10de10c412381b7011200e40398c570d8215c41cf8bef0b2e21d43e687a50dde363c6c98387016d022601c8073009a1b0419f85710ada0cf419c83330112165403c80a9007a010c0228173139a06cc05f886f048e10c408b85cf10ea1f343d286ef016e057c0288c11022a04644ab8037019a2fbc3a78c36822f15b419e833304460fec0764115807202a401e8ca900fe34a42b6804306660cfc0b989cd011201e462b8571067a0ce405f811918da21bc4ab8035006e01440278a8b17de3044561874f038208f2054c03900fe209419f857106720ccc054800d003e007408b895704e623cc08a8b5704ce34ec0828c7a83bb34fc0828c8682c707840eb4115867e0ce401c801d0ae2045c4ab801f011201e42ca8c570ace0cac1478b8d022a037c62184af096a161c92e411589960aac0da86c1021634ec699870304f61e943f28678815302a4044807f18ae0cfc2b88339066634a408c8957022a058a054c00301120cfc2b8856d06720ccc054811912ae045461b80cd139a108c0ba411580fe15c42b6847d0892110c06183db047102a6044807f104a1b2c19f85710ada0ce41ac85af08fa161c22180c3047204544ab4089811202a462b804d0ae2165c1d18bee815300e40108825067e15b419e8333065602a490d800d008601140b982c7178a020c07782230d5103be18280ee815301fc19f85710ada0ce419981dd0182031408a80a904e611f4205895683bb01fc19f85710ada0ce41998119015205c413982ff12ad022603f8e1d06720ccc69082731b86099c5ab40798d9616245b640718b1a022202dccf719da19b467d4039867e0cf41b0805b00fe315c2b8856d06720ccc01c804b00f22fbc0388d2901520e5c23f8163986e032e319827316ad02a603f8d2918ae15c42b68339066607e42c6827316ae18cc61b847d0113189c9124071809601e45f7833f067215c408c89570152016c044807f18ae01342b68423139a) (q (ReplayFast.packedGroup 6 0x49ac39387510f66217442f927b0099217e365864d0bea2cc242ecb150c9a2c4242dc04d167216645234855872618442c8883d00e60cac19e82350b120db442446d7872618442c8883d0ee21204039832b067a08d42c683390dae38c23b8c6110b220cf42c48339041e1dc2428c0830e990cfe19f8567065606ac06081ac8ee30e4c3088591107a01cc195833d046a16243b8837110911dc61c980730b220cac19e82350b1a162419c8771108f388436bc29104711846423858f10420cf4423832b072601cc11985710ace163c256841d0dae18440f18da703fa102411c8df68c23159c1c98073108e10742b8858f095a0cf419582330dae162c42883a30c211b5e2c7858b0d96305460d8c170dae38c470d864f0b322dbc0f18a6c90a337b42048e1a8e6f1cdc60d48478726211c41e807306560cf411a85870a321c8c424c7851b3d1c063658700908f0e4c03985710ace0cf419c832b095a0a4411a883d047236ba410c77f1b5d1c463658710902f208440b8df28f7b166471147858f0a1ef4521859714711e463c88a7d0b2e298a41ecd71044e369a3bfcd9b090e364a308c6110efd209634f8038904310142048de68dd3213403a89f48c231ba49468610902f100c70148138b862a3a3bfc6e917b2166453046dd8b1a0cac19c82910b120dc4251865f0efe1cc436e480f901e21f46b0480f89d213946af480b809a31342cc8a80900315b42b38511018a142a271c4e309c212ec271868317051fee365804d188e1a0c5d947f58b7649223f9c4d908791eb63ea87668d17170434f92850d164acc3d647ed8d96102a3f1cc1918361a0460947e197ba2f543408bda8fab1f543df47df8b8a13ac1d847db8d1a484c3f6479389d21d123c8c6cb17be31142ce8a7a8f0b1b2c3c9477f9b12388c39887579b9e09e46aa4755803a1e12381c68324ad1bbe37787031bed1bbe37787de8e5b12043aa86648e5330a458885f718451b5e36586d7161915163c88cfc872715ec2bc83330656151434a8cdb058e1cb42c78daf0b22364c6d3858b1b3e007c2bd85790d261a5401785710ace14240a285070726366c25680a7090e07a4394472d8af615e43498695005e0cf419c8333065635bc39f814525d61cb42c4858d004208bc6cf87231b5e0a44053827b06da1cc2396c57b0af21a4c19e832b06720ccc6b7873f0a12365c01785671b2608bc6d3841508021b3c3964729803e00bc05381df0efe1ca42fa873796de193c60b47298d9630ec3278b7a8e0737a42458d3e8ddf121c2478d428dd31b2c3ed46d988f6190232fc7371a661ba413e8d728a8b0cf419586d919b615142c8822f0ead148e36585228a8b0cf4195833906661ca42c7822f1b66369c2e092eb0cbe199413a85450e06020c91f465f8cbe0cf4199833906564bac2c78d6f0b0e367c28c87230dfe1cc413c8d37003a12943778d9b06660cac1648db30d9615b42b38d5b0a1e020c2748bb30bee2baa394cd931b4e36cc2bd85790d9615c46d786b1009a1ca42c58d9f0c0a368c2f385e907ce363c1ce83850dfe07045f6864307f91ca66d387291b651f7e70a84891aa11f763b583688fb729d49468bd68dff013445986ff0b362fb23e3c68d256a10f23b8c6cb0ee11ef62cc859b15f51e7e5238a450d0228fa3cacc730022341a3c9cb311482167457c479186560ce41488cf519ae33ec66f86b111311b7636e8e208f0b03040c981028eff0134620859914f11dce060921c8ee32c8c51e859916411d860fe86cb174217dc5d24757805e15f42bc840f00420f2c05392a500191d5613a923e8e9b1b2c5738af315de2bb4568864f0bea38c23a2c7af08791cc6365873125222d842cc8b628e6f1ba413d82811a751cc63658a5114a6165c525472ba4ea075a36cc57b0af21b2c2b88db31b2e369c36c858b0b22163c1c98d9f1b2636bc20086b1009a30a430285970cda368c5e88dab0bce0e741a986408db3369c6cb86cb0ace0cf4195822f0e56161c2c68d9f1b26105420087230a321b64370472d9a6e1b2c19e833906660cac975854504f212ec93e8ad48e57369c394cdaf0e331ac438bcdaf067a0cac19c83331ade227c975471196f6293c2cc8b7c8e07007437746d98db217dc5378c230b3a2f32380ca6f14e2165c52e46ff91662a22379c279247d1bc635886028ddf0304017857d00191b96247827d16dd1b863658b11161e165c57a46dd9c36351c6e186b111951b664598c288daf306c2fb8c14847308e436b864f0c9a2b6236bc2390976194459346cf803a064c05346a9809a2ce42cc8723148d19e63f587bc85c30ce4195829105c212ea31fd29b03b118462cb8a768b5738dc70a87491bc5155e3d985768a4f12041b4452398a22a0c2ce8be68a3315c41d144e389762d643408b5a89c31a1c3428038891b08440e344499c4a10046f844298afa0d5a211c3d31ab90f062fa884700ee27aa1ddc5f516510e4e2b3859108290bfe54c8683156d03be07781fd8bfa17e402640ef8d960aa42fa8aed13061a1c0fe40bb8d96289451185f713cd00be2bc86cb005e02ec6d185e707ce0f346cb8da70b8603bc66d8405112503be36585790176368c2f3802f07ce365c6d385c305fe0cf419983cd196215ec2b383390656010c6ad83931ae216442c78d93082a36bc20083ad0ef21f0438583bb01de) (ReplayFast.packedGroup 6 0xa6419282948f931f241b2498384fa48fa4bbc1f703ad25be238835a92af11c4458495189e613ec2ba4949872e0d5a4a3c7bb0f512516239835a928718a422d42858b160a124a0c4030fb90a16104828503e124fe132825e927b1004449493b852607b249bc6050b4524ce0a481bb02da15d2498c46308712276273889c9253117421d4927804e246a34cc28101d11a5e34c857f0d2d24960ff92029237162448d492388020d8a490c28103b1247e38d832092370e5c1bf48a583fe22940a0845d11c524660ff8366922f0f4c449491582820d5c26685310ae924360fb92ae92170e0c484c45d0281241e8f0801920c124061c5836691fb10ec47ac3cd08ba0d6a479c1f5038d23b6336863a91c71f3c2bb48db86ae0d6c1c1845d11b30d9c466d2870871232e13e88968efb1df41d642c5855e0a4a161c2c30589230e1378203039122fe1ff88929173097c06984389167099c12f42c5858a0d02458c3f306b522961c18366914312041ff80ae913f139c1be837f07fe120444ec3b1259a1eda44bc46304ce233a444c38307fe0df2408c03f068600323fbc34312711fae33687e98f561f4c32c47d785d6088a3e8d01b00223ae23e7c78d08711f2e91483ac8ee7010c3b947c9875a035e1c183cd06ad034606b80d10f8b097c93180e68f6b0d143da47c187b20eb23dbc4e708791ed601287328f4b100c1b445fd8f921e6a077c4d901dd13b617e84ec878317f41e0455d8d8a1572044c1b501111e66362881084ef0d2413b42bd898a0af228cc8690a31147e02387d6822f147c08b41e18d8a07823cbc6c70f891af6157933c8cf71b1c33d41678366059a0b2c1b302c91aee36186ba8cef1b0c35e41b78d8e19da05cc1b7017102d60db80b48c271b24309410f836a043a085c1b5021504360da810c8d571b1435546af8d8a1aba356c6c50d59183e364860e8ea31e943cb471b8f4a1c6a3a1c7510e851bee3a886fa8e1b1e6438646f98f321be23c0c7cb0f01006e3fb801a8f631f043e8470b8f821c2a3d3c7eb0f6d1e863f487ce8f3b1fa43da45778f6215da2b0c7a70ac11e6e3d085608eb71e742b047598f361582190c75b06411b563ac832080371b5400d487d8686486a0c6c1b10319063e0d8818e816f06dc05b4191836206423dfc5c10f7d15f62e5857c80ff0d1c03f487585d6237a0afc1b702bd21ce364887482c300940b0486f805e20721bac34306e91d3e269874e90db07f495440bf837e02fa05ec1bf01790d5e1a1835682e706ec0b94869805e49721e3c347078d06b60dc81ac835306e40d4461b8d96186a30cc6cb0c310d6e1a1835a88af0d2422b445586921152229c34908a50d561a1835486ff0d141bf437b868a0dea1bec34506f911661a4845888b70d2422d43c3868e0f0a1e5c347079504660de8118822706f408943c5868e0f121e4c347079121962e4927090bf030c90741a78372069a0d5c1b903552176017934290b714bc47a475d864215849a2875c90b3139c1d8475f86421d7c3ae4855804202ba426c0c103260a6a424c5c50b7a465a3dfc5bb236d1b3e02186ce846f15dc90487be846308c419382368de3170437845fb8dba07f411c45f38bf617cc02647f18912486239bc6290b091b7636e87368ef70134614859717a11d3634687f10ef51b9e34f8e1c8cd3171492f46118d6201322c9c5bd0b8238922bec5090c4a1a4a28cc02f0ae2159c19c832b051e12bc33445158c6a30fa1c9c02f25290dc601786630cc20b7613a84810c7d09fe3cc86e683cb123c1b441df89d210f2017c33d06720dc401785890b22083a017c3710c2200bc2be827f03ca0b74199832b0a320b242b3839300e609fc20e837103c6077c2c780830b261d3213fc51904fe165428a484795ce2c545898ad50d061d5e3ab8d888fdf27d403b884c8a2b0cf428a83708dbb1b7491a84ba8dbb19343298b7286e30e4c039833d06560dc42c582330dba1fbc42446dd86e2162c6cf83710b22159c1c98073083a1844017857d0af21b743eb87ef102e1c0236ec3330656146416483710b22159c1c98073083a020c2c9c7611b4d0dc6308839300e60cf419c832b045a0dc428c827f0b12163436e883d108d1466308857b0af20f7e199832b0d2a1a4c28382c684ff0e4c41e856700e6107419e832b045a1844017857d0af21b2c19c833305920f7c3eb8817162a2c4c5878ae704fe1a0c2c38e3b05221dc21efc33306560b241c9883d0ace01cc20e833d045a020c1ef8ae684ff09fc6bf43df8726364c2048da686e30dc41ef833d06560e4c039822d107a1e142ca851886e30cf4195839300e608b419c864b0522164c41e878506e208e22c9c64b0b2a164a427cbeb0d022f823f7c5910b1614623b2c9fb00ee213a38fca1300ee2162380c6cb0e021c7c2ce859917991c7e3658c230b362f3a13fc393102e18442bc827f0b2637b470d8e231bfe17c434083b10eea1fac3b2871f06d249ac24082750cc91f5e28283ca8ee31dc456a47b38c5e2c7a3b8cb150c9e2c42393c5030d251c8e3e087d68daf1f043f746118dae18442c885890e451b5e308858d1b5e18442c485910b1a0e4c039832b067a08d43b8883d0dae21543938d7f1b0e1ecc42f885a8f671b2c51d8b110b322c3a393c8550dae0e4c3088591107a1dc4240807306560cf411a823904ea)))) (q (q (ReplayFast.packedGroup 6 0x361a077cda70d9615fc2f485e70dc215c42b38339065603bc0018021004a009c94f81ad25ae045431480710526197c2a284bb07820a7419f8ad508360ecc1bb8454867f12ec012857106724b5c0108567065606b401386cb044e49f42fb8d3306ee0cfc5bd429d86560ce4149865f097618a43658441088a0a7437482270bee34cc19fc8ff01ba27e214ec4bb15c22b6c11c86811c75045637080ef004e008429c834b1b4e1b2c2bf85e7005e15c42b6856708f20cfc14e8b3516322c6c58e8115163e106c1d9836f162e16bc57b8681089f165c711429d8a720a7219fc56d069615c429c84790dc203bc0128339004e369c365832b0c4a0a4c32f84bb053a06ce5bb85f715ad03be29c834b0d9615fc2f485e70dc2173c36085710ada0ccc1958b27074e0fbc5a180ef0cfa18a423c833f0766103c34b929f058e046c0ba829d163e2c6458d8b1d12fe2c5c422851d036614f43a884ee867f03bc3148b430a72369c2b6834b0ae211e414e811485db0cfc573429d9b56117c6cd41158d962c7c58c85f5161503be5a186cb0afe179c59383ef0a720d2c6d385e90dc20d142e7802f0ae215b42b3833306560b245a481c115424a7c08a864b00e211e414e82ed015e19742558a89035a211c0778af509b236ac2278039098718c4567444f8be61b2c1e085f519d22ccc9338ac8867f1b2c41e8af285db0ccc19582c907660edc00682ed067e052c154808315d62b145748af115de25ec152863309861a042ae429d86660cac164802f0d96159c1bf837d0cba12ac1d981ad05da052c0418ae5158a2ba45768af115de25ec568829d0c6613042cb8798822b15fc1a2802f0c5604541bf837d089e2c8a08ac571022a0ccc19582c9068a0ce4148885107660edc1b5800d0472030c71d865f09c52146199832b0592147c4284b49866614e419c925081df15fc2b683330cba12ac1b583cb108e011c0b980ee96871b2c2bf85e7164e0fbc29c834b1b4e1b845508b43005e15c459a88ad15120e941bf8b458cba2c14251862a96871b8459386cb0afe179c1f78aa106960d14017857106720cac3128b4315120a4c45683a506fe0df40798b2296872cd46d34aa1808a103c5504b3f8c622b1a59dce150d62385a59ac33d06720ccc19592a71add0eee6d986b11b5d03be36581fd01de0eec1544b2786961b2c2bf85e70ada1dbc1fc483d8bea2bb240bc5c3112514e61a586cb0afe17a42f3856d102e1b2c2bf85e707de187c310834b1b4e17a43708539107a197c0128055003234b43588d2a8a7300bc013853903dd2c8e1db800c907b0ccc19582c9117612ec41e8ad115c21a0c6d9483d89761b2c41e927d081e1512590c5f10aed2c566d78d9f0d6222b438b4b0f80723134318862f24d2097a586cb2f16562cb4584c68324ed2c1619c832b05252bfe3d587a70b49205e11083f88727205c1c94af98802170c07647eda53a0eb2370c6e118ee003c6584393907a0e4a370c6cb005e1b843f685ae901318bc71c47ed8d9615c41cf83f510111b864328567082a1b847018de71bfe15c464583a307161fb2370c6e11b4d2a8645380a08dc321942b384150ae21b841d187ec8dc321942b384150706364c2008aa10dc2367a550cd9f0ace219420a886d1b2610041c185c315422a741c5877b0bee2be464f8afb8d0248b257cc6cb18460d0c01785710ace171c2f487f70b0a18a431281c1095a2d1c60a86310c9a38da57ac1fd0d962cc42fa8b389273171c49c4ad99bfe379c1c28dd495432af42b8839d0ace219420a8aa0958715b41fc85e6958337e46f283851c452af66ef8ab98032349a555c5c900820fbc1e34aa18e8e1fb254ec78503fa1c023f6c6cb0fda07f457c85f515fd219636585c90bce0fbc4328a9ba4fe363a54ac1f718ed19ce64b8e1b03ee360a309c5c9078d06ce123843105ce14a40d987fd0f9a1ab4357860f0c2619cc35c8320834b15ac2b284d509a20692548c52b0a212a3e022800c951b0bcc1114a8b943a04744d64a89804e07ca542c31503552a0e15b81189503134c266837894fb18144a385dc94f718a428380c508b129e633685a094ef029c04f8a75849a02fa539c0191e6929c600c904494d710041d64a699a8e35141a04a67a09200447724a65901a4aea531c48b087129860088f0894bf18142cf864d0bfd27f67fa80111d2527264e489fd1df1297643e841a94b7412c0088ee894ab0d6c22e863c94a7141c06289429497154c0d548f3842223ca0e2c1c514930cbc19a8272948b09441114a4384fa098a18ec349063904b61a4812c948306a40534a3f85de09241a04a3d997632e41a04a398cda169251bc27b04bd18e633686389467096430e4a258ade06ec0df83f700d5288e12a8618943f09940e44a13a49248f43d59205141f09ec49fc1d703ea24fa4c2d2110aee1ddc3b5898493fb004482b48a5890e22924fdd02500223afa49fc93f0391273e2c589ce93d73f2c00c8f908d33122c34c49e5890e0d9a4e7c20503dd19de0089072890b121433b49cda42215dc3bb878d075a10e41ff848106f5272e24080ae939300640098e7e9377083413781c89367136421d48cb8916232a3e4d2110aee1ddc3e449af9cb600447c349a1880207923e4c76b0f91264e314845908ae12444a8498d81863fd24c2c4030f910a661e68354852b) (ReplayFast.packedGroup 6 0x1ca65c78be50d062f8a393cb930d022e4238bc7030e2e36bc3368bed0e331ac46d3471790ca19f42b8856d0ace36ac3a4850b095a20843f0470390ca1c0c6cb8d8f1b5617143d492270e2e088454d47178d9617bc45b83cd08ba0d42381cdaf0cda0cf419c83330656363c5e992dc8dc323341b4457d86660cac054857d058d1b3633686548d5318a439346358ed60d9207ac29303e1016e07a85c900b61b841a285f3805e16122f8c45f11c5151611381d4855321bc14740f581ea0aa402d86e1068a00bc2c285c71bca004c64f40f581ea0aa455e429b8ff617dc14d8aea8a73008409644ef901a1d6a261c12d08350cfe2d78d9e85c303bc32d40f58cfa0aa4370802f06720cac17083bb0e2e03d454442e186560ccc19c833d25d6365c33e82c900b61b84017856d0ace01c446386610a16366c13a848109ca1fec937843d0f1e1d0c12f826505362c3c3218daa853717dc19f40f58526009c456867d06660cac164802f0ae215b42b383a506fa0dfc20d80f501e6128c285829b0106203c5dc42a98dc200bc19c832b05c2192c26184ef04ea0a4401381ef1b4e1ac41548dab00b61b84365864300aa07041fa85ee89df1b840178a891b4e0b84261864b0e31130e370834500b600bc2c285c71b650aa6170864b05510b86370834500b600bc2c285c705c211e664f80111a590b866d786e1068a016c01785850b7201c433084811b2e0b846cd446780f2367a227caf50d961ca221ac4e508790b86272874485531b8403c8d9f0dc20d1402d802f0b0a171c2dc8db3055236ba165c5f516650aa633686b103fb195c077c7232491016e365857f0bce0f346d3805b03fa03bc1f3923911260a7664580111a3906ce923825e822b197458240ef81de363a02dc6cb0afe17a42f386e1005e016c01381ef022a0fd414e8039167201540d982a8853b0a742bf8115005e369c15487f70c3e0eea154c6cb0afe179c08a83f508cd0a7608a802f0dc2016c01381ef15121b2c2bf85e90bce0aa432e81c106fe0d4c14e8b37159a18cc58e429d853a0b82154c62d0d9615fc2f3811507ce1b84017805b1512009c15482ca85c32cfc58d42cb868a00bc2b6856706720cac149862b168a0584061837f08360d4c3b9827685531b2c2bf85e7022a1b841f3802f00b62a2413a802703de369c2f48629038236bc03c86cb05522ccc59b8acd0be2193433686330aee1f3c70642a980f20f3414e82a90cda18c46ff8e0d158e170c1a989cc85530a7401786cb16622c6c2f8835324920dfc39184810cb10a7631782e0822b1b84017805b1512009c0f780ef1b4e1b2c2bf85e90bce15c42b68115053a37841658de30d620aa46f28b370c5211e40e08b1b05c318d456542cb9bc200bc2b8856d00e2189432e8dd708f237946da80af089e0ecc5868681164a10d458e42a9853a378433688ad1bb50a76310861f1bca1ac46f14115805e1b8402d802703de2a2407786cb0afe17a42f3856d0ace0ce4199832b00722ce408a81b31bc21884311805505260fbc03387b50592142c15441b38c6207045674115967200e430f81c10986378202dc0ef0d9615fc2f386e10ae215b408a80391672016c0d980710c3e0a74370856d0ace0f9c03c850b165e1b3403c86a88367045459c804d01de1b8419e83390366378c03c82cb1c4106ce08a8b39009a03bc370833d067206cc03c82e1059716641078a46853b378423c87b2836735d419c832b052222646da405b822a03bc19c832b0c4a016c1488d751b6a22646f1411581de369c36585710ada0ce419581150c4218a4312829100b635d46da8de308f2378413d81b315be18bc570405b8d9615fc2f386e100f20f9c31286290c42369c1e683451b560ce4195829100b6361c6bf829d1af5016e39f805b1b7638246ff827b0cda2b7a02dc5710ace36bc11c84b10ee6106c3b88af5080a016a14ec5c30cda2bd4449411581de369c365857f0bce1b8401783390656045413a88bb168a0a441478071004a02bc14e82cb1aea36d46eb8de1089e0ecc58684e124ad113e6eb856d0ace375428584e516190b2e365857f0bce1b841a2856d0ace0ccc19583e70836142c3b982cb101e2bac19fc68316590a766f28d8907ce01e47058e23193e170c486411581de369c37086cb022a13bc24084ab09460cfc56f8add15c217d414e8ad51bca0dac03c844f15a513be370802501de1b2c2bf85e7068a00bc2b68567067a0ce405782390cca378c71d8d8707ce01e464e820f083638840fb87730a221e7a19fc0ef1b4e1b2c2bf85e70dc215b42b384810956128c59d833f0d620a746f183e71c12142c2728b2c867f362471d827b1b9d0a766d38b3b01de1b2c2bf85e70ada159c35886811bc60f9c285843d09de2ca208ac0ef1b4e1b2c2bf85e70dc215b42b3811500e2187c332829d0a8a1d5c29c8b3316621a0419f8b291b6a0f9c28545398eae120401786cb0bea14e459b8b1306d616bc57e85971afe351c13c8dc28a7317d42b685670d0214e45958b110766142a2a2cdc91a9a09e46c245398d0218bc19f8dbf086e13be3c68b20867f1a045848d4304f235f214ec02f0d962b7c56e8ae10bea2b541b585af15a6165c7118e0d1c3a370c3408b08822b1b2c2b885670cbe2b7c57081150d6208e46f284b108821d2440481b2822b197c71d8dcd0e06)) (q (ReplayFast.packedGroup 6 0xf7426384270d421b043ad812f25720a921eecc5907a6316a1a6c4231abd0a9633e838300b6045c02682990d021a8435182a50d3e0d341c783d319150d362b685670a16013401786cb1baa37841ec86230c82059c2f986611372193445a42a5879a1b2c4de835702ce0f741ec8dd4825f045c14c86a1098e1b04213875910061e8c2ce85d9079a1a7c02d804d0d0219f41c186cb0ae215b42b382a5069a142c3fd8357025e22d451486b50c9a063461c80d909610d3614c8117079a016c026868107061b2c2b8856706720cac1a480c5069a04dc097813b14520c240c6835701b222d4327864d170230e414b92e309690d361e6811705321a7c02d804d0d021a0c33e83830d961fec1ab88b50c9a2eb422585f30c822ea41a68de0854b1f9433e8055005e15b42b3864b036e0a94216850b06921c62216c6cb0f222ad40e08b4a8533016c33e86cb0ada159c199832b0532142c62384e107ab0b245de42138426158214cc6cb00b6314440f8383022e16f4017829907aa161431187a90f76176c1e68357116a19b470283d31bc10f562bf86cb00b6207c01785850cfa01542e642998d96207c393411780aa368a02dc05b0706165c08b8055053217142bb92331c4a01542e2856707aa112420a8afb0ef50f562e2867d06660cac1698afb0762136416487508533165c302869f0ba60f5434186811c5e19f4199832b059219f402a856d0ace2e6414c83f70e92142a1eac67d00aa15b42b38333065601841fb8e2f0e920b242858750871b1ac432a4305805e0c1422742d3805e0ffc1828af4822f016c2cb867d070601542b6856705a6045c30285d7181a0fdc0a0838d0a16312c1e8c4e51c210e3622e856d00aa30341fb85c50e921ea43d086371c5d045e2cb805b00aa1c0c08b8e2900e209066f8838b1925045e1c1859700b60f54025870305a6090462b85c5085a01542b686b30d62492430787b10f9a045c60683f702821d2422e86371c4d045e3c1805518ba1b0408b86371c4e1d246ee838d07a21e8a1eac0550ada0fec65f83d518190b4e4118c5700aa0b4c38187271c521ac471243d586ae0f546ee47278cfa015401787198c4e21e2381c67d00aa15b42b38e0f0a16139462542d38b8a181416985df928e177a169c3cd07a60d5c6ef422d8f421ea202dc0551c021814701405590ca365c116805507060d5c1e6871905a622fc02d422d845a367c27180548d7f0e3c0088d168b3732440088d2089c7363c1c78c7687770e0c291859b0b2e2a1a02dc0550706016c017830583860df2169cd93045a015443282d311ee100490342d3845a01541c1874706ae0f3440b8da680ab08b402a8d9e845b22b435f40a98f1610ea02ac8651b2e015418284690e0602a402d833d06561c9c11682d31b660eec0ed822e85a71c0c05482d3005e1b2c33186270bd236cc1dd81c11b56366c272876f176a18c45db422d8e4e015418284690e0602a4169802f0d9636ac11686630c4e17a46d984e109c6366c12d876f03820eea3b7cb4d169e2c245a8422d88d2015418287030152020c393805b067a0cac3b781db0d7a2134116476f88d20154182870301521c9c1dd8db28e4f015418284690e0602a4432802f0ada159c28583490c4e1612381c02f06660cac15c82c9058e189434986610cc61364283848104ea49bc6cd4469867a0ce4199832b25d5049600f8124860b0154432805b005e15b42b3833d06660cac2bf85c70cc608cc117801f03b60b246d983bb0a1604b418242d38b2a219402d802f0ae2159c19e83330656187c42e86610c82117423485c7045e076c16485f30776382c6e788d11c2e01c43a4839d082a0b4c38045f38ada159c21f850a88d3187c2f983df8c3e190422e802f1b3623446c6405587be01542e384690c421a5434986410c860ae426c845d04ca49cc6c644698e060f7c02a8daf08d21c662e18da688d3171c02d86cb067a0cac2f383cd08d20d0c6c6855724621d0c26c84e70d2e356c11982b90ee6290c69b44699b56363c22f835188d20d4238bc6d30f71015602a8db287bf01546d98d9b0b8e18a41ef45f3869217ca381c8650e06015470585c70e4e1c5a381c86500aa382c2e386cb0bce0fd465b800f1915195e0fa8a1e87770eec32b46bfa542016a32bc6bf09c2202a1ddc6cb077613843408bbd1782166452c43bb8ff60a642cc8a7f0d06295a14ccc4b0d062ed202ac2990cfa1654432805b044a00bc19e832b1b2e36bc2e286571b5608cc1178da7003e0eec381834500aa00f400688010e3202bc1ff82370de11d4662684e117851c6633e86170e32188c22186408e3319f42b885670962366c3b984e501062ee2381c67d0ae215b42b3839d1b2610543a484010a1612b43bf87e28caf21946cb85c50e3219b402d92490f561c8c3d386570b4a09d40fa802f067a0cac119822f003e07c214cc2990e051c9e365876e8e2f21943658ac2853321943938717005e016c0e1837f06fa0ffc33e856d0ace365c6d785c50cda48445f58bed0eee213c34083ab0a1610fc14c47279b5619f4199832b0e4e1c5c3a88623005e016c0e1837f0c8210fc33e8be50eaf0eec6d34751805e1c5c02d834503860dfc33e88650ae215b42b3833d06660cac28584b10eae1ca43a882cc8eaf19f4199832b0e4f0b2439347518ee608ca393c4e10e4d) (q (ReplayFast.packedGroup 6 0x176e19c832b051e199211bc23711dd0a4625582908ba32edc08e89c08b3b128c22d424580aa091471643018d960c022cbc5f51125160e60685d5154d150e273843a854b00bc152438d804e07c2077c0ef0719148e22e835089c723c400642cb80721b2c1658b12898f01342e9803888d3013401c86050dcd112601181ee886f49d4935442d8dea3772213c6b10f8d09fe13f807c8847011c28283c8880f1a0450643fd808200321eecdb30eae20946d542ed8ec20bb21ddc04107d20f1a1d4c5d70baa2e6a1c8c8ad1b3d0e261e685bf11250d8602a856d067a0ccc11183fb19620f641b08da6870310146d3435f9c6201c4708434d880603b2182c3cd0fd90b4e2b384151b2e045c02d85950d9615c41d18d9305764882166c40710f90b062df893c857718142008bcc8553377400c8d228533168c12ec7a70f550906654801118c908a624388e281531934114405b80b60cf419580a90ace1054120844f045e08cc00f805523fe0e0c2ca86cb0ada09747008ad91bce18140a08c2308ba0d34924835f07f61e2c21c8c3b10fa110c6fd425d84ba10046c9425d80aa1b2c61186051b45090602d92071be504c62df921080b70e0c02d8131048201547168e0b0b7e22fc15d8e348483015471683cd06ae09120e7c02706fd051613981ca8263369c08b80a9070600bc2b383050836008430282d3028a04c490887ab0faa1e9c47785a1044a07d40f78a95005e0ce419582a91b0d04c60178567067a0ce4199832b0c0a0b4c182841b24221eac01087d50f4e1f4c1bf88ef0b42120411281f50cb207bc0e78d6e825f165409d870081ef09f43f440a980b60e0c02a802f06720cac2cb859d0152136407b8131048238b4097869705320972120c13101ee165c02680a90a7a167402d83830b2a1b0419e8339028a0b046308d89041e327c1dd851b04810b0626c802f06720cac34b825d0553189414cc2a90cc509762ca833306560b1c365833d06720cac148825d0cbe083c528425d868a00bc2b3802506fa1dcc20d42418aae1b4c263859d07221e8c95781d7100a0c1c14c423d844e4aba098cd97026203dc1c1802f004e0df411283ff0b2e369c2718357079a08f2098c0f7070600bc013837d0ace106c07b8027005e07cc13a838306fa0ffc1bf83450152136402d833d06720ccc6d9869705720b342c285b907022c14038824100860b04006813d013a02fc1c481cb0262099413983cd0c82117412e8dfb11a236ea12ec3ad0ef248f412e8468871303dc1a2802f0b0a16e401381f304ea0e0c3a98357247e1afc63d4381868a128c3b98240859b0ccc195865d160a1dcc16342998c9e1aea0c6c3fd1b5d05ce2b68333007a010c0b940f7815213642ca802f0ae2159c199832b059a0e2434b86250d26198c3308581031a0b1c07b84af0e921d1a07bc0550ada03dc14c873307f50a661c18380831b063414c8df50716326214cc2991a32004464342998ace0e2405484d9059a189434984150b7216742cb8383070a0e2c64586cb07ba0a641d48c2514de18c42ec8b4703822ab214cc6cb17e20d5c14c43dd879a24f464b438980b637e41c58c9e859b165c026805b0706165402a82cd1c5a2b0471d8145028219b4326845d249238e43c587490872385a166c0a909b2165c026869705720e242c18621025e0514166866d0c9e48fc6e443898152136434b82b90b2e013434985b90b020b34336864f071237d432182650aae1d0c12e8db88713165c0268581059a19343368567082a165436585710e8e365c6d38dab08021d242568c1487030d5c3a3434d87060d5c56c42cd8ace10542cb804d015214f4263805b0d961b0462f8e091bee38c49308389252630941e6851b047a1e8c18388050d7509062b685670666090215dc595005e04ec152c37d03862a72120c50d25ce1a5a0c6c055048102a60548116825f015431086251c4e19b471440a98b2e0e0c2ca81450152148c3d485770f7648cc2ed83cd06ae04bc1d883ff0e8e04ee017833d067204ea097c383079a04ba054c145070602a41e6835703190a662008dde848b382c1e98de4831b365c1e98d8e828b16fc2dd8e02815348c4054413b848a0df2054c05b1c16165c1c180550ada04ec1fb814108ba05147028749249202a46fd414588ba00bc316866d0c6238243128661090205146fd87af086d05163658339066610fc1398b4a82770e0c097c3571baa0e3c645405b87060154365856d0ace19f402d804d022e16f414c86830d021a84351869f025e04ec0a283f71802142c0c692310ba238120c6c6cb0ada01541fb85671802142c026802f088a17cc3308bfb0c9a48c47044145828206340a292490f1611741a58749054a120421b92311bf50a96026802f0d9630e432682bb087616aa0c6c67d0ada159c2858749028b48c4702413b809a0154365856d0ace31145dd8c070a2204ec0a283fb07ee046c4e28a3100960504184854702ce17cc38783811876200c4a680dd031904be14c805b009a1a0c33e86cb025e185c5dd412f8532016c02686810cfa15b42b38333065604bc08d8511059a1fea097c38300b60f3414c811706ae16f4026812f0a860a940268afb1ba90a9608b85950706016c1e6829906ae013409786b3116a1a7c2b8856d07a62b6470280710c3e1b62097c11707060f3414c8357069a) (ReplayFast.packedGroup 6 0x14a40b386ed25720c84306875a831325e40328830805b061c26581b50ada015408b806107ee0d2c1fd804b007201343608247086204d409d879b11ba00b405c413b8a5214844d38353136d04561a5804b13c2259c03282e70a5220e40b381350dda28543fe83530d5618bc513406380ba070c02a856d022e01841fd804b009a00e42ea806313c2259c03282e70a5220e40b3815f11ba1c52031c4cb055606d42b68055022e01841fd804b009a00e406c829d0b7e1b0406d80dd097601640328063048e10c40af86eb11ba4ca408a82e1036d045635386a50daa06243cd406389960aac2b68055022e01841fd804b00720a742df80ad10620b9c2948167160a1c4c3258071265206dc09d862f11c501662b68055022e01841fd804b009a00e42ea805b015a0d14040857112f22acc173852902ce1c5437688dd0ffa057c355883f0c5a18bc02c8ab1001a110c23e405d8ada015408b806107ee0d2c1fd804b009a00e42ea80d9015a020402e806700c62784464883f01b6037409a84bb15662a7c08a836b06a61904557809f156201dc3178cf6838715b4199811b060615b402a811700c20fdc02681c30e92084c11a866d111908d6056856d00aa045c030846707ed084e0568071086615b402a811700c20fdc03c804d1c4218141af41c3823600e42b685670a1a084c0e1862f02760a742b68055022e01841fb85bf015a0204017889f09ce0d4c6174213853a045c06c85bf015a020401785710ace192c25880af07fe04ec245889c838715b408d85670a1a00e402d829d0386139c09d41c39386252c15584cb0ab904ee056856d00aa045c03083f700f201340ee8e0c825f07d42d2405b80aa02b402d8079055204bc2b68055015a016c03c83f7067a19f414e85670656018435882a5027622d4038850b038613941178617053504ee152812f0ada0154056805b00f20fdc03086b10cfa159c10982e50a22142c038813b1bc5084e152812f0ada0154056805b00f20fdc03086b90d6e1b2c01785af053a1b0419e832b09ba13ac3408c09181a17dc30385f5160e2fd411a809b06d601cc50e8bff0362063c25e821285cb0184365833d065630042fb822f16050a96456805a80c3131c03042398d9608e45528ab70ba62ad211cc2110d96482c180412f815a016c03c8abc80b701546d180ad025e01c42cd805b08660a742e28239054a16ac71b83d30c46148c32042a58b360a94169c6050c210a9611c812f0b36016c14e85c51c5e1d2431186411bbe11741e98350847302b409780710b36016c14e85c50d3e36bc33687ab24921e9c3d885a50cae18e2097c2391c1a0a7427285c51c1a02b4040829d005e04bc92c83cd08ba0d6c172423980aa08e47128239054904be908877724921e2c09783aa854b0a941698e1085af00bc38e42d3853a17140568081005e492490892590f161ddc22e843d090202bc1ff83ab079a0f4c1ad8dde854b0f4414e4239853a08e42728d9a8473366c2b6867d0ace142c11c86050c2e1fea11cc29d0b8a02b4040829d005e492490892590f161ddc21e8481015e0ffc1d583cd08ba01541ad842c83bb181470841c380aa383c1e98dd6827702b40388081002e0c74663412f87fe49e405740ad85a6367c05681cd067a0cac117813b0ace070c09780ad05ae369c20a808305d904ee09d81c3815a07342cc83931b2504ee056873f05a6367c097c0ad039a020401786cb0ae2159c19c832b0b6216bc0fa8383073e0d0c3b9812d023212bc14785190dde197c47d816303ba3462056c599115a183a040c33d06720ccc19580ad01020b4c1c88d6e810302b401786cb004e009404085db06ee0dcc2d781c31afd020605680270042335c19e80bd0ace0cac01281ad005e1b2c19c82971b0e02041bb83730b5e04ec6bf805b025e1bfc398864f0e3d020605680271b0e0ce41958025052e008466b829d01021b742028d82815b0a7402a802f0d9615b40e682a50b6216bc32a8025004201e41b78373015a221c1fb85db047233ec7148e31116a089c2028b0084730ce419581cd0bb60a5c2b381ad0dba08e42fd8d4b19ea0a0432c86e88cab1b2c01782a50b5e0e0c2d881f5039a364c32a801d1a6e19cc28c8dae8d43120413a81628ce7123c14081628cab364c15281cd07270e4c66d42a5854a16661698d9e854b073414e85710ace0cf419c832b004a008496b81ad017a083c152838306de0dcc2ed82970caa16646698c6919f607dc14089d1149e0374454459986720cac0e685db052e1664388867303ee32741408c708ce7275c53680771075166619c832b039a0a5c2b892d700aa16643398d4918e235442df81f70ca22bfa339c28101c2037c64e81f711091666365865916e229342cc8b728cb312ec20287650c9a38c232ac339065607342ed82970ace06b419e833319da29a471086dd050212ec3f7864d0ec90a966cf81cd004a19542ed83770387016c097833d0672083c0108567065600940d681c3054a1e143398cf500f6275232ac33d067207341078021017a009414e832b052e19541bb865900b604bc37f87310d4233ec2028e308d43159c19581ad0502193c38f8cd28cb3073402a833d06720ccc1958ced1c3229a471085bf05021eac90281d724d619ca32ac0210ace00bc20d83788c1f0cf419c833306561e522f9c1051a41)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21aa045c6cb1462022c433413198c2035462f40bb8176369a06ac02f118102ee05d829d022e16fc0b380d5075a1ddc14e8131022d059e2b6805501760fdc04083fb00ba062443e80d9027200b43658a3102ce045401680d90d9615c419c8c3b01ba4b5c4a641158ada159c199832b0256113408a4189805a159c19e832b083608cc2274167809a020406c805d00aa15b405d83fb07ee04e4365802d14620c242a3811700b60a742b885670672046c18e92d7129a037461d84b10c961aec402871b031e054e20283888273159c19581ad0352019443e40d581b215c419c856d00aa0fdc056802d25ae01e408b86050bea32442f98954817700b408b86cb00c2301c05d8bf30bea00b406c857106724b5c4968c97020a349a05dc02d01b215c419c80ad01aa4b5c4968357022e1b2c6038583067a0ccc02a805d0446159c19580bb06d62ff406e8a1b00ca06a206ac02d0d96301c08b8061053a16fc06a85971bbd035608b802d0d96301c030829d157216fc2fa8916819b041469640bb8102159c52e40598d22051a016c059005a0364056808100aa00bc2b6856706720cac06a80bb0272017403180cd00e204ec3148293022a1cfc223844d0c8202bc20d815303e6023403583f700f2059a0a9c339066609cc1958293067a361c32f8d731b0a341c3268152819b036401680d5019a01720c3c0111cd106163d587a7126d03362b8833925ae0a7408b85bf0ace0cac6cd8d0f030a12c41498daf0c9a193c4c788fb019a238a0c2c32b06660ce419e92eb1b3600bc31283df0cc619846d582750902225a0b3c18d1b3d054e1338b3c828b26a450b811d172904e602e833d0666015411183390272054c310814482a702b406a80bb00aa15b41fd806300b2054c19e83330446045c02d80810d9615c419c8167038e072c139864108f60d5c03c88a7041e04fc04e809f03b60dac0c285d516d228740708bfe830b28645b380e117f5059e2b8833901b24b5c2b68567066625cc55489dd118a0aac26580dd154612c4325855d0c5a18bc318847d04e62a4a0a9c6290276045419e833300aa088c19c84470c82051208ac3330656045209dc0c50a0e052205dc05901aa02ec02e813b008604fe2b3841b19b6045c14e838106c104ee19e833300aa088c2b683fb022e488c34b84d9027604e409ec6cb027a04fc1d48b96827f1b2c54585d5143204744d5413d952e25cc08e89dc8277045c14e80b3248904e608b829d07b2090209bc95913be04844ed41338c5204aa05dc0bb1b4d04ae2868115858e1a5a05dc03d067a0cac1198567083600fc02c81150176336c0bc8d5a822b0a742028cda81ab15b4199805d01aa045409c8302822b15b41998697026e0c0a06ac05d015a0d1404080d50d2e00342b6833302660c0a06ac0ad068a02042b6833309c5017602d8db280b3036405683450102159c19581ad0352010c02c812b0019016606c8567065606a40d68043015a0d14040811501aa016c69680d900ba15c419c92d700b202b403c805b1c46045c365894f0c0a38d206ac0d500ba03642b3832b035206b4021805b00aa15c42b6833907ee018c062806525ae34b423d8245125e03345fb40d580ba03642b3832b035206b4021805b015a0d1404080550ada03541fb89ad022a091206ac05d0d96271c06c8567065606a40d68043005a045c02d80ad06720ccc03c8063027e04f406280651382267c6e7813b18c2388c70b853d0c960b5c30584ed04e6262a02ec05d05ce054a02ec0d90ace0cac0d481ad0086016c02e80d482cb020402a856d07f621f41fb415381b2159c19581a9035a010c02d80d580c603642b3832b03520ce4199812b018a019470b8dcf02760b5c13980d48277373c70b80d90ae2159c19c832b052612c471d827d0916263a06ac5710ada11f471c862f0c62262202ec0d90ae20ce496b852901b2159c19581a9023606b4021811700b60a7402a802f0d9615b402e83fb027618bc35587fd0dda05940b380cd01aa0f6449588e50baa23140e080630b6222bc03287bc8277017409d8055067a0ccc11181ca827703642b3832b035206b4021829d022e16fc02d808106720ccc031812d00ca385c1398dcf05ae38ec09ac48b11c504560068065827e04f434b405d8a5203642b3832b0352046c02d804b02ce1bb43fe86ab0c5a18bc31880d90ace0cac0d481ad0086016c02e8063815a0d14040800c80bb03642b3832b035215c42b68339066604fc09e80c50d2e09cc23e8d2d11d201660828c9e805b03642b3832b0072240c01681ad03520174173805880bb01542b6811700c20fec03983f70696012c02680390baa016c056834501020a74360806300ce220c02e8189036a132c09f813d018a10c409a815f13861a5c09d826b1c2e137c2b04063859a25e202cc0550ada045c03083fb023601cc0258039009a016c0568081005e054c29481670e2a1bb446e87fd02be1aac316862f00c6019404589cb00b1018e2b8856d10c60c7423e405d912225e2016c0550ada045c03083fb0096013401c85d500b61b040e1805d005a228c44188c903620b9c294816700ca1c5437692b9105223743fe82470862057c3558185030e0c8433a875a805b01740e180550ada045c03083fb00960fdc02680390baa016c36081b50556132c0318115030a061c016818905ce) (ReplayFast.packedGroup 6 0x5c6179830282cf030c252862708ad05961f3861282a707dc2d2871703ad04fe26784d701fd04f609e85850b4e186a09ec5e10c31040601284ab015d03f607e8003020104e628186290792001c22c413387ea0d5a098c52d0a621162095c06f00d6094c05e402d805a28fa08bc02d122904560168932821300b44c94107805a254206ac02d0585033601681f8817700b40b840b3805a22f2041c02d12d501e6016851280c300b42ba4055805a0d02026c2cf06460b4201cc2f104e500be0bc827d13e900b601680390b960154017833d06720ccc195804d1b5e4bac03c84d90d2e0ae41638047079601846c9840f1b4e08cc8ff923f24be09d45448d6e80c300b401c85cb00f21364199832b0d2e0b1c02383cb07fe0ae403086211b560ce419e92eb0d52366c0268daf0ae2159c1ae8487095a020c3b48368810748f43c58261087218cc28a407980aa00e403086211b5600b42e586a91b360cac1998339067a369c8ff85770f1a10ec23192dc80c300b401c85cb06660cac34986950a120b1a026c02d0072172c2be40399b4e045c01c8079009a1814030861f162a11e201ccdab08f201e401c80550d3e368a03cc0551b4611e402a85930f5e02cc03087570c3e11e403c869f1b921a0434180550b261cb421e407980f2120405d847909c202cc02a85930e8901e603087570176187c6d5847909c2369c05980550b261b2c19e833906660cac332827500f2367c3028c510aae15dc3a1878d25d6097c319843a80f31d5c332802d0176020c0238da7065600bc3658567067a0ce42d788ad045e0a3c03c80c10dee00b41a38772817711e46d386b90d6e0ccc19580610eae0b240598433005a00bc365833d177a17dc2fa860515e22e8c1178233039a01cc207809b141602ec32e81db051a2ebc2d8818a81772f0432585710ace19945ad84af0542036414181910e361d2a059c0b300c2366c31387568167018423c8055007202cc30f86271c261a7c70740b38166366c02a80bb115a22aa05dc0610c460f72059c06108f201540598e191c363834311846881670134030847900aa02cc3118da300720134302869f1c5d02ce02a81dd1c1d02b61139256811717445164081823e267a030c05500c2368a03acaf115e61a0457540619b4e11e403a80810d3e1a0402680610c0a00bc36585710ada36ac6cf86410b5e0d4c58a88ad10d211ea040c47900ea13843658333065600e404080390eae00bc365833d0656022c117807916660ffc30280ad067d022e01c808b0ead02b60178661067a0ce4199832b045e35bc03c837106d6364a045c47900ea13842de802f0d960ccc195866304ea0b245788bbd03b618142d8923f1b8502062fb83d480f321b4165407588f200bc199832b059201d434f80390eae1984331868b0106120423c85bd005a155c2bb86d30ed61e3403c87fb0a0a480203cc275090200e401786cb067a0ce4199832b0c0a17dc2fa8d9f0b6216bc0fa838303a60d8c6b78d9303b60dac1654075805e01d4330807908f101d623c807500f336bc1698b1480eb36ac03a886907bd01d6320802f0cc60ccc19582c908f20a3403a807107bd01d62b88567095e1d2421f88ad073a1d1c394406587fe0d92031c5a311e6177202ec1f50391015e20783ca805b0174031802d00ae045c056834501020a7402a856d0ace0cf419c833306560034032803d0086088c03a83d9016601e42868a3d09ce08e203cc0ad010200bc2b8833909460584048811901f501d60568345005e020402b800d00ca010c03a8585067a0ccc02a803d044605cc08b8063005a01e40b0885f01221a4409e8d5a80f302b40408057068a00340328043067a0ccc02a803d0446045c031829d0ada159c28682391b36139c6ad40758ada159c199832b026501960168065015a1ed409f4065815a00bc016856708360584195856d066604aa031c05702ca336c14e811702a6369a02bc0570059016e2319258805b00b469b40578ada159c199832b01860304095402d822e016c040829d00aa00bc36586c10ae215b42b3833d06720ccc06c802d0176131c1e783d700f203340848c3f18a2175c55f822300ca28d40d8805700c6045418e84b125ae192c04580d5098a041c6198d131a3e234423e4057805a04240328a35067a0ccc02a811701761b2c62885d7157e088c195803d00ae0624119886b19ea01d459b406581b203340168109067a0ccc02a811701761b2c62885d7157e088c2b3832b035209b403280628213036401680bb022e15c419c92d7011631dc0da80d9005a1b2c05d81170ba60a741eb83cf098e016c3608105021204c451880db01aa2e143258b0482630364066802d0d9602ec08b85d3067a0ccc02a85d91576088c14e83d3010204e468b40d58a8e0c2449a40cd817600b406c811700b615c419c92d7193e0334045c6cb129a174c4a94079822e02ec26380790ca6192c01680d906720cac04585d305262e22045c1170176131c03c86530c9600b406c86cb06720cac1498b8480f3120405d802d01b2045c02d80ad0d9615c419c808b097e120c06a8071116a01e46d38e2125ae18144a640d59c2e035470a408b80b6120409880ad010200bc05781170176131c2a0829d07ae0f641e7802d0d82159c3d1879b100a237435d831906120c1c20d8073016a022c2e98b37011a)) (q (ReplayFast.packedGroup 6 0x47451442f982aa0be45da408b82aa06e40dd808a85f306e40dd82fe85ef1ea43d0863c85bf01041e442d9890e236a004c1bf0372002211cc33b065208ca004c009000a027a0c1c6b10cb505fe2e4804107de0f220bec239075d057e272923082bb16f41d6415982b21a143418a2e82b3101c5024155837206ec0a58d588153008404e4075837206ec0a58d5902aa06ec0548075024606fc0dc81211056138c4b08431048e1b240de887112ca146c16d821505fa05640dc81bd037621c40d7875d0556258a0acc4cb12c5055605481bb0372056203ac1bf03720cec03a883302aa10c430c8a0682ab0cec30c80a909ba137c26581af037206ec03a895b0a3a055410a853d0ac20aac0df883309c200ac0adc70504d6144a0acc53d042905560dc81bb0d86085203ac1bf037602a408f882d09c6266c21882470372085436181550a7e137403a81af01021a5c28d8e2b1c66181426f82ab09961d743d186a70fca19ea0abc1c1130d05560dd81b9054d02a6054833b05ee06f4054890f176a132c15582f9037626640df8853037228140d7824708620b6408582df05c6055c0ad8b411532247401a81c114ad042e0aa8431048e1d74190815902ba025447c815f02f2042a0aac24702a9022612384cb05560b9c0448155830606040be8321012a23e4212408985ce14a4218824709960aac3ae856102fe05ec135815f02aa022217cc0a906761b2417bc61917650b660dc8a0503760a9e1848214853f23e404a84c90a2902a60dc80a9090a047414f84cb14550a7e0dc8485023a06ec14f89d9042a02a415381bf0372047441b8243006a0b640d7833b0d860bf41d4832102aa025405c843109d90a7e0dc8485023a02a414f82ab14550a7e242811d03720a7c17c82f713d227dc0ed833b065208ba14fc485023a06fc0dc883706760a7c12384ed8c3228a214fc485023a06e45158485023a06e405481bf106e06bc27682d90ab212e419080950a2a284428c8a290ebe1ffc24282d9023a01d40dc81bb053e28b40f086ab0c6217544f881c1026d146619d85ad0c39145601b842f0a27043c0aa80b889db06e43638a2a890b06ec24289c0875300d412183a9021d12160dc81bb12be0bec05482db137e0aac26586970d8a06ec0df882f0372257c03a81af067638ac10a854709da165430e89bd048e181424244ed837206ec4af85470d8a06fc41781af09c626f412384310ebe1d743f386a50cf5138e19d861889c306fc0dc8833048e281a26fc1b90376282408f899c810306e40dd808089bb06e40dd81bd10f6047c447442582be055408542ff937e0474515429f823a14a451640a9837206ec0de889b023a220203ac1bf037206ec10a84dd098e214c03a80a9047e091c17f8a23176502a60dd8999176e14a417381b9140a151c18486c3035e0cec0c883210ebe201c3f392bd053e2ecc30e8595176a06ec4cc8bb70a5219fc0dc8a050a8e06f448781bf10a61b0c0d7864d09962eac3d1867b085e109434f8b8f01522e7c1b58dee853f06bc0de890f037e214c218875d09962ed20c8c1bd121e0aac5da4075837206ec10a84dd098e26645db82e7140a151c18481bf10a61b0c19d8619176617dc123843100ea06f448781bf10a606e450281af06760ca4117823300e606445ac81db14ae00d415380b711ba1b520c8c0db053e247c0c844dd837206ec34386830115131e0dc81bb0d0202060408a0a898b0fa41dd83c9067a02cc1ab44bf8b860afc27587df0d621d3225ec40102820d6c1c183cd0f96248a25dc36100c112de297817089670e1448c44af856a120e26a811888f3019c161446988ea11dc030446787ce0f2203ec405044e01f2169c52d05a5113e1a380c50a3e141421fc57f08b510ee1f483c4885b159405786db06f510a62e58692831718a409886291286062c22c44278b761ea21fbc1650a960f221efc2050b650a4619b81b9065206f401280f9052203ea1eec5c1255d0f5e2dd8a7c87ab06e40de889501be28821e9c5c1084d0f461c380ec879f06fc0dc8021081e027a058c1b9037a030c05843ad8d3e177a1d4c4b90ab10e761c7838519090e4e15881f0855b0acc15681f0814b08840e540a38146000405243919af20a046a04389855a07221c0c5c314d50dde25b856509650dc6274843a86df0fa4214436189a613341bf435f8ac6106a1acc21f043601521a8c219043a01521a0c413067201841ca837e867f0f9c2e485e6867b011420783c686730d141b582d106ae14c41ac43338b22009c0db80af099e0e92195c58f25f10c66011828903e50c06244843885db152c20e42eb8b1607c2172c3ef044201b2170c1f106220ab4016427f84fe1f0a16bc3a506fd0b4e2a48061099e13341ac42d18176153c1ac84cd00c10b3e1ad83c906ae134c2a5852b00c103362a480cc859b1a7c31e42cb89ca10ea161c53502e90aa62998174854b072c15981c6836f009c0db42a18ec61e7449b429d838e0bbc0e4429b840a071a141c027015d09b62c88a8884a7135c54142458a06250a066c4cf0199090620283b084734b3421e423587ca0e54030407d87621b8c03e421384a20bac02a41f989d61a320eec2050b1616d2080c58d0201074e16481468387093c30d41b78b220df20c7c5790c3617a20c6c6fb0ed9062e26681898a9e01820b9c5030791) (q (ReplayFast.packedGroup 6 0x399a15ec4e7075d0abe90f80e6855700941cc849706fd0a9e295853107910a7e1b483ff0fe60f2a0c5c5030242062c1e54285a59e10e2141c4ab004a0dfa135c5c51f75091e12385c50b7a3f4a123cfd50b7e3f82121c4e50b8a496211fc48104ea199a11dc3ed00c108de06683ca842b3eec2de8fb483c3140c21441cf8b8612f20d7c5bb046d03be2e080ee80fb170c03e413d849e04f20c2c5bb030906462df8916822b00fc08a4181808213120bdc34305a505ce1a182d082b70b3c1e34159855e0e220abc3e707ed05562c385b0828b172423341398186167209bc0410875048e02082e48243172c0b9411f8b9604e2029c02300a504761798478816300940584111808a0f3a086c591050502e62c881ce816f008c14240b593ca121c466409589b2120422d408b868a4b6a044c409044e18fa040c48f06cd01de113926b0b76180c03ac7d50e41014e2c7828d03e5013e15a8272806f08840e3402b837206ec0aa82150112055403b802b024206e40de81bb024621c415584cb037e20ac36380750b9e06bc343853d05fa259428d82db0d5a1ff43ff87a30ebe10ac218823f12ba25842f28136805701dc0aa804f023e06e40dd8075006e085429e851d0c5a022426e82ab09961b1c2e7833b0056014c040829f0f31014e0dc81bf106606bc50384e108620472015c1b9037e00ac419404f82aa01dc26e81bf037620b401581b90376055403a8037042a01dc4ad853f037e20b4316808909ba0aac26586c70b9e06bc02780531336022c18d823f12e217944cb83ad0101022e0dd81af09ba06fc41681b912b614fc029899b061202d4263809480a7091c21880b4809f05540a28076806f02240aa807709ba0aac26586c7037e06bc0dd804f0a7e047c41680371336091c2188053028a02d2029c1bb00ee0554027811f037e20b401584dc806f06ec03b8155009e047c29f808909ba132c36380750b9e06e40d78145016e25a404585610f361e8c13587810ffa014c4b88037132e0444086808080a705140dd85cf01021e5c0ab4037837e06ec4168573047e014c05c83e3006e0d2c4ca85ad074904460a285cf0376179408886ad0101022e03b8155009e047c0dd80b712d206fc416842f132a16b404540b780ea055403b81bb0112137415584cb0d8e06e404080b7021b1a0410a40b7823e06ec0df882d035e137429f8145016e10ac4cb80810bca044401a82430b9e0254356817b0ff212e408641458a36020205bc035048602d605a856104d602da04ac1bf037620b42e781af0ab610ac4cb85e5022202043af87ff0d59013e044815500ee137415580750ae606fc0dc81bb0ade20cc4ad809513a600d410a8159098e10ac2188a01140e179409b869705c6013c66482bd07ea11fc5014095837206fc419815500ea06ec04a84e1047e04dc2f28a010856056204ac077037206ec4ad851d037e20cc044815509ba0aac26586c700ea173c0d782150a7a05144ff8095098e056421584311402281c2f281c3026e02044f182e30d5a0c1c532415982aa01dc0dc81bb042a131c29e895b0a3a022426e84cb0d8e01d42e781af0f461ff40f08080812b06e40df8833035e16542d68094828b00dc217811d82b6158204ac3a9140d022e19d861a811301dc0aa81b90112047c0908a08811301dc0aa81b90376137c091896280ef0be4044807702aa06ec4cc81bf105e091c17f8095048625b411d8981063e06e44af81bd11020ca4265808b021a036406d86bd1321022e0448077011606ec0df882f047e25d403a81551332091c17f85e51352149418d85cf0dfa203408e86ac816b05e40c088e7021902560dd81bf105e090c4b681bd11020cec01b810b134901de0ac81bb011206fc4178077016a025405b40b5837a06ec44081bf005620ba04ac1bb0112266404582db0d8a06e44af82fb037a22040d78095016a0c8203bc697037206ec0aa8191023a02240458521136a14940a2895f037e20bc03a85730ad215bc039817900ee354c4d8841d0836009405883e708f506460458191023b06e40dd81550116022408e8998832306ec044899905b61b140dc895f05f606f444080750b9e06bc0c84159837602244cc81b912be0bec0de8881037e20bc0aa80750b9e06bc2af855b085610c40a282ff0bca022c088815903231ab43ff80b50ebd05660aa81b9037604763418214811306e40aa8089023a022c34b81591b61042e2d6861a811306f448782f909961b1c0c882e7037e214c0dc8a0502aa06bc0dd808917660a9c08542178c4a4b82044c1bd121e0be42658191011201d419d8217053f165430d42178b9e1e645db40b585560be2044cbb705f218bc5d381bd121e0aac05a81bf10a6022454c804f047e18b4173815500ea173c2b9856f08fe0d4c10b8b8f053e1ce205acb9505f206fc429842b01122a64027823f0c5a15cc2b7862f174e11fc1a59334811318b40df8853011602241218a5705f218c40e08b408113022c29481bf10a606e450280750b9e15a40448bb30bca2e542158051083e23743c080b507c201cc03b8406883f06fc4298075011602245d985e5172a01440de890f066e0cc438a841f04e62d02044c6c5037e214c0de890f037228140aa81af01120be2203c3a708362e7a173c2e7176d0eb6357842b09dd0ea621885fd10e50bfe0dc81bb137a) (ReplayFast.packedGroup 6 0xe7464783871bd50ef6009801918d505ae0b583bd108201ec41a43bd837e06e41de470d8ad206fc0dc801f082a027a168c569037206ec198856f06520454347862905920b42347c569037206ec2b7850d0a161a3c0a341158ae615a40dc8331065200ac08a82c688a30cc419480c508a20b1c0154705872e083a381c53108f91c062a784b0862b1bfc0f9831500a91bfe0f8824b03e5095e12b80be8c8f070432341a7862603fc0d346fb868e21fa37bc251151905d617881748deb0bc415446ef851a008c0f840e18b12161206ec0e101b912ee25d841c8ddb008c07c46eb8a5a0ecc28846e98bca288a287c3750a1d1b9e1bb84b1099e0df2181c53306051b8e19783028dbb188c00180cd08ad1b6e30f858f03ce198a36cc25f0e7a4854040424f8622093c02a46d5840a0722368c6210c811b2e2bd85790792116422d8531099a0622364c52b099a152403040cd819a0502362c7b7259a0af2066c35b019a1162232c3e906ad117e22f84648d87089c8b446c18e4a1d0417546bf802e004c00c8e3e8133161c04c434180420d0227bc04709ed03d62c580f48b5715848cb453d868e16aa088c0450221148629e85208317172c0c541e18c5207820bdc17b06b506c62c781b08d7b172c8cc45618b7e15822b1c0210ac5055e2e481568557162415546bb868e008454746b9868a48ba32cc1cb0cb2071a11bc347046d1ade31085c70115196e13c865a8d6b006481f46b3800a0b32357c5bb23d517ee022840f004217ea356c3470e5d1aae20788548c87187c32146a9a19e030489046a791de1eb41b24207800e081a33ac5c30ce90c6e18d90688d231a4481d46a58ed21db491e86a38da6283a02ec48700b91a462dd9038863716ec833405d863610e43c3878f240a1d0c02e8a368b6b0e0c2da42eb84f224fa12dc20505d50176132825b00b90c6e243831b24951a362668666836b07240e5820306a106c6145822b03e5038e0d881b501c51a2e1c183f68d0b40240608ff087a7121c1e942cd8b160b32341c61f0c81169691e85a504c11a068c885c5230519fe8c885c1231519ee24484e508024a2233ac487080222721f7c5c30b8a4772103c17f07de088410380a48ce7095c05e44f78b9213da32fd21f087119762e191688cb7029401b865984ca07d49274655a16203048854653801624e2327c5690ae612c416b463f84f649aa31ec0131da118c608280e68c5f4384060912a8c2f143401546138b823b6a308d1930b8a46aa307d19f0b824662306c60d0b8a170c8fe460da3ee17048fa46078f1a0dc227bc40d00c20fac27b83c88c07163433045fd8a6611ea141c58d0006030414145b384fa16ca2fdc37d022202ba04cc0990bef16d412c8618850b2484245828480c716ec03145f3a02603047fe45df8a621776299812a8bb7172c1e545d9a132030487945d7803217560098e7080c7181403142e180060b8211bc5cb25f10446088840f046e0cf22e9c5bf0b3517462de859a85c3081416681f1038e0ca419b8a2302aa0a4a166c9cf040a072417081c6855b099c166405d80ba075a016c2ad0059166e93a859a8b9f13ac15f81790da1166e13c81b30cae075a141c28300a6166c0808553150916ce84b827921f516ae2e587368b4b0994323459d8e761e84476459b82020a0c04d80528b33166406080c32249166684980c521b9165e8d080c3215116568568593818646922c1d07301863fe2141c28d09560a0c0f8825301f915f6174827284ff05e4202827e8aeb099c0d945718b7623ba2b6c889126d119623290348a3f16fc28f4567882601822b1c4a7082602ba26ec4dd04c515862e191b284ff089c2dd827f11dd157e336848b01ed0e3e1c781848abb09e4935455b87960f1c1d981b7019a04322acc27d0305151e24a837e8a8342ec06191d68a7f004477d453d818a0304860452f9fd6030c81a45299fd2030c80f4527931a41ba289c51301864252292d0af0186469a291d0a1018645d2290d1190186423228fc5bb2331147683180c31fe5146e83880c31fed13be27780c50186424228cc01714e5145613382608a27437c060912689df436c060912289db0ffc29344e387ee4a1c18044df89be005c00a905c89bf3e0400c8f4888c3118426f44e188c60c0226fc45f20791376094870d0e81132e83880111e1500be247802e898f16f446a44c5a2f216ec8bd44bd8eda1e3c14f44b9a01e03047fb44859fea0304806447f8182404223cd1670b7645a2150c2a106c9119e13e88d688773bc400c8e7681db0e2c07644318ac61052217c5bb234510ae8c485bb231510962448368883f1224947830083530c540d4440788c6238a1fbc48906cd0fb6266847a87c7152c54843e1890204321e7c383090202e21d7c23304d90eb6251837e8753170c4924399837606fc03442cf870a0b3a1c4c32f05e20bbc190c0bd00d10bde34f85bd05ed0c7e2408666863749b421c430980323e3a103c85b00dd03d61938335040e03d2183c40d093610b2162c1f3058a07ba0b8c17100d90bf618582fc85ff19b407b42fd861a09b217dc27d03650be67d785c31f6d06260c483ca85cf158c2b2847e81bb2cf44f680dd11c1038607089ef01b623aa172c5bb0b823f82070c0e101be222a171c31503590b6e2dd857685a7319c0088ccc85a3051c28842cf870e)))) (q (q (ReplayFast.packedGroup 6 0xac1d18569082a00240df81bb19ca319c6758cf305f2338401e871d071608843f6885713460144650405f86760ca42b4802b082a002411980350156163c2b989cf0746186c09d80db0b0a02c4054805f06ae028c0b58ce519e61c7420540db8676186c2b983a30686028c40c8815103605ac2fc8cf2816300d4055858f005615a420a800906760ca411989cf02764b8401e803f86760ca42b4802b082a00241198c751b22054c6ce403d8676186c2b983a30ad210546728c6719d633cc6778ce107160aea004c0350156163c0df81b906620cec00f809f0012010c01e8715042e088a015c0350156163c108833106760ca41a2802701ba04ec01582c705924b84111828f10221c7c1e682e1037900ae055813b068a00d42c7802b007e16e42c2403f806a02ac01f84a1021a02e409d80270b1e15a420d80b1139e024c14b80a8816315a401a80ab007e1284086841b07fe136414883b10eea19e409d8027068a163c0df81b901621c5497080db000e02741128da51b4215c46ce403f806a02ac2c78059068a04ec0e992e1051e009c198833b0446204406e82e1037e06ec01f806b079a08440decda51b420f5c6ce413b8c4e18940e940dd804e06e40de8283095603ea058c035004e15a426140ab806a02ac00f822f016204b438a40b1845e18a4055833106760ca40588043007a0b1c11185c70d2902c61178629006a02ac00f833703720cc419481bd02761c3416385910162036c0158293089a111c0f88647038234d406e8d8b1b52099c685422f806a02ac00f85730ad20cdc0df81bb06620cec19481d300b2010c3868239068a164414984b103e202e40e08205001a193c11786530c421914111835300d508be1178d3481b7007c198833b068a164490d84508147028c1ce8dd0815700d405580db095a008c9458239806a008c25683910019036e01a833706760ca414983af01b508be6c58dad1b3236a44658d0a81b70ca419d823306520cdc1498035022a36442b983a30ad212d419483370526036c6688c6719ba33e4675827d091e0e2c5af40db81b6100c64481531bf90456102858b03d9036e2b484170ae612d406d8329066e0a4c0a98dc11a8a1b9470f40db86520cdc1498c7918de1b9464d40ab806a0cdc198833b0652000406d8239139e02ac637829319a229a413681531a7902ae11c80ab000206f40dc800701f6120401a86ed04ea273c198833b19b231d46ce81531b2202c408a81d31b32088c35b8da9112e342a055c33b065208cc6e58cdd01b634e401a8c79000215cc0df83310ade0cec4e78dc102a636dc058811503a636f41118cb30d6e02ac23e8dc71a22118c336886082a715cc2b4835d0716105c1d1816a81b70cdc19480d90526036c63c80111a21036e01a80db1b220cec19483ae81b703642b98569037e06e41ae8417096a0b4c06d84031c0e09f424787ee81b715cc06c856906ba12d40df81bd07aa1c843728c9b1ad200fc66280ab104e036c42540c98cda054a051c39d1bb20e2c63f4035806a028c19d8329045e15a420a81bb037a36546d28d911a16100c1e0897d0192234a051c1bf037215a420a833b065208bc05182d280bf0cc419d805f0bc6088a054c7150276074a01ac03501510a463898c88851f0cc419d8223007e2892054cd250022325202cc569066215bc1948616806b00d419d8329045e06fc0dc80590152336202cc3290ad201642bd8579006a0cc42b78cd900860b1c01586950a21016601a829100b20b4409d405980b20cc419d8223052200d41a2828f05a3010c66c428f851e15a40dc81bb0ade0524285868f25c101661488035068a00fc09d81d3051e00341688058851f0cec194822f037e06e4001828e83a715a42b7850b0e1d04ee0dc81bb06620ca4062813b03a50a4601a833b065208bc1a28569037e06e4198856f058e00ac288850d0c524b841118cd9007a02a2147c09d05a5051e1de8d15002231fa01ac56900e6106c14881010b1a0cdc198856f06520a3c01a82c9028e19ac01584a10a1500d62b4807308360a44080833706520a3c2c6834506620cec312844b094200d408a8451a5c2088a08ac0070ad215bc01f8718806b15a4039841b052216341a2862502020cdc194828f0896128402c837d06620cec2c285c704462894382803480b3161400180010ad206e40dd83310ade0cec2e38223022a0164286444b8c4a4ab214bc34506620cec9708397144a088a148c56900e6106c1a28573066e0cc419d8291052e186c51185890bc216140a386210c5212c41bc85ad24a1051e2b481b903760cc42b78329059200ac285851108a2112c9588146852302c414883918ad20cc42b783290182185a14bc3290ad20f04039841b067608bc19b81b9037a0a5c1c888d313ce2b5406d8d4f1a6209ec69c43c1866e0cc419d83290e4900d62b4807308360cec194822f066e0cc46ca8c751ade1014113803487230cdc1948297037e06e420283c11c0e0e445714725844e35ba01ac1bf037a234c421803514751c860bc83d583720f544f9471f837e06ec003806a8e3b10042028ce08e371c542b4856f0c521c6628681148e2b15a42b785110e1d1c4e0088d1a8c2f0b1c30b44ad804615cc2b481b9037a0d1400583490dda03ec14684ac8e2310241b4416b837e06e40b5470f80560cc419482c8873b) (ReplayFast.packedGroup 6 0x6cc3ce827503e607c411281f50ada06ba1ccc3990ab9144e28980c1018a437a300c6790c011ace0088e608bef0044764454583ee15122d7c5f70b5d13c62788060841b0bac106820b00a916ce0488a4a8adf3d747b282bf1eed10b625883530e9e0084216452b8a560d841d6438d840a0e32286c0230a19111e06184468ac7158c39c45678082159a266c0c50999057e2e2815e8277030409d456381b216ca230c0c508c10f7e2c583de87b7187c1ed454b804a15ba1acc0c106b112c626984b086d316342b141ed8b0e07c436d81ec85d709c432142e187ea08840ea424d83860a4a0eac1c706ae042c2f74133800603962c486b2813f000c0038a7680671e1c98f8489242a0bac1fb803101ca05dc1b484092406240406c920500660e0c1ff800f0022175c817809f1f1e119478d409f8006001c053809f044a09340ea80bf08ca04cc80e90650b160b82175c0110f0e485424489010f1e1d0c902800320f2412c14b82eb20490ece296854b0766142c06286ea8e7f1254030473ba17609ec8774739a10e09ec84b47378502477a398d04500223b7a397c10712851cb613880548e5314b42a480608e4f0ba497347258db213f627e80608e430a2c1438054873b089c1ce471f87ce00f4269835a822f000c08b837e8e3b0e0c0c2446b8c4e116a149c02708d50956149805504aa055238dc501026d1c660118296899b14140238423078a15fc206845908b60c3c266853300c10226247828101111c560dd835a8d670e5c35941a9a61605ac2f340a1813e06a4050471383fe02021dec5d71de90ec61de83b1234d159e232856725011c3e11381ae8d2718842e386928e1b102420f47059c8a0054738470182a608d2309c6131da91b962dd8a5e8dbb01140c546d988b61164367c49b0d9711c403046c9845a23b225bc3e5081a06ec2c6854700c101ae03584b700d9102e2c6840a8d7f0b6c20487dc8d670dfc08b837c8d4f0dfc380837c85c7154c04d82e28d330fdc1c1890906010ca62e283288d2b007443e465f8916197c34c468f8b8a100c194466b9d9a193e2df8ed28c8f07c40e481ef03ce071a0d8c01f03610c6611583188c8b09f436c463b8b1e080c14381ec8c2f102405144ed8d9e13b43aa460d84f602222fcc6bf0bcb179473a800f1e6d179600a80111c91178e00b85e19c7a004478d45b788be02ba120c5c3048113560bb84810205015e022805689431634250845b08ae02bc2a5852b06c201821fcc4d709aa15ac0a083f8861b074c0c741bd861a06f22d6c5890055045e2a781168b57187c2c3866106d602622cec2bb25fd03861a280e08ae701040c54571a0720044769456f895210341bd456984ce167451b45678b9608d41a984ff07911186023850505a61bec230835306e61152230c3e5028211b4030849b081a0de20f4c66d15fd079e0f381e908c1156e2c8838c8ab30a1c14582128a3f072c152824b08d114460db81bf017114361468053150a040a065c25701950c3e0a4830f029d032613d80c889ef08b431d44c383ca123c3b487230ab10cbe191832f0465105e2a5841a87ab0f5420b8fe882170964085442d873e104c21644bb8a9a06aa25ac11900c20ac42a78102861f0c3c0d644b18a620182256d187231218148c5449d8c4e127422d446985d20c3402a4467804e16440f7838d0392071c230c311005905960b28145016600f222fd28105a204da228c3e902b511360ff89e485f311cc17c444785a6128c012840f081a115415382cc886f119c521441784fa21da205c4a7015d0f8e15f8eda87ab09e413d8ffc87831ad48bf41a7834e06aa1dec45f22ea118c81743b188c245f21d7c54b08590eb6086854b00c10e76490839982f24b1a1c8c54b0a5611b4030436d800e0004057857b08ad037607d810309aa03721acc01d032603ea09dc01d02750d4601283ac8683170421b433b8e7a1e1c45c433988ae0f8c22d43378c4611cc0024331869218a4970432989ca48b218ac8490c1a16fc8cf4005800a115a066d29b03a9001600280cc805b0014016424f800a093a0c4c00503110be600286dc85a7001436542d1800a1b22166c00509750b2600283148577001435941b5800a06d214bc00505990a4600284f6851f00142ad423b800a159a0c5c005031508e6002823a846b00142344181800a0602117c0050681084e002835083a700141ac417b800a05ea0dfc005067106f6002821282e700140b941bb800a08d20adc00502b5045e0028116821300140844107800a041a06ac00501a902ee00280ba816700140594079800a01e2030c00500c10156002805483730f9c1ad41998bce17b40b5c2550c35055e0e383570bca16da0a9c04502ad051e021819914ed04ee0c9875501d703ec06ec2b1023102c62e3832a80b30db41ab403f8a3e16aa002c0b1028e06ec0df80eb000a0e64489800700b2051c0df81bb01d61c6c01f8337066209cc239864080b3051c0dd81bf016203ac002891300b1036e22e84e2816302c4007801518d502c6652801118c502ae2e485ec807f06ec0df80eb007d01660df81bb01d60162054c6250ccd028e2dd86a680bf16fc3e040518b86216201fc005039500f61f38356806b07dc0c24009872e0502002c0350156163c19d805f000200140048205027602a4970802b8c3216c2004c03f0ae6)) (q (ReplayFast.packedGroup 6 0x40ba1bcc46d06f106be01381ae881716342054133888e1d82084c133021114362c4850c8a8f175c35944d388da1b3a216c4d308590ebe2a483ae8943189c250443f8a0a10fa055c3e701550dce1a2837287cb0f941ad44698b2211a2230c58d0a8d0e362c5838c849711841e241dd84960772373c58f0ddd06a62e381a889eb031427a46e38b8a170c8ad42e789460b9c0a6454b8022415227ac72509ea1b621a9c5cd011501e601284a30db60d4c158855300f110e6275922c80f325bc03c42af880a1c3a068c48b01a2233c21c80cf055d107e0e7845d083d0cee3b4921525560cea279c01320850f2e314813909e60f2a27fc4e70f5913ee3b986e6897b170c8bd44bb94460552229c5c30b7e47ca070c62101c10fee008904683ff07fc25e41218b0e0482028c40100a10f2e2368762867318a40128139094613ec22b81a701ba120c19284ba821316243148397021211b419c42dda07608262028208847b16fc3d6412187b60b7433141118b8608f205dc6290a06172c0038121079604441f284530176050201ac38b00690eee2c68236853f15dc3c6876b090e0a7a0d5c325035502f609586e301790dbe0088ec6867b102438741118a620f9c28183fa80af172c02b84ff0a96103c19e8021022206ec1bd42df870628e2059c73906de0fa41dd80b305bd1ce6020836f0e724a023e6c5c311490e061e683808f970d5c10883cd07ad16962e185a48f930e2c57c469581861a523b1c0c30ec51bc611386f08f8f10042e187c88f87121c4924427804e109a182c38306091b8620086e108ba073a3e0c01f10f91ef64a085768f73004475847b7890e0ea2049c345051a024a3d9c4a70c0507963b581e48f5b1eb492c424389ca090c3d6c45d24760d6a3d2c1851d5d1e5e20083288e43004475742a18716100415046a5804203922d2c4010fe1143630f881c89571e2c49485a482bf057c47a824286ff09ec33c428386864b8211dc02104760dfa080c1d30bd1024e1368027050604042558797001a024c2a9850c8d331e3434c46318b1e1c8433143e187fe0f82175c45d045105760ae869f079a295202ec6a500ba242c4f2420d804a0392066c409044e033202ac2eb041a015430a8154827b163c31383490b0a081414b813d03920a7417c8272831b123c040818d0c6115362a680dc847708ec1be47a3804e0a5a30bcea70022402a214c2270c2d0646202819087bb089c1ee43fb8c5210a41fd479f8946030c22a479b80223ff211dc491047512d625a80fa8f3343fc0098ea0882f0afc7ce41a7834e03ea0a1c313028612ea06bc3d701ae0612173c41b082e0b9a365c0c3094605843b0857b0a9a1b2c22b42b18946030c01280ea8227046408982b10f1d11d623a92808f2f12ac081443f818a10fc211473f857e0982296c35706b60a5c26983a2899b1cfc296449f8186127c00e819f01b90f16023850508460f1442f84cc8f1f030c94b477f808205921bcc47109e201841e48781000e116a19cc4710d9e1cbc392833906f11cfe236839506a914b6296873f081a1dfa296c3eb0af215fc1ad846d08e21e4c030845b081a000c05744fd8f1e0cf2075c0eb02050d4e062852d06a60e5427e84548f2b030c00e80dc8a5b14b429884548f2711b4278479180ae1e3e2bc86aa8f0f2924177c2ef04451e16239862308a50b9e22d84550c460b9a3c1c58d0c4e19822bec1cb054a15f21f5c49b09220fac367835a8e7f13c41e1437380820164006837308c9094612887d68e2f02ec23245a380b20602098c04509e201841e282390262031405042d3818a0b4a266c40f099914264ab8060892f1c5c2d141118b9600840228057081e04442a485090776125c05044a7894e1cfa394c589072e16ba05fc2b90d2d028605080bf14ea0c9c52043eb87ca0182148c04707d617240238291078d0fae2e483eb0e5206221b5c58906610b462e481b907ce0b441e1836b00791e062a4854f07851dfe4b780608a970cf42968056892f0094207854b092e0dea3bdc395004a018411d84a9033e027c07d4497892e01823b8c4730da11dbe79880111c851d961f8896e8ec718a40308107093e116a3b0c139094615ec0a6463585b6102431a475f8b22115c234845a8eb718c490f893085a7011c28282d282f70b440bd47599e9a1d5e0078e888ea7004482d46b38d663e323a8c5d71d1a00447f7474d950211ea278c4f909e11d2e8c0930d21fd1d1e0078f288e8b39840078f228b4707dc2d14701829a12a40304389800e01541c481b48c77080410180548b6f0804101872d0369160602283e70e3e05141ad83750e0211f21e7c1e9079e1faa295c1410e060d5a25ec4870f490a9e15384d300c111361c2844c88d3009c29543fd8b8a155a1dfc4eb0fb50e6624387928567121c25e4209844e0e62074c48901d107f600e80a683bb0acc234413d8af208242d885810afe0a6c31d813d03b906061a383fc80ff19b40fe40598006001c1f49281030201fc02c8361081e10342ee80608303000c0c08579077e16da39cc3bb054e134c375c41100c1102e0018547000e0df420581bb00c20dd41e2433b8676039a36dc39509220dfa1c9c39325ed19e693a8976835f07c40f981f5044a06ba2b6c0111d55151e1ca854687270adc1c9455da09200547bd41af835e22240c24427884e) (q (ReplayFast.packedGroup 6 0x92c02681bb04620e7409c8295047202b432d909f05ba1f5a056c2bf035602b413c8188835745040d582bf04fa1ac45ae423980f204fc1f584cd07d202ec3f042278a0a011c099c85f0265062684c90b1215a42cc13d8227057e2b4208ec0790a0a0f1406280470312113c22d840d0c460c3c08e82a50072072a0c4c079008e03141e285050922126c1488239061e14d40c4857f08b21bd437b41b7804e01e40628047036d12c60088ee088ab40cc133919a80f301e476680112065111e2eb8ef3087300448294417802e3e0a202d1f90aea41b21fdc3fb1dc10ed68e380131dc10e761f5878285a73c1c166c01120d504e626683eb01860b342bd81390f26115a166c025018602bc1a883b725f906ee05c810d081a06ea05dc0bb048906de1698505078a06dc2bf828f081a0c3c29a82cd00c2124422a41b7878a14143af808b08b2126c1da84b1036d0d7e13d83408673170420b86f2863b17044c142dd85020d0213fc5cb0c52022a083c44700220054727407980e2041c3f4810700f20ce42a283a700f218a409f8109020e0c7421c82e105ba00447738ee51d6a397c774827f1d450b7616e9004863b119c288808b0fca299c3a481f5070616e43f542dd9f16413c8259017080a0e72083c0790672041c104cfeb00223a22083c0790c5204fc1d38109020e1b3c16e831d06be137400880150ede39041048e4e89bb0e4422384b58b86166a223cf43001e39fa1c8c3911e610b76233851101161d240fa83830b7212d2083c13f00f2041c21c82e105ba39740088f8885bb0b7400883a7007e166c75944398c520d7e0628a7b0a0e11b436c410780f204fc3148591004e1b6c23382010406041c36c838905fa1a5a16ed00305ba40520bcd2750c7d050e3a98efc80f301c403c413f8bae01f62238ec880f305e41d380790a8e05e41d38079068a05e401280c3001a128c03e85910f4602e416b836109ae04fc3cf814301f501f60bc824706be1ed421c874b00fa43fc8bf918104f6137221cc179048e0d7c3da80131d8e004c75083e31db219a476d435f8fb6137c2e285e514261462135c72b0cae06ca123ceb3002644da120c5d71d6e003c7b1417982f2090472c80111f09090639c8179048e09ac18e82e10e520d7c7e182411cbd0d7e135859a863b178400a800f1cad091e39c8179074e0d7c1708957048e1ca43a487410b22009c23385110db60c740fa838300c2126c08683ff0f4a10e472f80111f1510e621c87ad1fc91d0639c835f05c21ca40bc82951cb63e9c7d28fa11f46004413e84c70f9d0d7e39c81790e821d141af8f21002a3e2a1afc5110706119c0fa87a30e920d7c2e284b48e8b19e473547419cb6003c78e473982f2151a2f1cfbd0026397a279c5e30e8905e60bc84f30a8b3a2c0088fec89bb13ac925925709ba1d0403d92330fbd13ce0bc84f30f361d4417087390e52155c36987ed1d3643842a290ea8fdb155c369863f21591e6e27981790ea20b8439487490fda1e6c74d47ed85c21ce42ae84670a2207d41c189fd03d23a640088ffa8abb3a1c0088fe889e705e43ac43fd84f619620d5ce87001e3d2a0bcc17903563bbc0089050835705e42ae87ed09e60b8439481ab1dda47640fb811123b506ae1fe86d3035513ce0bc84f32396004c77644f38aba05e414084f306823ba2279c01109e51fb60bc87e9a596391c00a8e728abb17140bc855d0fc60b84394874914ce1f943f484670a2207d41c187eb83d23bac008904c8fd33ad43f3c011202d1f967768011209d1f8e2eb85d39dba0044821455d8bae174c32d87a308ce14440fa83830aba1f5c3a481e91dd6003c7be47d78cf23bb232dceb5001e3d822e9cedd001e3de20bcc179074e1f5c3f085d305c20c542cd45d38fc6196c2e98f148fc7004c32d85d323cd1f863ee8e55002a3a123eec00f00223d223ebc7d702f11f6e3ed8efd002e394a3edc00f00263dfa3ebc5c50b351f4e72280171d9105e60bc835e8f5b1eb40088f0f05ce3c623d6d07b05ce420a2e7cec5002240aa1afd04100223b6a0bcc35f0b8a1eb417089570e5205e42c8802708ce144436d831d03ea0e0c030849b021a0ffc2e787a585f2004475687a51d550be6807900d030a40420bcc29502f23b0c008902882f3171413e81790f9e004474f831d05f215d476047cfa0020b8418e82f92042408c813869f0cda2e223d6c5c507821e8c23385110e9207d41c184b50d9f19e472980151d0519e600780111e8d12d625a8679002a39340f48e508cf339ec0f48e80896b003c0088f4505ce3cfa1e7ce9f001e3d6a1e0c76f002a0e460078e6e86bf0d7c2eb86ce86bf0f0413e8179072217e42eb8eb706be3a921c8c00f0022004c79b9019200e0d7e013831c82f305e415f84eb09b90b9e13e83ce84833f04140867880fb0e9c8e4807d09b20b9c2bd813880fb089c120807d0eea05dc902922b0f1d0b9e06182e680f3009406184a300f215ec22d8391000901e601280c30946058403c86db06be154c25a40778d6209ec03b46f783921bdc0e541ab850245944bb8ec68227170c2e291bc80f305841a880250186128c36d8079034e044c0d581188e7316fc2e290e88e4b3b64387c011207d1bbe789801120f91b3e77f801120b910167c5840520950e461c8846d0d9603aa19cc4a30186294c19c44478022) (ReplayFast.packedGroup 6 0xa820c7c3490186063a0e8c41d01d715942a7855301d506ee2b585650a1506de1c58184835713a415f83d28313110c33340ef891e062203ac63f00ea03ba0d3c58b0661069624088d88327172436f418f808a48720b0c3870c6904ee252846a8267163c313828d094a199a096c27509a9049e244841e823f0f9c2e4862906f2047a032c065026d047615f84e9024d03ee23182ac81b71194940838301b503d6208871a81df102437840dd800e16040b240bb87ce251205cc46d0e5d02b624b897681430e2c31a407188c601c204dc59b214d02461a2858d042d01fe19488a1086901c613386c880af1d0c351402580ae030c2518025004201c420786ab09fa0dec2bd842d08ad01c6099807f0c2e015c061802500420d1408d809100fe0ed4012802100ae030c250807f013601c405c83452436090430780a1082e478a050c27b0142497a03fc02500ae030c03f86b90a320e9c012802100ae030c1a28133017602460568091001902ee2e9807f826601fa048c0570946009404886cb08da0db2056c0570186128c0128021068a03ec1588795034a1e7a03fc07f00e200940108057018612841a2921b022602b4509910a815b1b3c089925f07c6003c2b7407f8bae01c4012802100ae030c250834500fe14e400680ad226a43cc08992112566450c8a080bb227d02b602b84a3004a00842c8810d0db60244158407f874e01c4012802100ae030c25084a3013602b48a8914b229e451405c914d00fe45242c482ab02c20ffc09d84bf21ed01fe358921100fe4acc13a875521ee02ee15f80ee817301c402b80c309460094010862303a2115c1d78a910326037204dc05709460094010810d01720aac4e7809b056102e602b80c3094600940108591021a02e416b84130ad60d8426b835904ed01c601280570186128c31484570796008405d405780e2015a064c0171ebd02ee1a2921b0bf102b637191550b82455a050c2bf0809022e75d80112039015e02b813f004a00842c483971236134c1aa808b0475015e05f8025004204b402b903b00f3004476a4057827e028403c8057015a03d406480ba81eb047484440a1804a0084022840f07d61e442d180a0819302b4509405780f204fc01280570ee2032485884b523390326012805704f6032485290af0b8603d2064c02500ae032425a91948193009402b8a130b86466c766818f070603220c7c1410b3611742e1919b0ad240ca09cc0111da101e603c8131a5e63aca07ac5751fd5028627c80a081df1ac40fc40d784b2063a05dd10b238609e446a40798176035c03c8a5b00f242b405d80790b221d240d59199237646bc8dc80ef0ac2044c314828281df0b9c0fa84668177272403cc0ef01ae01e2045c3f10e5101e603c8025004202ec0454079804a008405d8079025a422203cc025004204b403c80ef0e9206ac05680bb08ce07d4885910305ce4422077c13301761e6203cc0bb0b220094010862904fe03bc03c80f50db60a0c3a4803f09ea4254845908f1fce04c484840f580f202ec07a81338a72009207ac5d7211901e605d80ef04fe18a42c88025004201e436d8283007e13d407a84670a224444889810983ea1c7207ac74908ce14440fa838305f203d48958185226103d613e80f50aea44a207ac18505ce44ba077c025004203d41b580ee80f302ec012802100f2022e09690fc80f302ec012802100f204b48854079811601e2077c2050b59022e31485b9011501e605d9249247a1e642838078817703bc08480bb023b02b4852909f216242cc15f86b1077d042607780bb0b2218a408e810905061d2401f8591213e42a47f590ab215e04c61338426823b03bc05d875081df16440128021081e17ec355857f0922126c09840bb827e02ec05680ef238646742759231245a0f341ff810d09a60d6a077c13f0176035c3a480ad023a45848b7916522d613ac336922d07c203ba08ec13f01761d24056827d1306492415f923d238222cc82040d78b2200941cb823b0eca16ba05dc13f017602fe1b7902c8177042431485910506119c0fa8725007e09f40d982650396084405d8011206e035c81c40bb9da6035c76840ad8b86183a03cc0bf1485009603c80ad0176089c7ce80ad1f6e02b405d8025023a3ea2012c079044e04e401280c3094616241558351060e13c40d3879f095e094c0e4411d80f202b405d80c3004a128c1228181044e3eec2e082bf247e492413a870b247a1e3c130817704ca04a426c87610266217c2d983b706460c9c0e58199044502ee03c81b7073a02b44f580ad1f5202b40db811d01763e5c03c83bb1f760ce47cf41b7836e02b408e8f9c836f02b47d480ad1f6e02b405d8239057e17040db8f9b24be3e520dbc2bf02360c7419c8fa4817702b40db8f9d00f202b40d585e3015a01e40d5807101763eda0d5c3eb0376133205dc0ad0f4602ec27941898d6210da05dc07904fe009c2d18181040e0b9405d82bf0aae48fc3a182750312290c7cb41898b223f740d78fde8177175c7e740ad80f204fc12583eb099a04e41f483e7037602ec056818921f244cc88a90930ba244b20c4c0ad027e01e41ce84cd07d606ec09c824b0472062488b90f505ba422a0c4c239015a01e409f839d07d613341f481bb0272092c2b18341079d02b603c813f099a0fa4083813f00f20fac26683e90176))))) (q (q (q (ReplayFast.packedGroup 6 0x4a04232815b08ba0e0c2bf813b045a469c8c681a50cc104ee940845d010e099c24b85770ed6019204ac09b047203c4043814908aa00642ab874308660d1c8c0917d04ce15d4920873f04f209ec3a58521214245fc04a87730275115604d80f100820ed4096839d07d202f2201c01901f746048be917901f645d211cc09b22be45a4255823907d602a211cc09b010e459c16d876b00324574032916f0136021c8b3916b22ba0e741dd8fa880cb01041f4846502b60e0c11c8064873b4a0423683b50dd61e4c09b4307869212fa17bc59b0a5d059e00c917c8137026c09f40a98032457204dc0f105c2026c8b084552066059c8c9803f2336118c24d85752482016c203827504f60ae426c8481233a02a431285790d35059e0b380f105c200fa0b3c0f112ae026c8b0919b206611541708575080609ec8ce816708ba11b43b1849a813703c404d802505c202fc17b8307206a166c27f8feb0f6a400a17bc0f105c2129404d802501e20bdc3da84a085ef02fc07882e10739026e078809b05c20bdc183846120610bde13f80f105c200fc04d8127930a004472e409b81e20b8404d92df205a40c42cd81271fd61a5481a409b86de134c04d80f105c200fc1f1409b81e20b841b784d3007e0bdc1a184cd01361dcc00884d59d9e13fc750409b813601742cd826b215e42c413a84070b0e120405444cd81e20b841b784d3007e0d0c2668773094300442508ece89a70dbc07882e10d2a0e76008839c899b00fc1eec59b07b90e7633583158b363a2217bc36f05ee03c4170831500223b6c1218ece85ef03c434a80f105c20c5492485570b3648f436990af216642ac507826721620bdc39f862708ba0e7484444bf818612d600e921a895f004477182431ddd12ae00a8f648873175c21c44a5802219aa250c4a109ce3a82217c1f923490f161e2842e877300441dc43f9895e04641fc835a824700547bb4087840e021c09180370d7219ca251c0151ee90ee60078f3884730ee41ba823906ad09a6020928106e602cc1f4846504d21aac2ee409d832e0272250c05b1dad049e1a18126893b00547c74251839609440e442c38dee0bc4154c2a905860d6a24dd19b233e0bdc8cb4497a3220bdc8c4441f883e1272248c01500223942234c01120cd10ee008843a88c326147c4445b868640d48198127a07610040938985086f3e2427f843688b313a4255444fa33a170c8dd419f8bae0d62078d2c90e09027e35d809f06861dcc0cf80f10a1e1e42031c38300c50f16008800f1e7908b68c691bf00ba469a10ac215045a441401a9102845b1dcc2278035215108568568773220d053e1da80470a0a0f143c381750afa053a09dcfb5042a03ec2ba8fb104f6141409d8fb881f716f411680fa886f10dc7f54453881e102c35d4397872e0262228c3f108ee0d6a227c0112071110e3a78640867709e4244833b0d321b0221fc5c907ce056a21bc773200510d625283da885f392c00a8e78885b40d40088ece884f0c4407e4095804a45c4313813b012a14148b9441f8a9219820bfca132339021e0bf820703022aac0438122882f1cec13c8736882745748bd8fab0c1a45fa201d1610b3642921a7d173080245ea1a6c40311260d3c1a640e18b960382208c59b2141103610981c6880b0e0c31a417f95560bb40bf43efa15a16ec85540179ed2005c8b8433da2ee3eac8bc833d22f50ace02b82b287d701041f043e59ed2003c76543e38b360d0c8c2918309fe0f8a157d18923163eb4157918687c744043b990a287c3172c22843dda15a0f6685482c18f923a2212cc3d90581083e12c820e87a70d9c1b2848107fe15521e7c5c308020d9491483aa850b197c03d828486d30da4010846100c10f2e795800f1ccd0f160e581c90dee09440a742cb91ea0b2a1dfd1c3232201748d543bb8fea0f743d881f502bb07240e38265042205720d7c591035d0ede01286a684970674125409f8006027a068c27d01a10ed623883e48243187c09043af80820fa402c835725024bf422e89b3026d0ea61f3894901550e76062800486f317241f3837906b50dee012836d9d960dae008903086b345ec2e0918086a33b5476c87b71d990d063e48fd6867310bc8d24329a36a16ec8dd431d9d9a171476d430588e6251418281408637467416c9192861f3dac2e18f70860f4b7c18d42df8cba4582153c0c50df5025620187bd012a48b20b8c3a9012a204a05ec0bd02e204aa059c579016504a6385923d0251077e2399280825b0fa4282843f12ae1c5c09b41298f160afc27481df04c604b4094422780461cca0ccc5c7044e0f9c0cc428f83ea0b7a08bc591000e172c147840d022e0a9c38a42f98baa40ba173cec70f924592172c0250e6105263df814885bb004483442d188a61abc8f642bd89ce08f2158c4bd22e50ab615e84e711f90a46244857711c61dac14842ab9e020044831405f8802017a0b5c463206502ae055816b067d0a8676985bb1da90a4622e868b02810a0e1f791608227044c307427f80223b2a13bd0d90f923a42126c38b1231064e1a3819282a318043d540818b6a02020a4d1b30b7a46f2041c15101060522125c28904560c5a04fc40f0b46027a09dc0c3027508ee1f381a8847309a41ad4231849a096430d41b985a2051423481b8844f249c1688728842f181448841f983ee) (ReplayFast.packedGroup 6 0x3c401f8035010e187c2c3815103ea190c0e0805d0cb245c47d5917b04ea0c7c066406d801203c4035803f010e459c8af91631f5201b48ae916902c23b1a036c05b001203c47d480352502119422e838322d21b0c05a8409024245b2035c03f00b600240788035039a188c054806b00da01d42e585030d3a0ae492f86b480eb00fc0e6805b001203c401a806b015201d48c7918b23220d7c7d640758152284c01f806d039a016c00480f1006a01ac8dd8fb908120f4476c406d839a016c00480f1006a01ac05481df086645c48bf84131f5645ec04480750902148c122918080d701e419383230082021c0a8806d0c86070419083030d0500fe01f80bf010a073402d800901e200d403585d701eb0024078804122ea45c48bf827b0566121c02b85cb0fb246040c1917a810b016c00480f1006a021c30f858702a2190c0e0865904ea198a01fc05b01e200d400481df060e00fc0428a130b3642c2042d02d22ba457c84f8ec7070e45b4140818c807f021c0ef803e80db10d401482a6807f161c2d7803f073d01ae4dd80790082159c1f4928108ea11dc24182350dd603d40d1813708be0134035806d084e07f2036c295018e0c5c042818080cb1a342fe405d80820fa4339806c806b019481b812700b60024078806522ca00d405981df00ba461c0b183730d5501962eb8064815b02b40784065801203c40438065015a0fac26240ad810e0522032c065001200d402d80f1015a04440b1917f22f605e47d54111801203c40328035015a00842d18ec906fe45fa056c05b001203c403281110ace11940568383142600d400480f1010e46d48c791bb08523ee2088c035142645fa056c0651426019400480f1006a02b41a3903f22fe463c8e191a925020554924833b08ba12d43c583710ca902b6004805b01e2077c183841080cb016c00480f1010e45748b3846500ca058c1c191691f5218d48af4065801203c41f4806506e613f2032c0f10012016c940847708ea1bac09b84d903be1174043847924b2019201ac009015a00d4088903700b600240788163010e39c40fb903920760e3c8174035815a40dc00480f1015a021c81c903b1ce200d4818417f82c61f8a056c05b001203c4056811102cf04fc0b1c04107d24a04232805908ee4bf411a871b017904462c6840f0042114c355837d092a0e92056c05b001203c4056813a80cb0024078808700ca474a056c46508ea0e8a054c05b01e200240ef87e281330afc22c403f8c3e11bc3204009807e002407882e105f1002601f9033007e0be401f9039013200fc2df80a9004a02b4004820d12921a9422e83cd072e40d47f58f89207e0a1402b877c815b02a42df8343013200fc05690371ce240ec0fb81110b3610da056c025206902a6054803f206216fc01f845a813340b401fc03f00223b32028c0f105c204fa01fc03f01e20b8409d403f81e20dbc01f8011004a193c02887b50032135476440518c9e0c5201fc0f1007e0b84056403f82c6014404c803f02fd058e02884b08133014404c918281f70c44331409980b603ec0a881f501320e0c2c3861f07b61a8433140fb80a2460c02891952332465c01a8ecc815b111c028c0f100b603ec1b78051015a0b842e386d1006e08842f485ed0a6216a4085833112720ff41f6847b07b615948c7917f23763b6420a8401070e2062056c0ad027d054625d81c6815b016c07880fb007e014403c80ad04fe054402d4155a3520cec858415180223b541a88401060a3b3a056c3270c3218842c38099118205541c184810cc607d413a816304fd01e64dd8213081a072c105872c80a301e4028843a80f301441b780f105c20b4403c83e3055d01e6170805b066e11cc06181410706461c25690a31d9609e4056405186de016c07880fb039a01e40b380510b8e029401b82210bd209bc1074051824e006401f917922f60d3c8ba86050fe20544850833d05b609ac112876b246609d4276805121fd059e03c80f101f6059c0c5c63d22ed059e06b801922f23b240fc917a824f00648bb407981e20b841b78079007e04e409382e102ce0cec170834307ba13fc00e8733042a3a820b3d1a3085e3b3a02ed1b100ba468203cc05b128a11cc1e6814107060e8c267878509b20f3c03c40d78b8e0cc401b822101ae17a207dc27f02ce03ec0088edb1cba1a3c76740fb82ce03ec0088019063a3b24767834306763a243b984d482cf02a409dc0190bed03ee3f180a9050612ba054c74900b5026e20080510eea1de490a878b06ca242c2a14095801e3d02032d1d51dc6473c01a91d080b7026c02d806501e2025417c406580b6026c078809500ca175c8be406581360194078808700b6025401283b10032099c01280fb098a45d427b8575080e194413a8481089645fa04ac02504d1019602d8025013645a48b184ab010e459c3fa878b075e02a202dc09b00b640c40788087207240ec16d876b012a019417c409580b6026c81680f1010e1a440208433012a410417b818a812b016c81e809b01e240ec17c808720720e741dd8f8880b7026c11c80f1010e02541f5813b0762059c2e58019098a45d48b8822900b649048bf84d90572189434d413b813608e40788087012a0fac020843303160064262859b0a45025604d823901e2021c04a8403012a026c11c80f1010e052402080b307d2)) (q (ReplayFast.packedGroup 6 0xe0c132816702d204bc7cb4169801e3c82097c645025d059e72f8e590c8a39aa0acc205006e13ca05bc2050b16008c05b404580ee0d74048815905c2059c14b800102ca02d47d88719008a16947cb416785c202ac065c0b501963f641a08e648197004c12180ca82b301dc279808704420a6c2eb8fcb1cc23f1c3e48fc8816f112405b825b065e093c2d8407780ee056404384f282b318b403b812102c208140ac4163838217ba0acc1590ab5058601385910666106c2a7856505ad01de03b81208217066c0a5407f88ce080410185110216009c2c8810103a615fc0ea823307e21ecc162407780ee009c14b80ab05c2009403f814f8e8e399203fc013004e1644924878b019601fc7d740778026171c1a2832b00ee08c43d587a70bd2088427983cb029e3ee20acc293062208cc10d81c480ef009c2c88205071a273c188807682ab004c12e8a788107122c041415180260a620a7c511051e119a0a4c0130f5505160078f2a81230244090c1211f8a0b8409bcf25001e398a090c34b0a8d024604885d7024104b6009822882433ec4090812d1f9904be0078f2e825b0b843a241218242121c09682050d660a5c0ab81c90e3200041c1826502ca04bc32286e11f3104be3708fbe825b004c243812d1f920934730412d8026121c09082e1025a02240d4823b0d260f3426c817d016904b6009848705d60d6c0a083e7070604b40e78fd0825b004c2bb866d24921eac3b587230f4e0d8c36685f50b3d04862e38fd91fc604847e5812b80262292022c2e1008a3cb2090c013090e11342f88fdb011218842ce40918b8e0cac2c7823706860aec4f58343074210640908e611f8e0244200881882430d0c1d08419059e206420083088227004c3d440fb802615da07ac0130f5d032e3ee8e6c815b02b404440b5893a3c9a056c623004a151c239894508860502048c38707163f22044c1871f25020e13e87c4806b0ea401a4077846618542d840478a0a011c0628337028a04b40a74057818618a4002847100ed011600a8f90807b12cc009c0830026020c007803d074e02d418782e1097900f60448057016a02b401e86b7004a02440228083214a45848ce9193233609f4245875b2065022602b80b5015a00f404381990bf100f602b80ad016a183c044835908ce00f4085833e815b02b408980b5015a015c0228083024203d406581a7232a460c16f844f0716191485240cb815a03ec06540f5815a099405a80a501e904860568057016a02c41a1844681c307240e5821f0c75032e07080ad80ae02b405a8087019602d404381210772020a090c001052e048405a83470162021c09585f9016a01141f3835b08ba138c16c90b0825702d40438083001e07847b64121816a020c1c18387071600f48bb40fb816a03ec1fa80f481f7015c05a834306ae0d6c1c1845d01f602c418d918281f70114340861109c6429202bc05701f5046e004913881c310e40414045808a0384041843901c2170c4e4407781861d8c249807681c302d402280e1010504460668118808b02d42dc834702220004003804502360f9c1ad871f06ae04ac1d18121067e169c2c281d100d70f0c222806a8243046c05a811107ce0d6c00380010b7208d40758781024104ae05a83a9023504862a683c28237046c088c111016a048433f83a9033d04860908111016a16e41ae808906b200d61f3803482430444041812100260d62090c1210169049e1cd80aa8243063c2c0411b808217e2088c1110082015c2fc80b50e3208ea02bc1110082015a088c0b5010e032c05a40fb816a015c170808300260ac2070c2e101c103d604180e1801e0c3a02bc00900ae020a066c2b5056e0722065c43f0bf102e60078f6e816b020c00886908153230c2db840c8113004c041408587ce11b41aa40838012020c1504065803e094403282e90e4e0b1c0f5819d0195020e75980830c2602141028089033200f438f83a28113020c04387d2810b020c04387d31d66020c233843f007a1c7c00082970745020e76685c31da901e60ac828903a501de31480b908ad01d639f8267202901b646181d3038e072c138863a80d711f438183750785019643a851f038d017600a8f5e80b7016c1708e43002a39ba02dc2e100af00441c8403f825e072201ac3c905da0f1a004c05b001203c401f816700ca016c0048035007e0384078805d0b121a942eb86ab22fe45ec8c0848104f6060c02b87d880cb002401f805b01e205fc01a803f0d4a1f8a02ec589004a01e41938041010e187c0a880fb072e16ac321850d0382017419086830a661d3202ec02500421ae40538197018d00fe01a805b001203c40208087068e00fc2dc847900ba019419c82b3085501962dc81690651017601a8009068e016c01f85b902d203c4043847900820ca40a4842b0ae6140c06185db07de0ffc0f286c0807f01b4509803f0d6a017201fc05d069601b402d800901e201ac01f803500f20c9c02080870c3e161c0a8864303820c8432c827500ca1a0a02ec06d00b60024078806b007e00d403c832313760104043805d01ea159c1f4928108ca11dc1df812b09060c0c1c182350e360ffc0b98075231e46248c580771f5901d6004850100b603c401a80790336046c19389bb00820f4c3b4876d0ed648f436986c1141e42c432a808301f90176036805b0012) (q (ReplayFast.packedGroup 6 0x30c031910d027e02140af8ea8810b000c14b808500221212042c0430182018c8868085022e010a042c38b027e1004051836509ca1d9c3b487770f160b2c09040638086021404d812d027e018c76682cd025a04ac09f4063800e030c1f080dd2592001c2e5815b079a000c14b8ed91da63b4424381370292044c22e87a70f7605040318ed4825b010c0618ecf013604fc02180c3000e00441e283e10a39026e021809b018604b433b80c31e1904b602180c30136032e76780a38f92010c0618003052e2984293409b8086000c14b80c10196026c33a80a30ada1212051c0cb013619d402180c10145026e0658085027e026c0218003052e030431787c91d61032e042813f00860304065817f0f7217ca065c13f0086121c08b80cb02ad045e060872108fd032e47a812c810b010c37381f500a6089409f858f00160cac058823700060a5c04280cb022e3b4c15e8ecc822f03ac35e9197036e4652075c09b2589032e021858f046e000c14b80c10c2e440c88380a38f923a82042c003052e010c06185971d9e468c2ca91930716100405140438ea2010c0128085214a045c85140438012429c06581d1010a000c02190d30116435c14b90d101f61dac86a81092186121c4808e8e8087074407590aa804302dc233859100060b0c12b80210296010c17182c481d7032c001909921620a5c85490ad02121f3485140cb819603ac853815f1d3a00447ff40cba13e157406a80ca824f049c09a40d588ce080410180b7018e035434b4127a47a1e2c45982751262120495640cba15a07440cb80eb00060a5c31281272152163c0bf82c1219a1a14065823f02a5065e001829703a202140cb90c321a643540cd8ff30c6a3e6400a811f1e9d065e0018297215a0f64851412784ee436c0ff90dc821b154c2a8810c816f14441ca8375016d01fe00182970462049c1f8807e824f07542f3821f0afe18c203fc369094e01fc1458664822f1f1c85640eb810a4292066c7490069021684f811703be1d440cb8749010a10cc0d581e5019a1d0c07580c503d2049c004909c83d33f9c2b188b2824f0afc263812707a907960758751010a045c0cb84330e92077c0d580350a8243c420b84c70a2503ae3a8819708661d242928117032e10cc07590b921da160c0f2859881d7077c0cb81170ea21d240428003052e04d43d88433035603ac85f90bd216a057434f866d0c0a28cc62840eb822e42cc0ef8197022e1d443a48085026a1b5c0668743086606ac062869f21120afc28a80eb0d623ff20d5d0e9216e13bc28d81e521c9065e08b8751010a077c84f81e9032e439c87190e921b607dc86481bf03563d5400a84b883ef1d4402c81f6832f07a43a88197041a082c865805903f1083600182970ea2431c02c8e93001e3d4a105c7510212428a0ffd0c521b20426288810908cd07f619a832d04460a920cbc75103d20d740df81df0eae3d640958f50822f1d440f48117032e428a0fcce97001e3d5a0fbcf55001e3a520cbc5cb03c2001c0ef90a7032e42c20f4c0090ab9079615f812683bf00243a8909902ca1d640dfc00307d214b20b2c003000e102c25b81bf02b615fc3014085800e0374042816483a30b843ac41cf801204c20e2c17f0115061e384870b0f121de40c341b18012091a057c29d039900de00480af006e06942fc41478402071201bc0370402088414d81b0815f06941234021804200941a2814709f602ba0a1c143039e14fc82c41cf8026053c7f741cd803e0724119832504e506ce312858f0516198a0d8c61b1209016e004805a80ef030403b41a9831e3c1a04ec32306260b22021c043045602720d3c3a30a55069617080f082d3123c0b441a3831e022a0d0ca5b03c20b943e383fa833f0b9c8b0419ba1a20e2c747411f836202a207fd215029101c607f8260805f047c0174013802601c20ccc0130499065e009829e831f004c4c2418d80260bea0c3c0130559060e009871282ff004c27f417d8026260a0bdc01303fd05e6009839882d3004c17f416780261fc2076c01301d9056600981e882af004c3624153802615d20a7c0130abd051600981b2827b004c92c40f7802603da09bc01311c504d60099248825f004c908412780264902090c013075503ae00986888177004c2ff406b802648fa01ad02700223b02017c5c907ce108c05d8025024202144d7803506f2000400386270e3e0d6c220806b07fe10740758553052a049c8ac91472136454c01790f8824f003c75c8ec51d863ad42618e86810b0ed40a98061024e0212090c76f073a1dfa01fc45d02820e0c1328633007d040e009829081ff004c92340cd8026155a065c0f5126102b600981348123004c1a64055874a0eda022c091008a01540904045808a02b2048c5d7008a0224012809104623eac05ac467004e00941a2851105c201b4228833f072a094c19182fd00c20aa405b810b0092003405a80c6816f05ec1d640b5834212a414480fc81230154102803708ce04da02ac35d012202d402280890a8e163c0c982e11186032c1028055051607b205ac0b505c2151a05ac0b5029e13cc1f382d90d9d02d605a83c500261b3c3e18106808b011472e40778046040c07f8195019a0fe4070404580ee01142a382e1015605141c5800f1e4e2be40834045808a01dc1028037016e056409e81570392) (ReplayFast.packedGroup 6 0x4c06c8021029604340d64043839608742fc403b807604ec17c803b802a00cc0368095007639f40848e7e807701bc0058433002a01b42c8803d00fe06cc312805d040218c400980d9018e05bc01d8033011a002c2198015008601bc036809500fe189405f81271e2102560058433002a164401e806f00da01fc0d9862500ba0804318801301b2031c0b7803b0132004404a4099801610cc00a806f00da01fc2c8801301b2189402e803d040218c40d980c702de00ec019808d8212041a03fc07f011a11a403f808d002a00cc08482dc811b023400a803302124b12046c00b02be004483f407f80160054019807f1daa04240af8f1480ff00540198f0302123c12037c1650029018e0089036807700542c8803d0406001c10983f300dd00ce03d8ed1002201ec81b4015802a0db200cc0bf02fa004a00ac015003201fc01d401580fe002c009848900f6175c00a8063006602348f284e120a90236009800b09120662031c00b0bae3bec09b84631ce9005605f800b0026059c24480fb0f1a10f429d81370a2e1dac1fb84c108421be431685d7002a02344808c7d19023bf439a827d00c6034c07340158016004c07d876b07ee00541c5808c802b002c0098167091203ec3c6843d0a7604dc28b876b07ee1304210862d0bae31f4640873501323bdc77c80150d7e392408f8e60813302340058013060211743688489087a0d7403d85d707423b2400585d70026004404c858f0326415c82e867b20a50266009800b091224043b4923d00220e2c1ae80bf0bae10cc06c8377013209d41318bdd0d0e417204cc0130016122405f85d7071600445af827d20b5023603d83bd00f6175c2a5401980160064123407b800601ec0728009011a1f44046800913f6002c0098009011a02642d2808a8133002404683c100f6002c06d801280f702340d8403b817e004c13c809903b2075c07d82250026002c24480bf04f2175c00180070ed61be41b3842501d2039c1ff817700f600ec0538e60813348140a44093801602b4009408d80060a5a03fc0130206002a036c4670402004c06c807e8033040c009400b801210b41bd80bf0262002c00c8003052e04e200cc011003201b41c28ed9002605a4034401980da0e141c1858f0032189c76481890281006613a8153003101b6036858f0c4e023400cc01900d102360a9814904ea485418f836680db004c0c18ed880d33b5c3a48ec8807b000c323400b801610b40629002801704c4034842d06f602fc009800b207e123c0b4803d00d901ae13281448017002c216904120760dec098858f0a7a39c43e49032801740ec216837b026202fc0628013001619f415f80ef00d2013481f858f0c4e01ac2c2406da05e1d2481e406b9ce2004c06c800307260a5c07d87c900d61dac81982751202172437f80df2072187410b406980060a5c81b4065819a44da031c18d0025017625386608087164400980d900161b7c063804301aa05942e640538b22000c14b865303760ecc2e482310bd5010e2888395016e1144036806105c20c8c17e82a9021500b60e081f103ce07ba009c0090086030c01680131d7a0044294402d8012017400980f1005a0b8489e402d8012004c016805d01e2016404582bd00a501760048013048d00b602980090026017404584e7005a175c03188132295018e02980090026071402ec0130012014c80a80430186175c89b80dd227a175c89b800700ba0f84940913f2286117430382da80a7002400985d8805b046c009c13f00c6004c01683e505c24622016c13f0086030c0608007012616442888467016e094c101808d01320c64029809b005a0194034409b85c2074c3bd83f103a9026607884670402080c2888253072a000c2c880070139023602180c300060a5c8d080430182024c06191a90086030c046813f08ce07d42888383002605648fd907505c21242046c0430186000c14b8231027e119c28882530026014c05a84ca80a7119c288859100a5004e0218013018610b2029c3190c7602a4138808d0ef5004e029801300c6462a029c13f0086000c00385910a22119c1ca825304060804078809d005b164409f8043063200b40294013802603c2046c4770c9101a634b862b013e0d4a009c09900c604fc0218003052e026c05180a900a600b4009828d00d2126433240698186069a016c1b50006001c2c8851108ce00b41ca863b05e201bc03483f3011a1c02029c043036a02a409f800700a6004c2c8846704da18ec0e080f305e2053403783f3045d004e031813f00060a5c0df80b302fe47c48f491cd20be004c8f740b380c6010c001829701821a1488e910f0d52004c88f40a38006001c1928289063208ac0ce85910166029c20a843102e6159408c80fc8137000c14b8fad02123eca04cc09900e604fc0218003000e026c2c8851108ce0e54101820104a602761c48289013a03f425480610bbe22c204dc0631d96018c1b5409980c604fc04d81f501320e0c28883e48137119c1f24099830a000c14b80859ede003c7684063827e018c1ae81bf01e1018e031813f0086030c0428099233e46ac2739041047a46dc17081228133010c061809b055602140bc8085013613a409e816b026a46748b0919b0c3e026204dc09b0f2e010c06180ca8137010c2c98085027e03ac76a40858086030430b80430182)))) (q (q (ReplayFast.packedGroup 6 0x5542cf81f507061f2c0e3400d800a009400691c5004a29c2006c005004a0d2400680150042005a00ac00500cd00360028025120e0014012811b004a3eb48b88007231200a401181912306002c00b40058012001c0068015000a44f4099802922cd005689f8133005245a2002c015001a189c00280090036063c35f8481007219842c787930115006e00681cf026600a47d48019033d0036003801501f648cc004800d0692006c00e91bb1f7245048da802100323dd402f919c803b003400a80070036002400e91b3227a3ed400c87c7232d00760068015003600242eb8349003a44fc7db8021020d007609787d502261e7407d876b0e92181400e80310b3e00b433684012336006404440318c0a0e0c1c58357079a0f5c10881c703ea29e4034402d8dca0d8a00ec60502261e843ce80fb2466002403289af0cda05542cf81f5070605741ab83810065006e00d91bb081203b476c401b800e006c8d9840901da3b4a00dc18f02261e843ce8749003646e48cc866d03c246f434f8639007e18da00dc12f0faa044c3ce84090c6a1afc30280bb070619341ab85a1079a07d424683d6802b00342eb8007006245ec07d8349001244dc0108f67000e45e4919805f003245ca006c5d722ee46bc0068007235a002489d803b00323dbc12c9194801b175c8bb91af1f66001c8d68635031e0e0c8ca84650109001e01280070236001c006801b004a46448af8015220204d491e873f04ca029400b4015800e00948af8029004600341a48055002d001e0068015000e175c014801b069217e4052822704ca1d2c0384007802a003400e8009000e00b489b8029060e0024064402d801226bc0488009226d00760048087048100563f1800d801a0b843f4400d8e92016c170802900461c6400680ab002a012400e8077006a00b40ca80e1149208cc0f981eb04060c3201ac4d10221007613a828900d6038200dc01d00b600741a480b1006a006c0d0403580ae00762e386290362167406b85f8802b00a400e8749001a00d40e381c9053a01e402781eb011e005201ac349000600a41018201006a013402580050c3615fc1258100809711c4236849f00c100d61008203003a18a419880050906078c186819d002900be00481310e3200a601480f1003600bc102829b052e0a7410c8559022a07b40e6402f8052006c0788035005e062a023c749027d00d6028801b069200a41bd80f10042175c01780318a8e45ec76480a122f100be313858f00a6001423685088037175c1bd80f100960824017848f04fa00d40a49215263e0d9c07380310546033c264801b0dfa043a020c27d0b1608140e4826504be1cf490a8080805f00a42eb834906f603c4010870f1dfa39ac01781a8807b07f40e381c9053a0bbc46f8327127500d60c68208805f010402383e9076a02f2014c009227e00f40148749005e00d40f08047227a1fd42e790f3247a01d2014c241007a00940058029073a091a01ec03d00cf009408d403d8012022c03382090292485475f803d1342189c761406780124bca019c08b0066173a010c01f004101761c180ff06c900361a1800c80b308142c58a230b61000e001812480ab000c38340538006107a021c003025100f600181708077000c3e04039800611aa019c0030db900160018004805b000c37640218006486a00cc0030d59005600180f8801b000c0064013840607ea005c0030301001e004808a8007002409880150b2200f4001801301b200ec01082c50646002c01680070372016452280390395002e01d801905a6004c06c800b086600b400a80030b2200ec01082c5064609b41858313016e031c0a582a904ea02fc049845d06b6019c03581ca8033004c00580bf0086034400a802d0a220e54001801301b2164401d8021058a0c8c136830b062602dc0058433018e052c154816d00c214dc021801905c240e200cc0330026002c2458015005a14441c1800301b2164401d8021058a0bd41368275007a07d405f823d01ee00640a2813502a2136c363866f0ce20b54955860b0c12038c3ae4043802a16440058433000600b400980d900760084162832304da0c2c18980b7018e052c15482e10066010c008907d02124202021c015005a00ec0198f1302123c5a01cc26d04ea00e2016c015004209b413a80bf00d6005400980d90b22000c01d807b00aa0d84324803b001600cc05f85d7002603640a14021805a0084132805c807309940a280be805b00840098265017e063400a803b0066010c016803b0ddd00b600980d9002a01ec0058433034a164419982e3038600f401081dd0406031c01b802d0072058c1d9814a805b002c219801301b2031c00a807b034a1644001803b00aa0ccc171856b007a00840ee802d04e2014c31d814b045605d4103816080bb004c005803b017e175c764917f010604148174021802a164401e807b004218ec115823100ba02942fc80b50076002c01980bf002601b433c800f029e3dca036c03b001600cc05f80131db2053c76b405d802a164401e81db00ba00cc00a85d722f206bc8bd405d801610cc0e580150b22000c01e81db0042080c0de82c9016e004c06c80c70296025c1ad845d01ea298c01d8033002a15c4021c109237500860058433002a164401e8203039606f400980d90646087410f82f30086031c00a80b70076) (ReplayFast.packedGroup 4 0xd0c80a80212591004e72e80191d99003e76980371db63b1c08e8e70801b073c1a1802701e2168c02a800f00220032007cecd02fe3a82000c00122ee0024007836d00c6006a007c00f020642a2007c0092276008c1a18ed10172089c005910302fe4652000c001039d001e202913e8003000403e8719215a0814233810306d90006003807d040a0a5c2338719003e0db4000804105b20054744817b001e42941f48f4c80031c6484f8205052e007c00087190b16119c1b6864b1f521c340bd845d22c20d6c1f4843f0079001e102801d052e119c38c801f06da001c84f84891f5203fc3884007840a119c1b68297003e1c6400380152162102400b801300ba0d5a009c205038e0a740e486e9002609ca003c20503920994233836d038e122446d86e907be0e0c1fb8769247a097c13a8115000e005c392401d840a45fc00b86e722ba45f485087a306da122400e801f1f5610240b3401d84b609d444b902e80373acc3d18ed0800f081414b80070535005e10286e703da0a1c14586d504e2095414d40159f2e1c647d9400da06605fc8014007849202ba002c009000e00140178eb5000a00bc00487e6800f00140038047040a162c02c8147005500160038025000a00343a4915f095a46248c59187231a00a4089879d001244e4099918f0cda)) (q (ReplayFast.packedGroup 2 0x185c8b08043233d0046006836d001e0044095903f233a0fac25140118686163c0588237232e466476680a11f5d003e006836d0686063c0bf812f001e01147ce87771f6a089c78f805f1f6d003e0c781031f2d000e03983430022005401080030026391475084e7030e08f4007401580123aca008c0110012) (q (ReplayFast.packedGroup 1 0x26bc0d1800d06da002c00489af078200241708465000e44f2005c011001e00341b68103026a03c40058e891f2e03b420490ac80170d0c01182270016) (ReplayFast.packedGroup 0 0x5d7000a10b409f8001001a0db400480030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35786 : (runProg 6 (evenMask 217) (s35786,get4 s35786 0) p35786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h68 h74 h82 h85 h89 h104 h114 h119 h124 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s35786 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7189 u74 74),(R u65 Z24 65)⟩,⟨(R u82 Z1016 82),Z5259,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1989,Z5807,Z1989,Z1989⟩,⟨(R Z2810 u51 51),Z6612,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z330,Z4916,(R (R Z7288 u74 74) u119 119),Z330⟩,⟨Z1380,(R Z5411 u127 127),Z1380,Z1380⟩,⟨Z2189,(R Z5991 u68 68),Z2189,Z2189⟩,⟨Z3108,(R (R Z6761 u68 68) u74 74),Z3108,Z3108⟩⟩,⟨⟨Z563,(R Z4999 u124 124),(R (R Z7425 u21 21) u85 85),Z563⟩,⟨(R u32 Z1578 32),Z5551,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2336,(R Z6174 u74 74),Z2336,Z2336⟩,⟨Z3436,(R Z6856 u68 68),Z3436,Z3436⟩⟩,⟨⟨Z739,Z5110,(R (R Z7651 u21 21) u85 85),Z739⟩,⟨Z1817,Z5698,Z1817,Z1817⟩,⟨(R u113 Z2516 113),Z6432,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3675,Z7000,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4720 u127 127),(R Z7221 u74 74),(R u65 Z127 65)⟩,⟨(R u82 Z1140 82),Z5286,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u48 Z2035 48),(R Z5831 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),Z6668,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z349,(R Z4935 u126 126),(R (R Z7333 u21 21) u85 85),Z349⟩,⟨(R u32 Z1420 32),Z5473,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z6030,Z2229,Z2229⟩,⟨Z3166,(R (R (R Z6781 u21 21) u68 68) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z628,Z5017,Z7459,Z628⟩,⟨(R u32 Z1642 32),Z5573,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2360 48),(R Z6212 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3501,(R Z6890 u89 89),Z3501,Z3501⟩⟩,⟨⟨Z769,(R Z5147 u127 127),(R (R Z7667 u21 21) u85 85),Z769⟩,⟨(R (R Z1867 u68 68) u104 104),Z5728,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6474 u21 21) u85 85),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3761,(R Z7096 u89 89),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4816,(R (R (R Z7237 u21 21) u74 74) u85 85),(R u65 Z227 65)⟩,⟨(R u32 Z1216 32),Z5336,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2112,(R (R Z5861 u124 124) u127 127),Z2112,Z2112⟩,⟨(R (R (R Z2993 u114 114) u124 124) u126 126),(R Z6716 u68 68),(R (R (R Z2993 u114 114) u124 124) u126 126),(R (R (R Z2993 u114 114) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z443 65),Z4952,Z7355,(R u65 Z443 65)⟩,⟨Z1489,(R (R Z5507 u124 124) u127 127),Z1489,Z1489⟩,⟨(R u48 Z2253 48),(R Z6088 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3264,(R Z6815 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z658,Z5036,(R (R Z7576 u21 21) u85 85),Z658⟩,⟨(R u96 Z1658 96),Z5603,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),Z6262,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3560,(R Z6912 u74 74),Z3560,Z3560⟩⟩,⟨⟨(R u82 Z920 82),(R Z5185 u126 126),(R (R Z7686 u21 21) u85 85),(R u82 Z920 82)⟩,⟨Z1912,(R (R Z5750 u124 124) u126 126),Z1912,Z1912⟩,⟨(R u49 Z2692 49),(R Z6510 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3823,(R Z7122 u89 89),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z287,(R Z4886 u124 124),(R (R Z7261 u74 74) u119 119),Z287⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5376,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z5950,Z2145,Z2145⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6738 u68 68),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z531,Z4979,Z7386,Z531⟩,⟨(R u32 Z1532 32),(R Z5530 u126 126),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,Z6134,Z2308,Z2308⟩,⟨Z3341,(R (R Z6831 u68 68) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z692,Z5069,(R (R (R Z7635 u21 21) u85 85) u89 89),Z692⟩,⟨(R (R Z1786 u33 33) u51 51),Z5668,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6324,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3632,(R Z6960 u89 89),Z3632,Z3632⟩⟩,⟨⟨Z970,(R Z5221 u127 127),(R Z7737 u119 119),Z970⟩,⟨Z1948,(R Z5780 u124 124),Z1948,Z1948⟩,⟨Z2764,Z6560,Z2764,Z2764⟩,⟨Z3861,Z7166,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4056,(R Z7193 u74 74),(R u65 Z30 65)⟩,⟨Z1024,(R Z5265 u124 124),Z1024,Z1024⟩,⟨Z1996,(R Z5812 u126 126),Z1996,Z1996⟩,⟨Z2852,Z6624,Z2852,Z2852⟩⟩,⟨⟨Z334,Z4923,(R (R Z7295 u21 21) u85 85),Z334⟩,⟨Z1403,(R (R Z5416 u124 124) u127 127),Z1403,Z1403⟩,⟨Z2204,(R Z5998 u68 68),Z2204,Z2204⟩,⟨(R Z3127 u57 57),(R (R (R Z6767 u21 21) u68 68) u85 85),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z574,Z5003,(R (R Z7431 u21 21) u85 85),Z574⟩,⟨(R u32 Z1582 32),(R Z5558 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2341,(R Z6184 u74 74),Z2341,Z2341⟩,⟨Z3445,(R Z6863 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z743,Z5120,(R (R Z7655 u21 21) u85 85),Z743⟩,⟨Z1824,(R (R Z5705 u124 124) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6448,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3701,(R (R (R Z7041 u21 21) u74 74) u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4750 u127 127),(R Z7225 u74 74),(R Z139 u68 68)⟩,⟨Z1168,Z5303,Z1168,Z1168⟩,⟨(R u48 Z2044 48),(R (R Z5836 u124 124) u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),Z6684,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z353,Z4940,(R (R Z7337 u21 21) u85 85),Z353⟩,⟨(R u32 Z1431 32),(R Z5479 u126 126),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,(R Z6036 u74 74),Z2233,Z2233⟩,⟨Z3180,(R Z6786 u68 68),Z3180,Z3180⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5024,Z7476,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),Z5577,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2364 48),(R Z6224 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3509,Z6894,Z3509,Z3509⟩⟩,⟨⟨Z773,Z5160,(R (R Z7671 u21 21) u85 85),Z773⟩,⟨Z1873,Z5734,Z1873,Z1873⟩,⟨Z2661,(R (R Z6482 u21 21) u85 85),Z2661,Z2661⟩,⟨Z3765,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),(R Z4825 u127 127),(R (R Z7242 u74 74) u89 89),(R Z244 u85 85)⟩,⟨(R u96 Z1229 96),Z5342,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2119,(R Z5865 u127 127),Z2119,Z2119⟩,⟨(R (R (R Z2998 u114 114) u124 124) u126 126),(R Z6721 u68 68),(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z2998 u114 114) u124 124) u126 126)⟩⟩,⟨⟨(R u2 Z470 2),(R Z4965 u127 127),Z7365,(R u2 Z470 2)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5517,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z6098,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z6819 u21 21) u68 68) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z666,(R Z5046 u127 127),Z7591,Z666⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5642 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2428 112),Z6276,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3572,(R Z6916 u74 74),Z3572,Z3572⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z5189 u127 127),(R (R Z7693 u89 89) u119 119),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1922,(R Z5759 u126 126),Z1922,Z1922⟩,⟨(R u113 Z2713 113),(R Z6524 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3829,Z7131,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4900 u127 127),(R (R Z7268 u74 74) u119 119),(R Z294 u66 66)⟩,⟨(R Z1328 u18 18),(R Z5381 u127 127),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2161,(R Z5960 u68 68),Z2161,Z2161⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6745 u68 68),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4984,Z7391,(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5535,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,Z6144,Z2314,Z2314⟩,⟨Z3393,(R (R (R Z6835 u68 68) u89 89) u119 119),Z3393,Z3393⟩⟩,⟨⟨Z697,Z5077,(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),Z697⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5678 u126 126),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6342,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3647,(R (R Z6973 u21 21) u85 85),Z3647,Z3647⟩⟩,⟨⟨Z980,Z5230,Z7770,Z980⟩,⟨Z1957,(R Z5785 u127 127),Z1957,Z1957⟩,⟨(R (R Z2782 u114 114) u126 126),Z6576,(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,⟨Z3866,(R Z7175 u74 74),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4084,(R (R Z7198 u74 74) u119 119),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1095,Z5272,Z1095,Z1095⟩,⟨Z2018,(R (R Z5816 u126 126) u127 127),Z2018,Z2018⟩,⟨Z2865,(R Z6640 u119 119),Z2865,Z2865⟩⟩,⟨⟨Z341,Z4927,Z7302,Z341⟩,⟨(R Z1408 u89 89),(R Z5430 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2217,(R Z6008 u68 68),Z2217,Z2217⟩,⟨Z3151,(R Z6772 u68 68),Z3151,Z3151⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5008,(R Z7438 u89 89),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1603 96),(R Z5563 u124 124),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2345,(R (R Z6190 u74 74) u89 89),Z2345,Z2345⟩,⟨Z3452,(R Z6875 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z749,Z5133,(R (R Z7659 u21 21) u85 85),Z749⟩,⟨Z1837,(R Z5715 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z6458 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3708,(R (R Z7049 u74 74) u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),(R Z4767 u127 127),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u2 Z156 2)⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z5307 u124 124),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),(R Z5849 u127 127),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,(R Z6696 u119 119),Z2959,Z2959⟩⟩,⟨⟨Z366,Z4944,(R (R Z7341 u21 21) u85 85),Z366⟩,⟨(R u96 Z1445 96),(R Z5493 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,(R (R Z6056 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3222,(R Z6791 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z648,(R Z5028 u127 127),Z7481,Z648⟩,⟨(R u96 Z1650 96),(R Z5581 u124 124),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),Z6242,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3527,(R Z6904 u74 74),Z3527,Z3527⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5167,(R (R Z7676 u21 21) u85 85),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5742 u127 127),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2676 u114 114) u124 124),(R (R Z6490 u21 21) u85 85),(R (R Z2676 u114 114) u124 124),(R (R Z2676 u114 114) u124 124)⟩,⟨Z3773,(R (R Z7111 u21 21) u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z262,(R Z4848 u127 127),(R (R Z7247 u74 74) u89 89),Z262⟩,⟨(R u96 Z1238 96),Z5359,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2128,(R (R Z5869 u124 124) u126 126),Z2128,Z2128⟩,⟨Z3009,(R Z6728 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u2 Z474 2),Z4969,Z7371,(R u2 Z474 2)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5521,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z6106,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3324,(R (R (R Z6823 u21 21) u68 68) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z670,(R Z5053 u127 127),Z7596,Z670⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5646 u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6288,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3613,Z6925,Z3613,Z3613⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5196,(R Z7712 u89 89),(R (R Z957 u3 3) u17 17)⟩,⟨Z1929,(R Z5767 u127 127),Z1929,Z1929⟩,⟨Z2736,Z6534,Z2736,Z2736⟩,⟨Z3847,Z7146,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4904,(R Z7273 u74 74),(R Z299 u66 66)⟩,⟨(R u82 Z1351 82),(R Z5394 u124 124),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2167,(R Z5968 u68 68),Z2167,Z2167⟩,⟨Z3061,(R (R (R (R Z6752 u21 21) u68 68) u74 74) u85 85),Z3061,Z3061⟩⟩,⟨⟨Z551,Z4991,Z7396,Z551⟩,⟨(R u96 Z1557 96),(R Z5540 u126 126),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,Z6152,Z2326,Z2326⟩,⟨Z3399,(R Z6839 u68 68),Z3399,Z3399⟩⟩,⟨⟨(R Z720 u74 74),Z5091,(R (R Z7643 u21 21) u85 85),(R Z720 u74 74)⟩,⟨Z1799,Z5683,Z1799,Z1799⟩,⟨(R u112 Z2482 112),(R (R Z6404 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3656,(R (R (R Z6978 u21 21) u85 85) u119 119),Z3656,Z3656⟩⟩,⟨⟨(R Z986 u81 81),Z5242,Z7774,(R Z986 u81 81)⟩,⟨Z1967,Z5792,Z1967,Z1967⟩,⟨Z2789,Z6584,Z2789,Z2789⟩,⟨Z3871,(R Z7179 u74 74),Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4560,(R Z7217 u74 74),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u82 Z1133 82),Z5281,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z2026 u104 104) u119 119),(R Z5826 u126 126),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R (R Z2890 u104 104) u119 119),Z6656,(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩⟩,⟨⟨Z345,Z4931,(R (R Z7320 u21 21) u85 85),Z345⟩,⟨(R Z1412 u89 89),Z5459,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2225,(R Z6020 u68 68),Z2225,Z2225⟩,⟨(R (R Z3155 u126 126) u127 127),(R Z6776 u68 68),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5013,Z7446,(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1629 32),Z5568,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2350 48),(R Z6200 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3460,(R Z6882 u68 68),Z3460,Z3460⟩⟩,⟨⟨Z765,Z5143,(R (R (R Z7663 u21 21) u85 85) u119 119),Z765⟩,⟨Z1852,(R Z5722 u124 124),Z1852,Z1852⟩,⟨Z2646,(R (R Z6466 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3756,Z7060,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,(R Z4783 u127 127),(R (R (R Z7233 u21 21) u74 74) u85 85),Z160⟩,⟨(R u32 Z1203 32),Z5330,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5853,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6708,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z4948,(R (R Z7349 u89 89) u119 119),Z379⟩,⟨Z1466,(R Z5502 u127 127),Z1466,Z1466⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨Z3226,(R Z6809 u68 68),Z3226,Z3226⟩⟩,⟨⟨Z653,Z5032,(R (R Z7569 u21 21) u85 85),Z653⟩,⟨(R u96 Z1654 96),(R (R Z5585 u124 124) u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),(R Z6250 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3533,(R Z6908 u74 74),Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5179,(R (R (R Z7682 u21 21) u85 85) u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1905,(R Z5746 u127 127),Z1905,Z1905⟩,⟨Z2681,(R Z6500 u89 89),Z2681,Z2681⟩,⟨Z3800,(R (R Z7116 u21 21) u85 85),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z277,(R Z4865 u124 124),(R Z7254 u74 74),Z277⟩,⟨(R u96 Z1245 96),(R Z5371 u126 126),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2134,Z5914,Z2134,Z2134⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6732 u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4974,Z7377,Z512⟩,⟨(R u32 Z1522 32),Z5526,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z6122 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3333,(R (R (R Z6827 u21 21) u68 68) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z678,Z5058,(R Z7628 u119 119),Z678⟩,⟨(R (R Z1762 u66 66) u114 114),Z5658,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2458 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3617,Z6930,Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5203,(R Z7721 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1934,(R Z5776 u124 124),Z1934,Z1934⟩,⟨Z2754,Z6546,Z2754,Z2754⟩,⟨Z3857,(R Z7154 u119 119),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z310,Z4909,(R (R Z7279 u74 74) u119 119),Z310⟩,⟨Z1374,(R Z5407 u127 127),Z1374,Z1374⟩,⟨Z2183,(R (R Z5986 u68 68) u89 89),Z2183,Z2183⟩,⟨Z3077,(R (R Z6757 u68 68) u74 74),Z3077,Z3077⟩⟩,⟨⟨Z559,Z4995,(R Z7419 u119 119),Z559⟩,⟨(R u32 Z1574 32),Z5547,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,Z6162,Z2332,Z2332⟩,⟨Z3428,(R (R Z6844 u68 68) u119 119),Z3428,Z3428⟩⟩,⟨⟨Z735,(R Z5101 u127 127),(R (R Z7647 u21 21) u85 85),Z735⟩,⟨Z1812,(R Z5692 u127 127),Z1812,Z1812⟩,⟨(R u113 Z2511 113),Z6418,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3666,(R Z6982 u89 89),Z3666,Z3666⟩⟩,⟨⟨Z1008,Z5254,Z7816,Z1008⟩,⟨(R Z1972 u104 104),(R Z5801 u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2797,Z6600,Z2797,Z2797⟩,⟨Z3876,(R (R Z7184 u74 74) u119 119),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R (R (R Z7190 u21 21) u74 74) u85 85),(R u65 Z25 65)⟩,⟨(R u82 Z1017 82),Z5261,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1990,(R Z5809 u126 126),Z1990,Z1990⟩,⟨(R Z2813 u51 51),(R Z6616 u119 119),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z331,(R Z4920 u127 127),(R Z7291 u74 74),Z331⟩,⟨Z1385,(R Z5413 u126 126),Z1385,Z1385⟩,⟨Z2193,(R Z5992 u68 68),Z2193,Z2193⟩,⟨Z3109,(R (R Z6762 u68 68) u74 74),Z3109,Z3109⟩⟩,⟨⟨Z564,(R Z5000 u126 126),(R (R Z7428 u21 21) u85 85),Z564⟩,⟨(R u32 Z1579 32),Z5554,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,(R Z6175 u74 74),Z2338,Z2338⟩,⟨Z3437,(R Z6858 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z740,Z5111,(R (R Z7652 u21 21) u85 85),Z740⟩,⟨Z1818,(R Z5700 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2518 113),(R Z6436 u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3677,Z7014,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4724 u124 124) u126 126),(R Z7222 u74 74),(R u65 Z128 65)⟩,⟨(R Z1145 u85 85),Z5288,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2038 48),(R Z5832 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),Z6672,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z350,(R Z4936 u127 127),(R (R Z7334 u21 21) u85 85),Z350⟩,⟨(R u32 Z1425 32),Z5475,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,Z6032,Z2230,Z2230⟩,⟨Z3167,(R (R Z6782 u68 68) u89 89),Z3167,Z3167⟩⟩,⟨⟨Z634,(R Z5018 u124 124),Z7469,Z634⟩,⟨(R u96 Z1643 96),(R Z5574 u124 124),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2361 48),(R Z6216 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3503,Z6891,Z3503,Z3503⟩⟩,⟨⟨Z770,Z5149,(R (R Z7668 u21 21) u85 85),Z770⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5730 u126 126),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6476 u21 21) u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3762,Z7102,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4818,(R (R Z7238 u74 74) u89 89),(R u65 Z231 65)⟩,⟨(R u32 Z1218 32),(R Z5337 u124 124),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2113,(R (R Z5862 u126 126) u127 127),Z2113,Z2113⟩,⟨(R (R (R Z2994 u114 114) u124 124) u126 126),(R Z6718 u68 68),(R (R (R Z2994 u114 114) u124 124) u126 126),(R (R (R Z2994 u114 114) u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4956,Z7362,(R u65 Z447 65)⟩,⟨Z1502,(R (R Z5508 u126 126) u127 127),Z1502,Z1502⟩,⟨(R u48 Z2254 48),Z6092,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6816 u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z659,(R Z5041 u127 127),(R (R Z7577 u21 21) u85 85),Z659⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5616 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2409 48),Z6268,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3561,(R (R Z6913 u74 74) u119 119),Z3561,Z3561⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z5186 u127 127),(R (R Z7687 u21 21) u85 85),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1918,(R (R Z5751 u124 124) u127 127),Z1918,Z1918⟩,⟨(R u49 Z2693 49),(R Z6512 u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3824,(R Z7126 u89 89),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z288,(R Z4888 u127 127),(R Z7265 u74 74),Z288⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5377,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R Z5954 u68 68),Z2146,Z2146⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6739 u68 68),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4981,(R Z7388 u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R Z5531 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨Z3384,(R (R Z6832 u68 68) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z693,(R Z5070 u124 124),(R (R (R Z7636 u21 21) u85 85) u89 89),Z693⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5669 u124 124),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2472 112),Z6328,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3642,Z6961,Z3642,Z3642⟩⟩,⟨⟨Z971,Z5224,Z7746,Z971⟩,⟨Z1950,(R Z5781 u126 126),Z1950,Z1950⟩,⟨Z2770,Z6564,Z2770,Z2770⟩,⟨Z3862,(R Z7168 u119 119),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R Z7194 u74 74),(R u65 Z32 65)⟩,⟨(R u82 Z1028 82),(R Z5266 u126 126),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1999,(R Z5813 u127 127),Z1999,Z1999⟩,⟨Z2853,Z6628,Z2853,Z2853⟩⟩,⟨⟨Z335,Z4924,(R Z7296 u89 89),Z335⟩,⟨Z1404,(R (R Z5417 u126 126) u127 127),Z1404,Z1404⟩,⟨Z2205,(R Z6000 u68 68),Z2205,Z2205⟩,⟨(R Z3130 u57 57),(R (R Z6768 u68 68) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z588,Z5004,(R (R Z7432 u21 21) u85 85),Z588⟩,⟨(R u96 Z1599 96),Z5559,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2342,Z2342⟩,⟨Z3446,(R Z6864 u68 68),Z3446,Z3446⟩⟩,⟨⟨Z746,(R Z5125 u126 126),(R (R (R Z7656 u21 21) u85 85) u119 119),Z746⟩,⟨Z1828,(R (R Z5706 u124 124) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3703,(R (R Z7042 u74 74) u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4751,(R Z7226 u74 74),(R u2 Z152 2)⟩,⟨Z1191,(R Z5304 u124 124),Z1191,Z1191⟩,⟨(R u48 Z2045 48),(R (R Z5837 u126 126) u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2942 u89 89),Z6686,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z354,Z4941,(R (R Z7338 u21 21) u85 85),Z354⟩,⟨(R u32 Z1432 32),(R Z5480 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,Z6040,Z2235,Z2235⟩,⟨Z3181,(R Z6787 u68 68),Z3181,Z3181⟩⟩,⟨⟨Z645,Z5025,Z7477,Z645⟩,⟨(R u96 Z1647 96),(R Z5578 u124 124),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2375 112),(R Z6228 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3510,Z6895,Z3510,Z3510⟩⟩,⟨⟨Z774,Z5161,(R (R Z7672 u21 21) u85 85),Z774⟩,⟨(R Z1892 u33 33),Z5738,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2664,(R (R Z6484 u21 21) u85 85),Z2664,Z2664⟩,⟨Z3767,(R (R Z7108 u21 21) u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z247,Z4841,(R (R (R Z7244 u74 74) u89 89) u119 119),Z247⟩,⟨(R u96 Z1232 96),Z5353,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2121,(R (R Z5866 u124 124) u126 126),Z2121,Z2121⟩,⟨Z2999,(R Z6724 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z471,Z4966,(R Z7366 u119 119),Z471⟩,⟨(R Z1515 u89 89),(R Z5518 u124 124),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2261 48),Z6100,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z6820 u21 21) u68 68) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z667,(R Z5050 u127 127),(R Z7593 u119 119),Z667⟩,⟨Z1712,Z5643,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6280 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3578,Z6919,Z3578,Z3578⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R Z5191 u124 124) u127 127),(R Z7695 u89 89),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1923,(R Z5760 u127 127),Z1923,Z1923⟩,⟨(R u113 Z2724 113),(R Z6526 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3830,(R Z7133 u119 119),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4901 u124 124) u126 126),(R Z7270 u74 74),(R Z295 u66 66)⟩,⟨(R Z1329 u18 18),(R Z5389 u127 127),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2162,(R (R Z5962 u68 68) u74 74),Z2162,Z2162⟩,⟨(R Z3051 u127 127),(R Z6746 u68 68),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z543,Z4985,(R Z7393 u119 119),Z543⟩,⟨(R u96 Z1547 96),Z5537,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,Z6146,Z2315,Z2315⟩,⟨Z3394,(R (R Z6836 u68 68) u89 89),Z3394,Z3394⟩⟩,⟨⟨Z705,Z5078,(R (R (R Z7640 u21 21) u85 85) u89 89),Z705⟩,⟨Z1796,(R Z5679 u127 127),Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z6344,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3649,(R (R Z6974 u21 21) u85 85),Z3649,Z3649⟩⟩,⟨⟨(R Z983 u81 81),Z5231,Z7771,(R Z983 u81 81)⟩,⟨Z1958,(R (R Z5786 u124 124) u126 126),Z1958,Z1958⟩,⟨(R Z2783 u114 114),Z6578,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3868,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4100,(R Z7200 u74 74),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z1116 u18 18) u21 21),(R Z5274 u124 124),(R (R Z1116 u18 18) u21 21),(R (R Z1116 u18 18) u21 21)⟩,⟨Z2021,Z5823,Z2021,Z2021⟩,⟨Z2866,Z6644,Z2866,Z2866⟩⟩,⟨⟨Z342,Z4928,(R Z7303 u119 119),Z342⟩,⟨(R Z1409 u89 89),Z5436,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2219,(R Z6012 u68 68),Z2219,Z2219⟩,⟨(R (R Z3152 u126 126) u127 127),(R Z6773 u68 68),(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R Z5009 u124 124),(R Z7439 u89 89),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1604 96),(R Z5564 u126 126),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2346,(R (R Z6192 u74 74) u89 89),Z2346,Z2346⟩,⟨Z3454,(R Z6876 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z761,(R Z5137 u127 127),(R (R Z7660 u21 21) u85 85),Z761⟩,⟨Z1844,(R Z5716 u127 127),Z1844,Z1844⟩,⟨(R Z2626 u119 119),(R (R Z6460 u21 21) u85 85),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3710,(R Z7050 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u2 Z157 2),Z4773,(R (R (R Z7230 u21 21) u74 74) u85 85),(R u2 Z157 2)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z5309 u127 127),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2083,(R (R Z5850 u124 124) u126 126),Z2083,Z2083⟩,⟨Z2962,(R Z6698 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z374,Z4945,(R (R Z7342 u21 21) u85 85),Z374⟩,⟨(R u96 Z1450 96),(R Z5498 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,(R Z6058 u89 89),Z2239,Z2239⟩,⟨Z3223,(R (R (R Z6806 u21 21) u68 68) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z650,Z5029,(R Z7485 u119 119),Z650⟩,⟨(R u96 Z1651 96),(R Z5582 u126 126),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2387 112),Z6244,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3528,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3528,Z3528⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z5171 u127 127),(R (R (R Z7678 u21 21) u85 85) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1899,Z5743,Z1899,Z1899⟩,⟨(R Z2677 u114 114),(R (R Z6492 u21 21) u85 85),(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3774,(R (R Z7112 u21 21) u85 85),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z263,Z4854,(R Z7249 u74 74),Z263⟩,⟨(R u96 Z1241 96),(R Z5360 u124 124),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2130,(R (R Z5870 u124 124) u127 127),Z2130,Z2130⟩,⟨Z3018,(R Z6729 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z475,Z4971,Z7372,Z475⟩,⟨Z1519,Z5522,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z6108,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3328,(R (R (R Z6824 u21 21) u68 68) u85 85),Z3328,Z3328⟩⟩,⟨⟨Z671,(R (R Z5054 u124 124) u126 126),(R Z7601 u119 119),Z671⟩,⟨Z1749,(R Z5649 u127 127),Z1749,Z1749⟩,⟨(R u112 Z2436 112),Z6290,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3614,Z6926,Z3614,Z3614⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5197,(R Z7713 u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨Z1930,(R Z5771 u124 124),Z1930,Z1930⟩,⟨Z2748,Z6536,Z2748,Z2748⟩,⟨Z3852,Z7147,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z300,Z4905,(R (R Z7274 u74 74) u119 119),Z300⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5402 u127 127),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2170,(R Z5980 u68 68),Z2170,Z2170⟩,⟨Z3067,(R (R (R Z6753 u68 68) u74 74) u89 89),Z3067,Z3067⟩⟩,⟨⟨Z554,Z4992,(R (R Z7411 u21 21) u85 85),Z554⟩,⟨(R u96 Z1559 96),(R Z5541 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,(R Z6154 u119 119),Z2327,Z2327⟩,⟨Z3424,(R Z6840 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z721,Z5093,(R (R Z7644 u21 21) u85 85),Z721⟩,⟨Z1800,(R Z5684 u124 124),Z1800,Z1800⟩,⟨(R u112 Z2483 112),(R Z6408 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3660,(R (R Z6979 u21 21) u85 85),Z3660,Z3660⟩⟩,⟨⟨(R Z988 u81 81),Z5250,(R Z7787 u119 119),(R Z988 u81 81)⟩,⟨Z1968,(R Z5793 u124 124),Z1968,Z1968⟩,⟨Z2790,(R Z6588 u119 119),Z2790,Z2790⟩,⟨Z3873,(R Z7180 u74 74),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u2 Z61 2) u18 18),Z4576,(R Z7218 u74 74),(R (R u2 Z61 2) u18 18)⟩,⟨(R u82 Z1134 82),(R Z5282 u124 124),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2027 u104 104) u119 119),(R Z5827 u127 127),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R (R Z2891 u104 104) u119 119),(R Z6660 u119 119),(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩⟩,⟨⟨Z346,Z4932,(R Z7328 u119 119),Z346⟩,⟨Z1413,(R Z5463 u127 127),Z1413,Z1413⟩,⟨Z2226,(R Z6022 u68 68),Z2226,Z2226⟩,⟨(R Z3156 u126 126),(R Z6777 u68 68),(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z618,Z5014,Z7451,Z618⟩,⟨(R u32 Z1633 32),(R Z5569 u124 124),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2351 48),(R Z6202 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3465,(R Z6884 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z766,Z5144,(R (R Z7664 u21 21) u85 85),Z766⟩,⟨Z1858,(R Z5723 u126 126),Z1858,Z1858⟩,⟨Z2647,(R (R Z6468 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3758,Z7066,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z161,Z4793,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z161⟩,⟨(R u32 Z1209 32),Z5332,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5857 u124 124),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6712,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4949 u124 124),(R Z7350 u89 89),(R Z403 u104 104)⟩,⟨Z1478,(R Z5503 u124 124),Z1478,Z1478⟩,⟨(R u48 Z2243 48),Z6076,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,(R Z6810 u68 68),Z3234,Z3234⟩⟩,⟨⟨Z654,(R Z5033 u124 124),(R (R Z7572 u21 21) u85 85),Z654⟩,⟨(R u96 Z1655 96),(R (R Z5586 u126 126) u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),(R Z6252 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3553,(R Z6909 u74 74),Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5182 u127 127),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1906,(R Z5747 u124 124),Z1906,Z1906⟩,⟨(R u49 Z2682 49),(R Z6504 u89 89),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3810,(R (R Z7117 u21 21) u85 85),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z281,(R Z4867 u127 127),(R Z7255 u74 74),Z281⟩,⟨Z1255,(R Z5372 u127 127),Z1255,Z1255⟩,⟨Z2135,Z5922,Z2135,Z2135⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6735 u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z518,(R Z4976 u124 124),Z7378,Z518⟩,⟨(R u32 Z1523 32),Z5527,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,(R (R Z6124 u21 21) u85 85),Z2300,Z2300⟩,⟨Z3335,(R (R (R Z6828 u21 21) u68 68) u85 85),Z3335,Z3335⟩⟩,⟨⟨Z679,Z5062,(R Z7629 u119 119),Z679⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5661 u126 126),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2462 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3618,Z6933,Z3618,Z3618⟩⟩,⟨⟨Z967,Z5211,(R (R Z7728 u89 89) u119 119),Z967⟩,⟨Z1937,(R Z5777 u126 126),Z1937,Z1937⟩,⟨(R Z2755 u50 50),Z6548,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3858,(R Z7159 u119 119),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z320,Z4910,(R Z7282 u74 74),Z320⟩,⟨Z1375,Z5408,Z1375,Z1375⟩,⟨(R Z2184 u74 74),(R (R Z5988 u68 68) u89 89),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3078,(R (R Z6758 u68 68) u74 74),Z3078,Z3078⟩⟩,⟨⟨Z560,Z4996,Z7421,Z560⟩,⟨(R u32 Z1575 32),(R Z5548 u124 124),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,Z6164,Z2333,Z2333⟩,⟨Z3430,(R Z6845 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z736,Z5104,(R (R (R Z7648 u21 21) u85 85) u119 119),Z736⟩,⟨Z1813,Z5694,Z1813,Z1813⟩,⟨(R u113 Z2512 113),Z6420,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3668,(R Z6986 u89 89),Z3668,Z3668⟩⟩,⟨⟨(R Z1010 u18 18),(R Z5255 u124 124),Z7824,(R Z1010 u18 18)⟩,⟨(R Z1974 u104 104),Z5803,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2801,Z6604,Z2801,Z2801⟩,⟨Z3877,(R Z7185 u74 74),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R (R Z7191 u74 74) u89 89),(R u65 Z27 65)⟩,⟨(R u82 Z1019 82),Z5263,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1993,(R Z5810 u127 127),Z1993,Z1993⟩,⟨Z2841,Z6620,Z2841,Z2841⟩⟩,⟨⟨Z332,Z4921,(R Z7292 u74 74),Z332⟩,⟨Z1394,(R Z5414 u127 127),Z1394,Z1394⟩,⟨Z2202,(R Z5994 u68 68),Z2202,Z2202⟩,⟨Z3115,(R (R Z6763 u68 68) u74 74),Z3115,Z3115⟩⟩,⟨⟨Z567,(R Z5001 u127 127),(R (R Z7429 u21 21) u85 85),Z567⟩,⟨(R u32 Z1580 32),Z5555,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2339,(R Z6176 u74 74),Z2339,Z2339⟩,⟨Z3439,(R (R Z6859 u68 68) u119 119),Z3439,Z3439⟩⟩,⟨⟨Z741,(R Z5114 u127 127),(R (R Z7653 u21 21) u85 85),Z741⟩,⟨Z1821,(R Z5702 u124 124),Z1821,Z1821⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6440,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3680,(R Z7037 u74 74),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4732 u126 126) u127 127),(R (R Z7223 u74 74) u119 119),(R u65 Z129 65)⟩,⟨Z1148,(R Z5291 u127 127),Z1148,Z1148⟩,⟨(R u48 Z2039 48),(R Z5833 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),(R Z6676 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z351,Z4938,(R (R Z7335 u21 21) u85 85),Z351⟩,⟨(R u32 Z1426 32),Z5476,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,(R Z6034 u74 74),Z2231,Z2231⟩,⟨Z3175,(R Z6783 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z5019 u126 126),(R Z7470 u119 119),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),(R Z5575 u126 126),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2362 48),(R (R Z6218 u74 74) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3505,Z6892,Z3505,Z3505⟩⟩,⟨⟨Z771,Z5152,(R (R (R Z7669 u21 21) u85 85) u119 119),Z771⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5731 u127 127),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6478 u21 21) u85 85) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3763,Z7105,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4819,(R (R Z7239 u74 74) u89 89),(R u65 Z233 65)⟩,⟨(R u32 Z1219 32),(R Z5338 u126 126),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2115,(R Z5863 u124 124),Z2115,Z2115⟩,⟨(R (R Z2996 u114 114) u124 124),(R (R (R Z6719 u21 21) u68 68) u85 85),(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4957,Z7363,(R u65 Z450 65)⟩,⟨Z1508,Z5510,Z1508,Z1508⟩,⟨(R u48 Z2255 48),Z6094,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6817 u68 68),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z660,Z5042,(R Z7578 u89 89),Z660⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5624 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),Z6270,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3564,(R Z6914 u74 74),Z3564,Z3564⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R Z5187 u124 124),(R Z7688 u89 89),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1919,(R (R Z5752 u126 126) u127 127),Z1919,Z1919⟩,⟨(R u49 Z2698 49),(R Z6516 u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3827,Z7128,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z289,(R Z4897 u127 127),(R Z7266 u74 74),Z289⟩,⟨Z1307,(R Z5379 u124 124),Z1307,Z1307⟩,⟨Z2156,(R Z5956 u68 68),Z2156,Z2156⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6741 u68 68),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4982,Z7389,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5532,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,Z6138,Z2312,Z2312⟩,⟨Z3385,(R (R Z6833 u68 68) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z694,(R Z5071 u126 126),(R (R (R Z7637 u21 21) u85 85) u89 89),Z694⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5671 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6332,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3644,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3644,Z3644⟩⟩,⟨⟨Z972,Z5225,Z7756,Z972⟩,⟨Z1955,(R Z5782 u127 127),Z1955,Z1955⟩,⟨Z2776,Z6568,Z2776,Z2776⟩,⟨Z3863,Z7172,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4068,(R Z7196 u74 74),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u82 Z1030 82),(R Z5267 u127 127),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z2014,(R (R Z5814 u124 124) u126 126),Z2014,Z2014⟩,⟨Z2856,Z6632,Z2856,Z2856⟩⟩,⟨⟨Z336,Z4925,Z7297,Z336⟩,⟨Z1406,Z5427,Z1406,Z1406⟩,⟨Z2208,(R Z6004 u68 68),Z2208,Z2208⟩,⟨(R Z3131 u57 57),(R Z6769 u68 68),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z590,Z5006,(R (R Z7433 u21 21) u85 85),Z590⟩,⟨(R u96 Z1600 96),Z5560,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2343,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2343,Z2343⟩,⟨Z3447,(R (R Z6865 u68 68) u119 119),Z3447,Z3447⟩⟩,⟨⟨Z747,(R Z5126 u127 127),(R (R Z7657 u21 21) u85 85),Z747⟩,⟨Z1832,(R (R Z5707 u126 126) u127 127),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3704,(R Z7043 u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4757,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u2 Z153 2)⟩,⟨(R Z1195 u85 85),(R Z5305 u126 126),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2047 48),(R Z5842 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z6688,Z2946,Z2946⟩⟩,⟨⟨Z359,Z4942,(R (R (R Z7339 u21 21) u85 85) u119 119),Z359⟩,⟨(R u96 Z1440 96),Z5484,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,Z6044,Z2236,Z2236⟩,⟨Z3182,(R Z6788 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z646,(R Z5026 u124 124),(R Z7479 u119 119),Z646⟩,⟨(R u96 Z1648 96),(R Z5579 u126 126),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2376 112),(R Z6232 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3512,(R Z6897 u119 119),Z3512,Z3512⟩⟩,⟨⟨Z775,(R Z5163 u126 126),(R (R Z7673 u21 21) u85 85),Z775⟩,⟨(R (R Z1894 u5 5) u33 33),Z5739,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2673,(R (R Z6486 u21 21) u85 85),Z2673,Z2673⟩,⟨Z3769,(R (R Z7109 u21 21) u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4843,(R (R Z7245 u74 74) u89 89),(R u2 Z258 2)⟩,⟨(R u96 Z1235 96),Z5355,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2122,(R (R Z5867 u124 124) u127 127),Z2122,Z2122⟩,⟨Z3005,(R Z6725 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z472,Z4967,Z7367,Z472⟩,⟨(R Z1516 u85 85),(R Z5519 u126 126),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2269 112),(R Z6102 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3320,(R (R (R Z6821 u21 21) u68 68) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z668,(R Z5051 u124 124),Z7594,Z668⟩,⟨Z1723,(R Z5644 u124 124),Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z6284,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3589,(R (R Z6920 u21 21) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z936,(R (R Z5192 u126 126) u127 127),(R Z7697 u89 89),Z936⟩,⟨Z1924,Z5764,Z1924,Z1924⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z6528 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3831,Z7135,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4902 u124 124) u127 127),(R Z7271 u74 74),(R Z296 u66 66)⟩,⟨(R Z1333 u18 18),Z5391,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2164,(R (R Z5964 u68 68) u74 74),Z2164,Z2164⟩,⟨Z3054,(R Z6747 u68 68),Z3054,Z3054⟩⟩,⟨⟨Z545,Z4986,(R Z7394 u119 119),Z545⟩,⟨(R u96 Z1548 96),Z5538,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,Z6148,Z2318,Z2318⟩,⟨Z3395,(R (R Z6837 u68 68) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z706,Z5083,(R (R (R Z7641 u21 21) u85 85) u89 89),Z706⟩,⟨Z1797,Z5680,Z1797,Z1797⟩,⟨(R u112 Z2479 112),Z6348,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3651,(R (R Z6975 u21 21) u85 85),Z3651,Z3651⟩⟩,⟨⟨(R Z984 u81 81),Z5235,(R Z7772 u119 119),(R Z984 u81 81)⟩,⟨Z1959,(R (R Z5787 u124 124) u127 127),Z1959,Z1959⟩,⟨(R (R Z2785 u114 114) u126 126),Z6580,(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,⟨Z3869,(R (R Z7177 u74 74) u89 89),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4384,(R (R (R Z7215 u21 21) u74 74) u85 85),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z5276 u127 127),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R (R Z2024 u104 104) u119 119),Z5824,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z2879,Z6648,Z2879,Z2879⟩⟩,⟨⟨Z343,Z4929,Z7304,Z343⟩,⟨(R Z1410 u89 89),(R Z5453 u127 127),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2223,(R (R Z6014 u68 68) u119 119),Z2223,Z2223⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z6774 u68 68),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R Z614 u74 74),(R Z5010 u126 126),(R (R Z7440 u89 89) u119 119),(R Z614 u74 74)⟩,⟨(R u96 Z1606 96),(R Z5565 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2348,(R Z6194 u74 74),Z2348,Z2348⟩,⟨Z3455,(R Z6877 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z762,Z5138,(R (R Z7661 u21 21) u85 85),Z762⟩,⟨Z1846,Z5720,Z1846,Z1846⟩,⟨Z2628,(R (R Z6462 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3733,Z7055,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z158,Z4774,(R (R (R Z7231 u21 21) u74 74) u85 85),Z158⟩,⟨(R Z1199 u119 119),(R (R Z5310 u124 124) u126 126),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2084,(R (R Z5851 u124 124) u127 127),Z2084,Z2084⟩,⟨Z2965,(R Z6700 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z377,Z4946,(R Z7347 u89 89),Z377⟩,⟨(R u96 Z1451 96),Z5499,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R Z6060 u89 89),Z2240,Z2240⟩,⟨Z3224,(R (R Z6807 u68 68) u89 89),Z3224,Z3224⟩⟩,⟨⟨Z651,Z5030,(R (R (R Z7567 u21 21) u85 85) u89 89),Z651⟩,⟨(R u96 Z1652 96),(R Z5583 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3530,(R (R Z6906 u74 74) u89 89),Z3530,Z3530⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5173,(R (R Z7680 u21 21) u85 85),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1900,(R Z5744 u124 124),Z1900,Z1900⟩,⟨(R (R Z2678 u114 114) u124 124),(R Z6496 u89 89),(R (R Z2678 u114 114) u124 124),(R (R Z2678 u114 114) u124 124)⟩,⟨Z3793,(R (R Z7113 u21 21) u85 85),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z267,(R Z4858 u127 127),(R Z7251 u74 74),Z267⟩,⟨(R u96 Z1242 96),(R Z5362 u127 127),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2131,(R (R Z5871 u126 126) u127 127),Z2131,Z2131⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6730 u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z478,Z4972,(R Z7373 u119 119),Z478⟩,⟨(R u32 Z1520 32),Z5524,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),Z6112,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3330,(R (R (R (R Z6825 u21 21) u68 68) u85 85) u119 119),Z3330,Z3330⟩⟩,⟨⟨Z676,(R (R Z5055 u124 124) u127 127),(R Z7608 u119 119),Z676⟩,⟨(R Z1759 u114 114),(R (R Z5651 u124 124) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2453 u127 127),Z6292,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3615,Z6927,Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5198,(R (R Z7714 u89 89) u119 119),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1931,Z5774,Z1931,Z1931⟩,⟨Z2749,Z6540,Z2749,Z2749⟩,⟨Z3854,Z7151,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z308,Z4907,(R Z7275 u74 74),Z308⟩,⟨Z1360,Z5404,Z1360,Z1360⟩,⟨Z2176,(R (R (R Z5982 u21 21) u68 68) u85 85),Z2176,Z2176⟩,⟨Z3068,(R (R Z6754 u68 68) u74 74),Z3068,Z3068⟩⟩,⟨⟨Z557,Z4993,(R Z7412 u89 89),Z557⟩,⟨Z1572,Z5543,Z1572,Z1572⟩,⟨Z2328,(R Z6156 u119 119),Z2328,Z2328⟩,⟨Z3425,(R Z6842 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R Z723 u74 74),Z5097,(R (R Z7645 u21 21) u85 85),(R Z723 u74 74)⟩,⟨Z1801,(R Z5686 u127 127),Z1801,Z1801⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6412,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3663,(R (R Z6980 u21 21) u85 85),Z3663,Z3663⟩⟩,⟨⟨Z989,Z5252,(R Z7808 u119 119),Z989⟩,⟨Z1969,(R Z5794 u126 126),Z1969,Z1969⟩,⟨Z2795,Z6592,Z2795,Z2795⟩,⟨Z3874,(R Z7182 u74 74),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4620 u127 127),(R Z7219 u74 74),(R u65 Z125 65)⟩,⟨(R u82 Z1138 82),(R Z5283 u126 126),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R Z2028 u104 104) u119 119),Z5828,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨(R Z2892 u104 104),Z6664,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z347,Z4933,Z7331,Z347⟩,⟨(R u32 Z1414 32),Z5464,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2227,(R Z6024 u68 68),Z2227,Z2227⟩,⟨(R Z3157 u127 127),(R Z6778 u68 68),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z621,Z5015,Z7455,Z621⟩,⟨(R u32 Z1635 32),(R Z5570 u126 126),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2352 48),(R Z6204 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3467,Z6888,Z3467,Z3467⟩⟩,⟨⟨Z767,(R Z5145 u124 124),(R (R Z7665 u21 21) u85 85),Z767⟩,⟨(R Z1865 u104 104),(R Z5724 u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2648,(R (R Z6470 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3759,(R (R Z7070 u21 21) u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4798 u127 127),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u65 Z221 65)⟩,⟨(R u32 Z1210 32),Z5334,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5859 u127 127),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6713 u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),(R Z4950 u126 126),(R Z7351 u89 89),(R (R Z404 u68 68) u104 104)⟩,⟨Z1479,(R Z5505 u127 127),Z1479,Z1479⟩,⟨(R u48 Z2248 48),Z6080,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3235,(R Z6811 u68 68),Z3235,Z3235⟩⟩,⟨⟨Z656,(R Z5034 u126 126),(R (R Z7573 u21 21) u85 85),Z656⟩,⟨(R u96 Z1656 96),Z5592,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z6258,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3555,(R Z6910 u74 74),Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5183,(R (R (R Z7684 u21 21) u85 85) u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1907,(R Z5748 u126 126),Z1907,Z1907⟩,⟨(R u49 Z2686 49),(R Z6506 u89 89),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3820,(R Z7118 u89 89),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z282,(R Z4875 u127 127),(R Z7256 u74 74),Z282⟩,⟨(R (R Z1275 u9 9) u17 17),Z5374,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2136,Z5934,Z2136,Z2136⟩,⟨Z3041,(R (R (R Z6736 u21 21) u68 68) u85 85),Z3041,Z3041⟩⟩,⟨⟨Z519,(R Z4977 u126 126),(R Z7379 u119 119),Z519⟩,⟨(R u32 Z1530 32),Z5528,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R Z6126 u89 89),Z2303,Z2303⟩,⟨Z3337,(R (R Z6829 u68 68) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z680,Z5064,(R (R (R Z7633 u21 21) u85 85) u89 89),Z680⟩,⟨Z1765,(R Z5662 u127 127),Z1765,Z1765⟩,⟨(R u48 Z2463 48),Z6312,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3619,(R (R Z6934 u21 21) u85 85),Z3619,Z3619⟩⟩,⟨⟨Z968,Z5213,(R (R Z7729 u89 89) u119 119),Z968⟩,⟨Z1943,(R Z5778 u127 127),Z1943,Z1943⟩,⟨(R Z2757 u50 50),Z6552,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3859,Z7161,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4911,(R Z7285 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨Z1376,(R Z5409 u124 124),Z1376,Z1376⟩,⟨(R Z2185 u74 74),(R Z5989 u68 68),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3105,(R (R Z6759 u68 68) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z561,Z4997,(R (R (R Z7423 u21 21) u85 85) u89 89),Z561⟩,⟨(R u32 Z1576 32),(R Z5549 u126 126),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,Z6168,Z2334,Z2334⟩,⟨Z3433,(R Z6846 u68 68),Z3433,Z3433⟩⟩,⟨⟨Z737,Z5107,(R (R Z7649 u21 21) u85 85),Z737⟩,⟨Z1814,(R Z5695 u124 124),Z1814,Z1814⟩,⟨(R u113 Z2513 113),Z6424,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3670,(R Z6989 u89 89),Z3670,Z3670⟩⟩,⟨⟨Z1014,(R Z5257 u127 127),(R Z7845 u119 119),Z1014⟩,⟨(R Z1976 u104 104),(R Z5804 u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2807,Z6606,Z2807,Z2807⟩,⟨Z3878,(R Z7186 u74 74),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R Z7192 u74 74),(R u65 Z28 65)⟩,⟨Z1022,Z5264,Z1022,Z1022⟩,⟨Z1994,(R Z5811 u124 124),Z1994,Z1994⟩,⟨Z2843,Z6622,Z2843,Z2843⟩⟩,⟨⟨Z333,Z4922,Z7294,Z333⟩,⟨Z1395,(R (R Z5415 u124 124) u126 126),Z1395,Z1395⟩,⟨Z2203,(R Z5996 u68 68),Z2203,Z2203⟩,⟨Z3121,(R Z6766 u68 68),Z3121,Z3121⟩⟩,⟨⟨Z569,Z5002,(R (R (R Z7430 u21 21) u85 85) u119 119),Z569⟩,⟨(R u32 Z1581 32),(R Z5557 u126 126),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2340,(R Z6182 u74 74),Z2340,Z2340⟩,⟨Z3443,(R Z6861 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z742,Z5116,(R (R Z7654 u21 21) u85 85),Z742⟩,⟨Z1822,(R Z5704 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6444,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3699,(R Z7040 u74 74),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4743,(R Z7224 u74 74),(R u65 Z130 65)⟩,⟨Z1167,(R Z5297 u127 127),Z1167,Z1167⟩,⟨(R u48 Z2041 48),(R Z5834 u127 127),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z6680,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z352,Z4939,(R (R Z7336 u21 21) u85 85),Z352⟩,⟨(R u32 Z1430 32),(R Z5478 u124 124),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,(R Z6035 u74 74),Z2232,Z2232⟩,⟨Z3176,(R Z6785 u68 68),Z3176,Z3176⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z5020 u127 127),Z7471,(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),(R Z5576 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2363 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3506,Z6893,Z3506,Z3506⟩⟩,⟨⟨Z772,(R Z5156 u127 127),(R (R Z7670 u21 21) u85 85),Z772⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨Z2660,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2660,Z2660⟩,⟨Z3764,Z7106,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4822,(R (R Z7240 u74 74) u89 89),(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),(R Z5339 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,(R Z5864 u126 126),Z2116,Z2116⟩,⟨(R (R Z2997 u114 114) u126 126),(R (R Z6720 u68 68) u89 89),(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4958,Z7364,(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5514,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z6096,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z665,(R Z5044 u124 124),(R (R Z7584 u89 89) u119 119),Z665⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5628,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),Z6272,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3566,(R Z6915 u74 74),Z3566,Z3566⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z5188 u126 126),(R Z7689 u89 89),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1920,Z5757,Z1920,Z1920⟩,⟨(R u113 Z2712 113),(R Z6522 u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3828,Z7129,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z293,(R Z4898 u124 124),(R Z7267 u74 74),Z293⟩,⟨Z1317,(R Z5380 u126 126),Z1317,Z1317⟩,⟨Z2158,(R Z5958 u68 68),Z2158,Z2158⟩,⟨(R Z3049 u124 124),(R Z6742 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4983,Z7390,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5534,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,Z6140,Z2313,Z2313⟩,⟨Z3388,(R (R Z6834 u68 68) u89 89),Z3388,Z3388⟩⟩,⟨⟨Z695,(R Z5072 u127 127),(R (R (R Z7638 u21 21) u85 85) u89 89),Z695⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5676,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),(R Z6336 u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3645,(R (R Z6972 u21 21) u85 85),Z3645,Z3645⟩⟩,⟨⟨Z979,Z5227,Z7762,Z979⟩,⟨Z1956,(R Z5784 u126 126),Z1956,Z1956⟩,⟨(R (R Z2781 u114 114) u126 126),Z6572,(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,⟨Z3864,(R Z7173 u74 74),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4076,(R Z7197 u74 74),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1040 u68 68),Z5269,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z2016,(R (R Z5815 u124 124) u127 127),Z2016,Z2016⟩,⟨Z2864,Z6636,Z2864,Z2864⟩⟩,⟨⟨Z340,Z4926,Z7301,Z340⟩,⟨(R Z1407 u89 89),(R Z5429 u126 126),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2209,(R Z6006 u68 68),Z2209,Z2209⟩,⟨Z3150,(R Z6771 u68 68),Z3150,Z3150⟩⟩,⟨⟨Z591,Z5007,(R Z7435 u89 89),Z591⟩,⟨(R u96 Z1601 96),Z5562,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2344,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2344,Z2344⟩,⟨Z3451,(R Z6873 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z748,Z5132,(R (R Z7658 u21 21) u85 85),Z748⟩,⟨Z1834,Z5712,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R (R Z6456 u21 21) u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3706,(R Z7045 u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4763,(R (R (R Z7228 u21 21) u74 74) u85 85),(R u2 Z154 2)⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5306 u127 127),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2048 48),(R Z5846 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R Z6692 u119 119),Z2958,Z2958⟩⟩,⟨⟨Z360,Z4943,(R (R Z7340 u21 21) u85 85),Z360⟩,⟨(R u96 Z1444 96),(R Z5487 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,Z6052,Z2237,Z2237⟩,⟨Z3184,(R (R Z6789 u68 68) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z647,(R Z5027 u126 126),Z7480,Z647⟩,⟨(R u96 Z1649 96),(R Z5580 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z6236,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3515,Z6899,Z3515,Z3515⟩⟩,⟨⟨Z777,(R Z5164 u127 127),(R (R (R Z7674 u21 21) u85 85) u119 119),Z777⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z5741 u126 126),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2675 u114 114) u124 124),(R (R Z6488 u21 21) u85 85),(R (R Z2675 u114 114) u124 124),(R (R Z2675 u114 114) u124 124)⟩,⟨Z3771,(R (R Z7110 u21 21) u85 85),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z261,(R Z4846 u124 124),(R (R Z7246 u74 74) u89 89),Z261⟩,⟨(R u96 Z1236 96),Z5357,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2125,(R (R Z5868 u126 126) u127 127),Z2125,Z2125⟩,⟨Z3006,(R (R Z6727 u68 68) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R u2 Z473 2),Z4968,Z7368,(R u2 Z473 2)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5520 u127 127),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),(R Z6104 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3322,(R (R (R Z6822 u21 21) u68 68) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z669,(R Z5052 u126 126),Z7595,Z669⟩,⟨(R u2 Z1725 2),(R Z5645 u126 126),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u112 Z2432 112),Z6286,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3595,Z6924,Z3595,Z3595⟩⟩,⟨⟨Z941,Z5195,(R Z7698 u89 89),Z941⟩,⟨Z1927,(R Z5765 u124 124),Z1927,Z1927⟩,⟨Z2734,(R Z6532 u89 89),Z2734,Z2734⟩,⟨Z3842,Z7136,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4903 u126 126) u127 127),(R Z7272 u74 74),(R Z298 u66 66)⟩,⟨(R u82 Z1348 82),Z5393,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2165,(R Z5966 u68 68),Z2165,Z2165⟩,⟨Z3060,(R (R Z6751 u68 68) u74 74),Z3060,Z3060⟩⟩,⟨⟨Z550,(R Z4988 u124 124),Z7395,Z550⟩,⟨(R u96 Z1556 96),(R Z5539 u124 124),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2319,Z6150,Z2319,Z2319⟩,⟨Z3397,(R (R Z6838 u68 68) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z707,(R Z5087 u127 127),(R (R (R Z7642 u21 21) u85 85) u89 89),Z707⟩,⟨Z1798,Z5681,Z1798,Z1798⟩,⟨(R u112 Z2480 112),(R (R Z6402 u21 21) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3654,(R (R Z6976 u21 21) u85 85),Z3654,Z3654⟩⟩,⟨⟨(R Z985 u81 81),Z5241,Z7773,(R Z985 u81 81)⟩,⟨Z1960,(R (R Z5788 u126 126) u127 127),Z1960,Z1960⟩,⟨(R (R Z2786 u114 114) u126 126),Z6582,(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,⟨Z3870,(R Z7178 u74 74),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z4512 u127 127),(R (R Z7216 u74 74) u89 89),(R u2 (R u1 Z42 1) 2)⟩,⟨(R Z1121 u18 18),Z5280,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z2025 u104 104),(R Z5825 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2888 u119 119),Z6652,(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z344,Z4930,Z7305,Z344⟩,⟨Z1411,Z5455,Z1411,Z1411⟩,⟨Z2224,(R (R Z6016 u68 68) u119 119),Z2224,Z2224⟩,⟨(R (R Z3154 u126 126) u127 127),(R (R Z6775 u68 68) u119 119),(R (R Z3154 u126 126) u127 127),(R (R Z3154 u126 126) u127 127)⟩⟩,⟨⟨(R Z616 u68 68),(R Z5011 u127 127),(R Z7442 u89 89),(R Z616 u68 68)⟩,⟨(R Z1624 u127 127),Z5567,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2349 48),(R Z6196 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,(R (R Z6879 u68 68) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z764,Z5139,(R (R Z7662 u21 21) u85 85),Z764⟩,⟨Z1847,Z5721,Z1847,Z1847⟩,⟨Z2645,(R (R Z6464 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3739,(R (R Z7056 u21 21) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z159,Z4779,(R (R (R Z7232 u21 21) u74 74) u85 85),Z159⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z5312 u126 126) u127 127),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z5852 u126 126) u127 127),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6704,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4947,(R Z7348 u89 89),Z378⟩,⟨(R u96 Z1456 96),(R Z5501 u126 126),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z6072,Z2241,Z2241⟩,⟨Z3225,(R Z6808 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z652,Z5031,(R (R Z7568 u21 21) u85 85),Z652⟩,⟨(R u96 Z1653 96),(R (R Z5584 u124 124) u126 126),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,(R (R Z6248 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3531,(R Z6907 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z5177 u127 127),(R (R Z7681 u21 21) u85 85),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1901,(R Z5745 u126 126),Z1901,Z1901⟩,⟨(R (R Z2680 u114 114) u124 124),(R Z6498 u89 89),(R (R Z2680 u114 114) u124 124),(R (R Z2680 u114 114) u124 124)⟩,⟨Z3794,(R (R (R Z7114 u21 21) u85 85) u119 119),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z276,Z4860,(R (R Z7253 u74 74) u119 119),Z276⟩,⟨(R u96 Z1244 96),Z5368,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2133,(R (R (R Z5872 u124 124) u126 126) u127 127),Z2133,Z2133⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6731 u68 68) u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u2 Z479 2),Z4973,Z7375,(R u2 Z479 2)⟩,⟨(R u32 Z1521 32),Z5525,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6120,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3331,(R (R (R Z6826 u21 21) u68 68) u85 85),Z3331,Z3331⟩⟩,⟨⟨Z677,(R (R Z5056 u126 126) u127 127),Z7611,Z677⟩,⟨(R (R Z1761 u66 66) u114 114),(R (R Z5652 u126 126) u127 127),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2456 48),Z6300,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3616,(R Z6928 u119 119),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5202,(R Z7715 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1932,Z5775,Z1932,Z1932⟩,⟨Z2750,Z6544,Z2750,Z2750⟩,⟨Z3855,Z7152,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z309,Z4908,(R Z7277 u74 74),Z309⟩,⟨Z1363,(R Z5405 u124 124),Z1363,Z1363⟩,⟨Z2179,(R (R (R Z5984 u21 21) u68 68) u85 85),Z2179,Z2179⟩,⟨Z3075,(R (R Z6755 u68 68) u74 74),Z3075,Z3075⟩⟩,⟨⟨Z558,Z4994,Z7413,Z558⟩,⟨(R u32 Z1573 32),Z5544,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2330,Z6160,Z2330,Z2330⟩,⟨Z3427,(R Z6843 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z724,(R Z5100 u126 126),(R (R Z7646 u21 21) u85 85),Z724⟩,⟨Z1809,Z5689,Z1809,Z1809⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6416,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3665,(R (R Z6981 u21 21) u85 85),Z3665,Z3665⟩⟩,⟨⟨Z999,Z5253,Z7811,Z999⟩,⟨(R Z1971 u104 104),(R Z5800 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2796,Z6596,Z2796,Z2796⟩,⟨Z3875,(R Z7183 u74 74),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4716 u126 126),(R Z7220 u74 74),(R u65 Z126 65)⟩,⟨(R u82 Z1139 82),(R Z5284 u127 127),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u48 Z2032 48),(R Z5829 u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),Z6666,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z348,(R Z4934 u124 124),(R (R (R Z7332 u21 21) u85 85) u89 89),Z348⟩,⟨(R u32 Z1419 32),(R Z5472 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R Z6028 u68 68),Z2228,Z2228⟩,⟨Z3163,(R Z6780 u68 68),Z3163,Z3163⟩⟩,⟨⟨Z622,Z5016,Z7458,Z622⟩,⟨(R u32 Z1636 32),(R Z5571 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),(R Z6208 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3500,(R (R Z6889 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z768,(R Z5146 u126 126),(R (R Z7666 u21 21) u85 85),Z768⟩,⟨(R (R Z1866 u68 68) u104 104),Z5727,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6472 u21 21) u85 85),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3760,(R (R Z7095 u21 21) u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4812 u127 127),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u65 Z225 65)⟩,⟨(R u32 Z1215 32),Z5335,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R (R Z5860 u124 124) u126 126),Z2110,Z2110⟩,⟨Z2982,(R (R Z6714 u68 68) u74 74),Z2982,Z2982⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z4951 u127 127),(R Z7352 u89 89),(R (R Z405 u68 68) u104 104)⟩,⟨Z1485,(R (R Z5506 u124 124) u126 126),Z1485,Z1485⟩,⟨(R u48 Z2249 48),Z6084,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3236,(R (R Z6814 u68 68) u119 119),Z3236,Z3236⟩⟩,⟨⟨Z657,(R Z5035 u127 127),(R (R (R Z7574 u21 21) u85 85) u119 119),Z657⟩,⟨(R u96 Z1657 96),(R Z5597 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6260,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3559,(R Z6911 u74 74),Z3559,Z3559⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5184 u124 124),(R (R Z7685 u21 21) u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1911,(R Z5749 u127 127),Z1911,Z1911⟩,⟨(R u49 Z2687 49),(R Z6508 u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3821,(R Z7120 u89 89),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z283,Z4879,(R Z7257 u74 74),Z283⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5375,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2144,Z5946,Z2144,Z2144⟩,⟨Z3045,(R (R Z6737 u68 68) u89 89),Z3045,Z3045⟩⟩,⟨⟨Z522,(R Z4978 u127 127),Z7380,Z522⟩,⟨(R u32 Z1531 32),(R Z5529 u124 124),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R Z6128 u89 89),Z2306,Z2306⟩,⟨Z3339,(R (R Z6830 u68 68) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z689,Z5068,(R (R (R Z7634 u21 21) u85 85) u89 89),Z689⟩,⟨Z1770,Z5666,Z1770,Z1770⟩,⟨(R u48 Z2468 48),Z6320,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3620,(R (R Z6959 u21 21) u85 85),Z3620,Z3620⟩⟩,⟨⟨Z969,Z5217,(R Z7730 u89 89),Z969⟩,⟨Z1946,Z5779,Z1946,Z1946⟩,⟨(R Z2759 u50 50),(R Z6556 u119 119),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3860,Z7165,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z329,Z4913,(R Z7286 u74 74),Z329⟩,⟨Z1379,(R Z5410 u126 126),Z1379,Z1379⟩,⟨(R Z2188 u74 74),(R Z5990 u68 68),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3107,(R (R (R Z6760 u68 68) u74 74) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z562,Z4998,(R (R Z7424 u21 21) u85 85),Z562⟩,⟨(R u32 Z1577 32),(R Z5550 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2335,(R Z6172 u74 74),Z2335,Z2335⟩,⟨Z3434,(R Z6847 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z738,Z5108,(R (R Z7650 u21 21) u85 85),Z738⟩,⟨Z1815,(R Z5697 u127 127),Z1815,Z1815⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3672,Z6999,Z3672,Z3672⟩⟩,⟨⟨(R Z1015 u18 18),Z5258,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1977,(R Z5805 u126 126),Z1977,Z1977⟩,⟨(R Z2808 u51 51),Z6608,(R Z2808 u51 51),(R Z2808 u51 51)⟩,⟨Z3879,(R Z7187 u74 74),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35786 ok35786)
