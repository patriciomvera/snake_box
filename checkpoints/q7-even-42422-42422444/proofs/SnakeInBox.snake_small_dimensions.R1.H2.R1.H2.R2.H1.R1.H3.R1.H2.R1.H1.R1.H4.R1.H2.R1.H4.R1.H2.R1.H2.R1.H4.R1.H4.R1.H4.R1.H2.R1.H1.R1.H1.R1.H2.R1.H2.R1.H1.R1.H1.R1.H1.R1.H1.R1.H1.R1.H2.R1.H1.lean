import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34480 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 129754989985965) (lf 1135020368882270286) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436448841) (lf 1098953083653931016) (lf 5436448841) (lf 5436448841)) (node (lf 16846315731) (lf 294938) (lf 16846315731) (lf 16846315731))) (node (node (lf 9961448981879765196810) (lf 1080953530431176720) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65425170161715) (lf 8043492070646436053020) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804250415255) (lf 882782497342177292) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 1044942872669356068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1252047979033116695) (lf 837756396606275614) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094009373) (lf 9298140884738121613342) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 78068681228302) (lf 16980353237) (lf 16980353237)) (node (lf 3277079) (lf 1107993268392067122) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843072142) (lf 98966985834548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 46734143692805) (lf 8657453082) (lf 46734143692805) (lf 46734143692805)) (node (lf 16644907176) (lf 1098960780235325462) (lf 16644907176) (lf 16644907176)) (node (lf 3408193) (lf 130857722298476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271621) (lf 3375481) (lf 13745036271621) (lf 13745036271621)) (node (lf 130854635831471) (lf 1135026963804553306) (lf 130854635831471) (lf 130854635831471)) (node (lf 1522266157712302146) (lf 1062924286098194440) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1117027414004367540) (lf 409626) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 927837191354318991) (lf 89620398800920) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1515577) (lf 7600896313666168111132) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 891789696731234316) (lf 5973401673) (lf 5973401673)) (node (lf 1139548161054572732) (lf 16778215460) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10330573028833030774792) (lf 1116979577060089886) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341807) (lf 8043708259921224646714) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 882783596853903374) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 1108013059601662002) (lf 3490077) (lf 3490077))) (node (node (lf 1315079681179164676) (lf 963870386754863158) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 44535120453701) (lf 1056806) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091597) (lf 891795194289373206) (lf 139104396091597) (lf 139104396091597)) (lf 3424585))) (node (node (node (lf 122891) (lf 3473789) (lf 122891) (lf 122891)) (node (lf 11879702701) (lf 6420178585559972954128) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 8560181037701221892104) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393817) (lf 16375513114) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 97316510998665) (lf 819744752848519196) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416622745) (lf 6862945487022662680606) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 9224254819355742208012) (lf 1794139) (lf 1794139)) (node (lf 135255903944894) (lf 891820483057057830) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 50031738707979) (lf 1116985077504344104) (lf 50031738707979) (lf 50031738707979)) (node (lf 516153) (lf 10805641224) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 8707745986390446866446) (lf 1056849) (lf 1056849)) (node (lf 3260711) (lf 137452107808836) (lf 3260711) (lf 3260711))) (node (node (lf 89464347826477860678582308) (lf 1080966172667043898) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 130306155323533) (lf 630578717172793352) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194287) (lf 7305793441184017317910) (lf 16175194287) (lf 16175194287)) (lf 3293523))) (node (node (node (lf 95118293082253) (lf 711647910458277904) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864371) (lf 6641539518842936737816) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 639588114645499916) (lf 1761367) (lf 1761367)) (node (lf 1121531563521802424) (lf 107756703236132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295670937) (lf 1080953531236483100) (lf 14295670937) (lf 14295670937)) (node (lf 67623924949019) (lf 837756396941819934) (lf 67623924949019) (lf 67623924949019)) (node (lf 1810525) (lf 8781713105571002810380) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 15972810790) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870935) (lf 810743601377476654) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548473) (lf 882783596853862414) (lf 1548473) (lf 1548473)) (node (lf 1925315) (lf 137448483930126) (lf 1925315) (lf 1925315)) (node (lf 3359023) (lf 8707908146763358076998) (lf 3359023) (lf 3359023))) (node (node (lf 163830319906826) (lf 927853684363739212) (lf 163830319906826) (lf 163830319906826)) (node (lf 131405666967695) (lf 9002650693891923230728) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192074449) (lf 130851950936086) (lf 132507192074449) (lf 132507192074449)) (lf 3440993)))) (node (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 1117009266760155220) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 891787497707962376) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 137447141048346) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87420906365067) (lf 878287699444989976) (lf 87420906365067) (lf 87420906365067)) (node (lf 65425170161703) (lf 6862945485923151052828) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 1071933684510310412) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 13288128548) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 118209782161559) (lf 918823944785068062) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 7822338313941447966760) (lf 12685107373) (lf 12685107373)) (node (lf 16980353181) (lf 1071934784021938190) (lf 16980353181) (lf 16980353181)) (node (lf 3408153) (lf 1044943972181000242) (lf 3408153) (lf 3408153))) (node (node (lf 270361) (lf 954862087988478004) (lf 270361) (lf 270361)) (node (lf 11953868503918561476612) (lf 1318938) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16846282987) (lf 82466727821334) (lf 16846282987) (lf 16846282987)) (node (lf 3522881) (lf 134156391448686) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3473785) (lf 40134926016521) (lf 40134926016521)) (node (lf 130854635823246) (lf 1135043456478969976) (lf 130854635823246) (lf 130854635823246)) (node (lf 133605361377491) (lf 1125974681820905480) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 137447141163034) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 44533509398537) (lf 963859940656201752) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639543) (lf 8855274910680699322396) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 1071933684510408716) (lf 8120901717) (lf 8120901717)) (node (lf 16846348511) (lf 1071984262045827108) (lf 16846348511) (lf 16846348511))) (node (node (lf 119309428007063) (lf 774711505823563816) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228243487) (lf 9150566947541339553850) (lf 4228243487) (lf 4228243487)) (node (lf 1827023) (lf 1062927584633077774) (lf 1827023) (lf 1827023)) (node (lf 3473695) (lf 108864805060676) (lf 3473695) (lf 3473695))) (node (node (lf 161631296618535) (lf 1116992774085738550) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259986953) (lf 409633) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399416012) (lf 1062931982679588886) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3391821))) (node (node (node (lf 1155085) (lf 94568939282476) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 7526983229984559317008) (lf 11879686313) (lf 11879686313)) (node (lf 14832804051) (lf 130851011411976) (lf 14832804051) (lf 14832804051)) (node (lf 113643749955257345633878072) (lf 1071972167417741338) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7674638256168252850316) (lf 89620667236380) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 774706002158518302) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905947) (lf 9076689873965052117004) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162371) (lf 1098986069003108390) (lf 3162371) (lf 3162371))) (node (node (lf 10404369013426501148682) (lf 819749701120606252) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 499769) (lf 1125988426656464904) (lf 499769) (lf 499769)) (node (lf 1827033) (lf 108861181181966) (lf 1827033) (lf 1827033)) (node (lf 3408169) (lf 9224434994127162933316) (lf 3408169) (lf 3408169))) (node (node (lf 128105521160329) (lf 112161125400648) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960629901) (lf 8707493781512778776584) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 9076680872263355498518) (lf 16040714415) (lf 16040714415)) (lf 3424597))) (node (node (node (lf 774704907479523466) (lf 774708755769425936) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 93091568025198314593337380) (lf 7896026202248525037592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 7305550241306580729868) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727731871803) (lf 127550328455204) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 116560313385106) (lf 756694358199435294) (lf 116560313385106) (lf 116560313385106)) (node (lf 137451705696443) (lf 7896044219945569435678) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 9224470992137856385036) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 1108000964973576230) (lf 3211535) (lf 3211535))) (node (node (lf 52231030431771) (lf 918829992434565166) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 1098966829294845966) (lf 1515681) (lf 1515681)) (node (lf 133056612024482) (lf 9076842997451894620174) (lf 133056612024482) (lf 133056612024482)) (node (lf 3195187) (lf 9224416980828165046342) (lf 3195187) (lf 3195187))) (node (node (lf 3288703013) (lf 963882483530252364) (lf 3288703013) (lf 3288703013)) (node (lf 131406606491791) (lf 675614714251886600) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507057856689) (lf 8560235088593331830806) (lf 132507057856689) (lf 132507057856689)) (lf 3539297)))) (node (node (node (node (lf 106663500726410) (lf 3539313) (lf 106663500726410) (lf 106663500726410)) (node (lf 3154436111) (lf 1080981569252753494) (lf 3154436111) (lf 3154436111)) (node (lf 14027448465) (lf 1071931485487136776) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 115454224154650) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113810124972175) (lf 774708756306296856) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802102669463) (lf 9297933718055750565916) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 882782497342259212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658288700) (lf 1071965570347876388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 963857191877664914) (lf 954849988058832926) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685058205) (lf 8043618180232095678508) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 882783596853886990) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 15570108466) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 1116991674574110772) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 294945) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 1044917583901655062) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 8781713156148537688168) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10201727113) (lf 3219847) (lf 10201727113) (lf 10201727113)) (node (lf 3288719377) (lf 6420151563962208682000) (lf 3288719377) (lf 3288719377)) (node (lf 8929206034056095482002) (lf 1044909887320375304) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1062957271447273498) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429036952849072136) (lf 1134996726496591896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825541145) (lf 8043699236229295472668) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 1098955282677383180) (lf 8120901657) (lf 8120901657)) (node (lf 16846151871) (lf 108856349179942) (lf 16846151871) (lf 16846151871))) (node (node (lf 17044376608779) (lf 837761900606865448) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564859) (lf 88520082333708) (lf 1564859) (lf 1564859)) (node (lf 778321) (lf 891790796242960398) (lf 778321) (lf 778321)) (node (lf 3195173) (lf 9076689904751377694788) (lf 3195173) (lf 3195173))) (node (node (lf 26940786663461) (lf 918836589504331834) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 13154656324) (lf 1679437) (lf 1679437)) (node (lf 1135039063399170220) (lf 882787994900512790) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3359055))) (node (node (node (lf 42333143965709) (lf 102265520676922) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686377) (lf 9297870661063897497616) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 9002956938666584981512) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775456473) (lf 1099008059235991578) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1728659) (lf 927848736091652124) (lf 1728659) (lf 1728659)) (node (lf 33539064487963) (lf 6715398556030482104350) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696389844770185242) (lf 129751768203276) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3227907) (lf 1044943972181000230) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280076) (lf 927836092177694764) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466977) (lf 882782497342234636) (lf 466977) (lf 466977)) (node (lf 1810641) (lf 9076689875064563744782) (lf 1810641) (lf 1810641)) (node (lf 3522857) (lf 115462009143366) (lf 3522857) (lf 3522857))) (node (node (lf 127555698237576) (lf 116559171977288) (lf 127555698237576) (lf 127555698237576)) (node (lf 1062970472298815628) (lf 639585916427550728) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 111225898279995991999184976) (lf 8560181045397803286550) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3473751))) (node (node (node (lf 918828892453732493) (lf 837759150552727568) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443220149) (lf 6420178592157042720796) (lf 16443220149) (lf 16443220149)) (node (lf 103366625961301253300994070) (lf 8781289767206029213708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 207815952777274) (lf 108856349179940) (lf 207815952777274) (lf 207815952777274))) (node (node (lf 30238650343447) (lf 774706001822973982) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 9297996769550045495326) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 7231799294908138962958) (lf 8389369933) (lf 8389369933)) (node (lf 3375377) (lf 1108013059601661990) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550798350) (lf 963865988708352046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 565315) (lf 882787994900373526) (lf 565315) (lf 565315)) (node (lf 62129453998121) (lf 9003083042754686468110) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326259) (lf 130855977467986) (lf 3326259) (lf 3326259))) (node (node (lf 7315234853) (lf 1135019267223158860) (lf 7315234853) (lf 7315234853)) (node (lf 1071978771065200782) (lf 7748308125674411048968) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1085498367919390896) (lf 9076843001849941131286) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3260771)))) (node (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 1135024766928781398) (lf 61026049777679) (lf 61026049777679)) (node (lf 1080978823360118928) (lf 882780298319020040) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905641074869) (lf 135247849373722) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113811198828687) (lf 810737553325326360) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287310998) (lf 6863008536317934354460) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9076798002144061472918) (lf 1062926485121433612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 15838576676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1253401) (lf 981874339568369694) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 8043618185729653817398) (lf 16980091037) (lf 16980091037)) (node (lf 6375989279) (lf 1062927584633061390) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 16509747250) (lf 3375389) (lf 3375389))) (node (node (lf 29139809902597) (lf 100066497462326) (lf 29139809902597) (lf 29139809902597)) (node (lf 117661570228418) (lf 107756703236129) (lf 117661570228418) (lf 117661570228418)) (node (lf 132507057873069) (lf 1107967979624366102) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211591) (lf 9224480056511715786868) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 7583703085) (lf 7895909104260166680592) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 107761266884616) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 14093533210) (lf 16577650871) (lf 16577650871))) (node (node (lf 114908697059469) (lf 756694358065217564) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639145) (lf 9150566931048665137180) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 8707745985290935238668) (lf 16711885013) (lf 16711885013)) (node (lf 137455464202462) (lf 129749620244518) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 50031738724379) (lf 954855490918711336) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 630578723279699976) (lf 12819226783) (lf 12819226783)) (node (lf 761889) (lf 1071934784022134798) (lf 761889) (lf 761889)) (node (lf 3326245) (lf 129755526299716) (lf 3326245) (lf 3326245))) (node (node (lf 26940786663433) (lf 981886984287633466) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285802504204) (lf 15570575464) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 201218077605934) (lf 1071939182068645910) (lf 201218077605934) (lf 201218077605934)) (lf 3162451))) (node (node (node (lf 86321394720907) (lf 734170311808974864) (lf 86321394720907) (lf 86321394720907)) (node (lf 168228903354419) (lf 8043483061248158040088) (lf 168228903354419) (lf 168228903354419)) (node (lf 14832804037) (lf 9003056017858387312648) (lf 14832804037) (lf 14832804037)) (node (lf 136905641238713) (lf 1126030756914511898) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14295441555) (lf 963877533110681628) (lf 14295441555) (lf 14295441555)) (node (lf 8254906427) (lf 6863008537417445982238) (lf 8254906427) (lf 8254906427)) (node (lf 1126021967399051474) (lf 8560235083095773691916) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293443) (lf 1126008766681628710) (lf 3293443) (lf 3293443))) (node (node (lf 14832607389) (lf 981879287706239020) (lf 14832607389) (lf 14832607389)) (node (lf 1564861) (lf 78067540377614) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 129751902421006) (lf 1712289) (lf 1712289)) (node (lf 3260715) (lf 134153707094086) (lf 3260715) (lf 3260715))) (node (node (lf 3959791627) (lf 136350381572168) (lf 3959791627) (lf 3959791627)) (node (lf 12322920488879407095822) (lf 78074452492296) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 111225898279994892218925104) (lf 9224263832052555104278) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539291))) (node (node (node (lf 43432789811215) (lf 954852740864573456) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796951) (lf 7526983236581629083676) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415315) (lf 82472767504396) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 135247849472036) (lf 16980598971) (lf 16980598971))) (node (node (lf 1252030385236410391) (lf 810734798842003486) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107771) (lf 8043708244528061857822) (lf 8389107771) (lf 8389107771)) (node (lf 14832853197) (lf 8781325797102559870990) (lf 14832853197) (lf 14832853197)) (node (lf 3490065) (lf 13153894450) (lf 3490065) (lf 3490065))) (node (node (lf 855771900802154638) (lf 1116988376039227438) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1630403) (lf 1071945232067444758) (lf 1630403) (lf 1630403)) (node (lf 136905372803241) (lf 10066542614) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 129757942218856) (lf 3506487) (lf 3506487))) (node (node (lf 90673421238059478307602444) (lf 981897979403911246) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465229) (lf 74769206820872) (lf 5436465229) (lf 5436465229)) (node (lf 16846332147) (lf 9076897045045469675542) (lf 16846332147) (lf 16846332147)) (lf 3309929))))) (node (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 129754184654988) (lf 963886879429279828) (lf 129754184654988) (lf 129754184654988)) (node (lf 7583965261) (lf 74769341120520) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 115454224138266) (lf 2007157) (lf 2007157))) (node (node (lf 9961593097067841052682) (lf 1116982327450206224) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 30239992635415) (lf 8855148809891132719132) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631495) (lf 9395453964) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072701) (lf 1062957271447273508) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834835) (lf 878304192522305566) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 8043618178033072422952) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 9529671694) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 1126007667169984562) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 918833290969448500) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 108856349040666) (lf 46734412128261) (lf 46734412128261)) (node (lf 136355549880488) (lf 1107967979624284182) (lf 136355549880488) (lf 136355549880488)) (node (lf 3440961) (lf 134156257230956) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852209157) (lf 3408249) (lf 40133852209157) (lf 40133852209157)) (node (lf 130853696299150) (lf 1117024659922944112) (lf 130853696299150) (lf 130853696299150)) (node (lf 1522266157846519874) (lf 1071931485487153160) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1135041812513849524) (lf 115454224252954) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 927837191354310794) (lf 918823944382414872) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655861) (lf 7822257242551085383708) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 9395552268) (lf 8120901719) (lf 8120901719)) (node (lf 1139548160517701820) (lf 1108000964973576228) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10268893321) (lf 1134996726899245086) (lf 10268893321) (lf 10268893321)) (node (lf 4228341791) (lf 8043735281518988918842) (lf 4228341791) (lf 4228341791)) (node (lf 14967038159) (lf 891790796242862094) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 1126029657402867762) (lf 3522845) (lf 3522845))) (node (node (lf 1315079681447600132) (lf 963877534855512118) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 48933166964805) (lf 127550328455201) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104396091565) (lf 10066640918) (lf 139104396091565) (lf 139104396091565)) (lf 3457353))) (node (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 11879702697) (lf 6641539514444890226704) (lf 11879702697) (lf 11879702697)) (node (lf 14564368595) (lf 115457848393736) (lf 14564368595) (lf 14564368595)) (node (lf 66528440393785) (lf 16509747226) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 114908697043081) (lf 837759151358033948) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622837) (lf 8043537107742221467678) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278171) (lf 108861046964236) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056893) (lf 13153894438) (lf 1056893) (lf 1056893))) (node (node (lf 10404224882845128286218) (lf 1134999476013858856) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516145) (lf 1044909887320236040) (lf 516145) (lf 516145)) (node (lf 663585) (lf 8781532962685419290638) (lf 663585) (lf 663585)) (node (lf 3309863) (lf 8560235113882099269700) (lf 3309863) (lf 3309863))) (node (node (lf 89464347826477860678582280) (lf 1116994973108994106) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306960629957) (lf 630578717978099720) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507191861423) (lf 107762206408726) (lf 132507191861423) (lf 132507191861423)) (lf 3342675))) (node (node (node (lf 112710479126669) (lf 878288798419763216) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834789) (lf 6862900447727854010392) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106587207) (lf 639588115316588556) (lf 48934106587207) (lf 48934106587207)) (node (lf 1121531562716496056) (lf 108856349081636) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14295670941) (lf 1116982328255512604) (lf 14295670941) (lf 14295670941)) (node (lf 8254873627) (lf 7527109338470707314718) (lf 8254873627) (lf 8254873627)) (node (lf 6241869909) (lf 9003074034455920082956) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 16375513126) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915351) (lf 819750800632234030) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548465) (lf 891790796242821134) (lf 1548465) (lf 1548465)) (node (lf 1925283) (lf 8707908115977032499214) (lf 1925283) (lf 1925283)) (node (lf 3457327) (lf 8781695123058330501190) (lf 3457327) (lf 3457327))) (node (node (lf 163831125213194) (lf 927853686511222860) (lf 163831125213194) (lf 163831125213194)) (node (lf 131406606491847) (lf 9076437670186895654920) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192074417) (lf 134150485868566) (lf 132507192074417) (lf 132507192074417)) (lf 3473761)))) (node (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 1117009263874179139) (lf 3288719399) (lf 3288719399)) (node (lf 7583965201) (lf 9127100424) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 3355754522) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387275) (lf 734173610880778264) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633159703) (lf 8043537106642709839900) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 1125976880844062732) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366077) (lf 945864778902454308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100615985488019) (lf 918841536971112478) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 8043699242826365239336) (lf 12685107357) (lf 12685107357)) (node (lf 9298154428528259072156) (lf 1125977980355690510) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3424537) (lf 1062958370958917682) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 963869287243235380) (lf 270353) (lf 270353)) (node (lf 13691822274) (lf 1056794) (lf 13691822274) (lf 13691822274)) (node (lf 1941613) (lf 891795194289356822) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 135255903092846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 5756068777307456864272) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 882780298319118344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 205616661053494) (lf 891820483057057818) (lf 205616661053494) (lf 205616661053494))) (node (node (lf 82208726765350394861289480) (lf 981874339165716504) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639465) (lf 9150422815860589019164) (lf 3825639465) (lf 3825639465)) (node (lf 5973385241) (lf 882782497342373900) (lf 5973385241) (lf 5973385241)) (node (lf 16846348479) (lf 1108013059601661988) (lf 16846348479) (lf 16846348479))) (node (node (lf 12416393353) (lf 783718705078321192) (lf 12416393353) (lf 12416393353)) (node (lf 12819325111) (lf 9298140900131284402234) (lf 12819325111) (lf 12819325111)) (node (lf 14966972575) (lf 1071934784022036494) (lf 14966972575) (lf 14966972575)) (node (lf 3490079) (lf 7748524331441874059332) (lf 3490079) (lf 3490079))) (node (node (lf 161631833489447) (lf 1135007172595253302) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259970569) (lf 1056818) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063399415980) (lf 1071939182068547606) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440973))) (node (node (node (lf 15944059559941) (lf 95668450910254) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879686289) (lf 7822131135164449013776) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319301) (lf 134149546344456) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554793) (lf 1126015363751493658) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7674638256168252850312) (lf 107212853280796) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9150418326558640242840) (lf 7527046288075924013086) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626341195803) (lf 9224263826554996965388) (lf 67626341195803) (lf 67626341195803)) (node (lf 3187075) (lf 1107993268392067110) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 837764099630121004) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 639588115115261964) (lf 499761) (lf 499761)) (node (lf 1827025) (lf 7748524301755060109326) (lf 1827025) (lf 1827025)) (node (lf 3424553) (lf 9003083072441500418116) (lf 3424553) (lf 3424553))) (node (node (lf 101166882300040) (lf 112163272884296) (lf 101166882300040) (lf 101166882300040)) (node (lf 1062970472298815684) (lf 5534662808028219293704) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080995317913600174) (lf 9224254824853300346902) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3359063))) (node (node (node (lf 918820095555379338) (lf 783715955024183312) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11363716799950966136882) (lf 8043618169236979400728) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 47834326425623) (lf 78074720927756) (lf 47834326425623) (lf 47834326425623)) (node (lf 207816020156474) (lf 129749620146212) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 116560313417874) (lf 756691603313459230) (lf 116560313417874) (lf 116560313417874)) (node (lf 137451705696443) (lf 8043618172535514284062) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820749) (lf 675618011176157198) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 1126015363751493670) (lf 3244303) (lf 3244303))) (node (node (lf 52228882882575) (lf 927837191689322542) (lf 52228882882575) (lf 52228882882575)) (node (lf 1450145) (lf 1107974028549603342) (lf 1450145) (lf 1450145)) (node (lf 1908841) (lf 9224416950041839468558) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 9224434995226674561094) (lf 3227955) (lf 3227955))) (node (node (lf 7315267629) (lf 981896879892283468) (lf 7315267629) (lf 7315267629)) (node (lf 1071978771065200838) (lf 7231799291609604079624) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 132506789224625) (lf 8707809041183276679190) (lf 132506789224625) (lf 132506789224625)) (lf 3162467)))) (node (node (node (node (lf 872488965) (lf 3277173) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 1080981571400237142) (lf 7449468967) (lf 7449468967)) (node (lf 16174948557) (lf 1107960283042971656) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 129749620146202) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113811198713999) (lf 878296495538143256) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802505322647) (lf 6862972507520915324956) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 891789696731217932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 1107994367903711268) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 963870386017198226) (lf 954870333990141982) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091061) (lf 918828887084433452) (lf 16980091061) (lf 16980091061)) (node (lf 6376087583) (lf 891790796242845710) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 15838576690) (lf 3244315) (lf 3244315))) (node (node (lf 1319057) (lf 1135006073083625524) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 1318948) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792233005) (lf 1062931982679572502) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 9003083092232709718120) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11275468937) (lf 3244411) (lf 11275468937) (lf 11275468937)) (node (lf 7583703087) (lf 6862873421732043227152) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 1062924286098292744) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 1126007667169984538) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907429036952849055752) (lf 734173611149213724) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639529) (lf 8043708243428550230044) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 1125976880844259340) (lf 14564384981) (lf 14564384981)) (node (lf 16577847519) (lf 409638) (lf 16577847519) (lf 16577847519))) (node (node (lf 32437673631771) (lf 92369916067880) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292335) (lf 88520216551438) (lf 12819292335) (lf 12819292335)) (node (lf 778273) (lf 9529868302) (lf 778273) (lf 778273)) (node (lf 3227941) (lf 9224263857341322543172) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174565) (lf 927843788759089210) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 1126008766681628705) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 891795194289471510) (lf 1957999) (lf 1957999)) (lf 3440975))) (node (node (node (lf 42334217707533) (lf 117658683621443) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686353) (lf 8043618164838932889616) (lf 16174686353) (lf 16174686353)) (node (lf 14564368581) (lf 9224317867551502254088) (lf 14564368581) (lf 14564368581)) (node (lf 136905775456441) (lf 1126029657402867738) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 954852741669879836) (lf 14161207443) (lf 14161207443)) (node (lf 67624059232283) (lf 6862972508620426952734) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139091) (lf 134149814779916) (lf 138003542139091) (lf 138003542139091)) (node (lf 3252619) (lf 1071965570347876390) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020239958028) (lf 927848737165393964) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 401441) (lf 10805673996) (lf 401441) (lf 401441)) (node (lf 1810593) (lf 9224263827654508593166) (lf 1810593) (lf 1810593)) (node (lf 3162411) (lf 127556637229126) (lf 3162411) (lf 3162411))) (node (node (lf 1044936280432255112) (lf 117658683621448) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1062970472097415308) (lf 639585917232857096) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 111225898279995991999184944) (lf 8707754997987748134934) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3539287))) (node (node (node (lf 1171471) (lf 89619861930000) (lf 1171471) (lf 1171471)) (node (lf 134153036562613) (lf 6641539521041959993372) (lf 134153036562613) (lf 134153036562613)) (node (lf 103367511432038939215151126) (lf 9002650696090946486284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 409636) (lf 16980599027) (lf 16980599027))) (node (node (lf 47830836387863) (lf 878296495940796446) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 963857187447832606) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 7305586271203111387150) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 1071986461069115430) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550765582) (lf 963877534318641198) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 581699) (lf 10066599958) (lf 581699) (lf 581699)) (node (lf 66527500509225) (lf 82465788215318) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391797) (lf 134154512400466) (lf 3391797) (lf 3391797))) (node (node (lf 7315365933) (lf 954876383787122766) (lf 7315365933) (lf 7315365933)) (node (lf 8781650092566125265038) (lf 8559964864919107715080) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1085498367650955440) (lf 9003083047152732979222) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3309923)))) (node (node (node (node (lf 4630618117) (lf 3277175) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 1080983768276009050) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 891787497707978760) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 137447141064730) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783713206245908618) (lf 819744752580083736) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135252279746710) (lf 8043600157037493141532) (lf 135252279746710) (lf 135252279746710)) (node (lf 9076798001593970114710) (lf 1071933684510392332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 15972810788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330428900450345598984) (lf 981891931754414110) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9298010295745849426076) (lf 963870381587365942) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14967070935) (lf 1071934784022020110) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 16778215474) (lf 3391773) (lf 3391773))) (node (node (lf 29140078338053) (lf 918834390481076278) (lf 29140078338053) (lf 29140078338053)) (node (lf 13826056386) (lf 108856349081633) (lf 13826056386) (lf 13826056386)) (node (lf 139104127639757) (lf 1125982378402283542) (lf 139104127639757) (lf 139104127639757)) (lf 3227975))) (node (node (node (lf 1812045835) (lf 3391869) (lf 1812045835) (lf 1812045835)) (node (lf 3288670225) (lf 8043483056850111528976) (lf 3288670225) (lf 3288670225)) (node (lf 12544200349672429731908) (lf 8560172030501967134728) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1117028513516011702) (lf 15570108442) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 97316511015049) (lf 774708756574732316) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639129) (lf 9298140883638609985564) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 8781532961585907662860) (lf 14564368537) (lf 14564368537)) (node (lf 137455464202430) (lf 130849266090022) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 32437673615371) (lf 963862690173468712) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564847) (lf 725162012505718792) (lf 1564847) (lf 1564847)) (node (lf 729169) (lf 7305793436785970806798) (lf 729169) (lf 729169)) (node (lf 3162407) (lf 130855037943876) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174537) (lf 981886979388497978) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114897932) (lf 15972810785) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194347) (lf 1098960780235522070) (lf 16175194347) (lf 16175194347)) (lf 3195219))) (node (node (node (lf 112709673787531) (lf 878285499884830736) (lf 112709673787531) (lf 112709673787531)) (node (lf 168229171789875) (lf 6198817661073102192664) (lf 168229171789875) (lf 168229171789875)) (node (lf 16443482325) (lf 9076842994153359736840) (lf 16443482325) (lf 16443482325)) (node (lf 136905641107641) (lf 1126034055449444378) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12147990675) (lf 981874339434151964) (lf 12147990675) (lf 12147990675)) (node (lf 67624193450011) (lf 819741998432305182) (lf 67624193450011) (lf 67624193450011)) (node (lf 137453853442267) (lf 8707809035685718540300) (lf 137453853442267) (lf 137453853442267)) (node (lf 3318163) (lf 14093533222) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224588) (lf 1080958479508570156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 78073982828558) (lf 1564857) (lf 1564857)) (node (lf 999920078052524192) (lf 130851414065166) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3309867) (lf 135253218738246) (lf 3309867) (lf 3309867))) (node (node (lf 3959808011) (lf 136347495497795) (lf 3959808011) (lf 3959808011)) (node (lf 100949364644900102929432590) (lf 8559928836122088685576) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107241) (lf 115458787917846) (lf 132507192107241) (lf 132507192107241)) (lf 3318163))) (node (node (node (lf 43433863553039) (lf 963859940119330832) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508519) (lf 7600770212876601507868) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 8707538819708075819020) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067163867) (lf 137447141163044) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1252047977422454807) (lf 878300893987373086) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074925) (lf 8043744273325080887326) (lf 4094074925) (lf 4094074925)) (node (lf 16980353243) (lf 9076473702282449567758) (lf 16980353243) (lf 16980353243)) (node (lf 3522833) (lf 945863679390810162) (lf 3522833) (lf 3522833))) (node (node (lf 999887088878010510) (lf 1135002774548742190) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1728707) (lf 1098966829831716886) (lf 1728707) (lf 1728707)) (node (lf 16644964585) (lf 945838390623027222) (lf 16644964585) (lf 16644964585)) (node (lf 3391803) (lf 130857453863016) (lf 3391803) (lf 3391803))) (node (node (lf 130304007577741) (lf 1080977171206242382) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 891787497707880456) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 2550431770) (lf 16443662547) (lf 16443662547)) (lf 3244397))))) (node (node (node (node (node (lf 141841429250052) (lf 3375473) (lf 141841429250052) (lf 141841429250052)) (node (lf 129754989961356) (lf 963886881576763476) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436448785) (lf 74770146426888) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867093) (lf 129749620129818) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9961593105863934074890) (lf 1134996725959720976) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424633258023) (lf 9150296715071022415900) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976631447) (lf 945832893064888332) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732084845) (lf 1071964470836232228) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 100615985504407) (lf 89620801454110) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 981877083783888936) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 945833992576516110) (lf 16980353229) (lf 16980353229)) (node (lf 3326231) (lf 13288128562) (lf 3326231) (lf 3326231))) (node (node (lf 270367) (lf 927840490224205876) (lf 270367) (lf 270367)) (node (lf 11953832472922519257092) (lf 108860308766746) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040960235) (lf 1125982378402201622) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 135255768875116) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (node (lf 1071961176731410574) (lf 1117024657037197379) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 120410953392339) (lf 1098953083654029320) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 134148203626522) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 927831143637172248) (lf 1187857) (lf 1187857)) (node (lf 3825655849) (lf 7896044218846057807900) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 1044912086343532556) (lf 5973401625) (lf 5973401625)) (node (lf 1139544861982818492) (lf 1126015363751493668) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12416393367) (lf 1134993975838007326) (lf 12416393367) (lf 12416393367)) (node (lf 4228309039) (lf 8043744288718243676218) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 9529769998) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 1108019656671526962) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 981884785264377910) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 137449758998566) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057627309) (lf 945838390623125526) (lf 132507057627309) (lf 132507057627309)) (lf 3490121))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 6862900443329807499280) (lf 11879702673) (lf 11879702673)) (node (lf 121510330785989) (lf 127552476479496) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445950812216) (lf 16778215450) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 114910844559497) (lf 837755297094647836) (lf 114910844559497) (lf 114910844559497)) (node (lf 12416524441) (lf 6641602572536254922782) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978075) (lf 8560181039900245147660) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056889) (lf 1044942872669356070) (lf 1056889) (lf 1056889))) (node (node (lf 10404369013426501156891) (lf 783720904101576748) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 516129) (lf 1071945231127920648) (lf 516129) (lf 516129)) (node (lf 106390194915959185433296928) (lf 9076680867865308987406) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326247) (lf 9076743947946906239044) (lf 3326247) (lf 3326247))) (node (node (lf 89464347826477860678565896) (lf 1135009371618508858) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 121509793800333) (lf 7231754255613330292744) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943823) (lf 7748515298953851863062) (lf 16040943823) (lf 16040943823)) (lf 3375445))) (node (node (node (lf 112711552868493) (lf 756694357259911184) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 8043492068447412797464) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 639588115450806284) (lf 48934106587159) (lf 48934106587159)) (node (lf 1121530463204868280) (lf 311332) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 98966516727954) (lf 1134996726765027356) (lf 98966516727954) (lf 98966516727954)) (node (lf 94905178124558541550665754) (lf 7600896314765679738910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 9076861010750892507148) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 16509747238) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870927) (lf 837765199141748782) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548449) (lf 9529729038) (lf 1548449) (lf 1548449)) (node (lf 1990819) (lf 8781695092272004923406) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 9003056051943247773766) (lf 3506479) (lf 3506479))) (node (node (lf 163831125229578) (lf 954875282128011340) (lf 163831125229578) (lf 163831125229578)) (node (lf 122609439662223) (lf 675614713312362504) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507191877809) (lf 135249997512726) (lf 132507191877809) (lf 132507191877809)) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 3288719375) (lf 1135023665269669972) (lf 3288719375) (lf 3288719375)) (node (lf 14027448525) (lf 945830694041714696) (lf 14027448525) (lf 14027448525)) (node (lf 1675405039931916340) (lf 108856349081626) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 113809185431691) (lf 878288798956634136) (lf 113809185431691) (lf 113809185431691)) (node (lf 93696104730989123407855638) (lf 6862963500321660567580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 76968364376076) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672658419804) (lf 1044943972181000228) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118209782210711) (lf 927831144039825438) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091067) (lf 8043735271623384268840) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 78067876003854) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 1126008766681628722) (lf 3473689) (lf 3473689))) (node (node (lf 1319071) (lf 981883685752750132) (lf 1319071) (lf 1319071)) (node (lf 14228693186) (lf 3355738145) (lf 14228693186) (lf 14228693186)) (node (lf 68727060930637) (lf 10066624534) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 137454926381166) (lf 3178821) (lf 3178821)))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719405) (lf 5829855753602429288464) (lf 3288719405) (lf 3288719405)) (node (lf 8929188018558074372242) (lf 891787497708077064) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 13153894426) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907356971112272592904) (lf 1080953530968047640) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639449) (lf 9297996768450533867548) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 9395650572) (lf 8120901705) (lf 8120901705)) (node (lf 16846282975) (lf 1071986461069115428) (lf 16846282975) (lf 16846282975))) (node (node (lf 14563877001) (lf 810740302842593320) (lf 14563877001) (lf 14563877001)) (node (lf 12819325103) (lf 1080976068271767624) (lf 12819325103) (lf 12819325103)) (node (lf 1826975) (lf 1098956382188912654) (lf 1826975) (lf 1826975)) (node (lf 3522847) (lf 8560181070686570725444) (lf 3522847) (lf 3522847))) (node (node (lf 161631833538599) (lf 1135014320695902262) (lf 161631833538599) (lf 161631833538599)) (node (lf 99135754527527676485877768) (lf 115454224252961) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080994218401956012) (lf 1098960780235423766) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3457357))) (node (node (node (lf 24740152582149) (lf 98966985793588) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174686381) (lf 8043492064049366286352) (lf 16174686381) (lf 16174686381)) (node (lf 14295916741) (lf 135249057988616) (lf 14295916741) (lf 14295916741)) (node (lf 136905775554777) (lf 1071984262045827098) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7674638256168252833928) (lf 918823944650850332) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1531963) (lf 7822194193255813709854) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 115458116829196) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195139) (lf 13288128550) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 94568939323436) (lf 33537051025421) (lf 33537051025421)) (node (lf 499745) (lf 675616912134291468) (lf 499745) (lf 499745)) (node (lf 1826977) (lf 8560181040999756775438) (lf 1826977) (lf 1826977)) (node (lf 3457321) (lf 9076870048736472842308) (lf 3457321) (lf 3457321))) (node (node (lf 127555698294953) (lf 113260637044808) (lf 127555698294953) (lf 127555698294953)) (node (lf 990906280989720716) (lf 639585915622244360) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 108861718052886) (lf 1974385) (lf 1974385)) (lf 3408215))) (node (node (node (lf 918828891648401546) (lf 810737552788455440) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11363716799950966136868) (lf 6198817663272125448220) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003799) (lf 8559928838321111941132) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702428837122097210) (lf 130849265991716) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 116560313417880) (lf 878294296917508126) (lf 116560313417880) (lf 116560313417880)) (node (lf 16778756283) (lf 8855274911780210950174) (lf 16778756283) (lf 16778756283)) (node (lf 8389369941) (lf 675618011981463566) (lf 8389369941) (lf 8389369941)) (node (lf 3260687) (lf 1062977062656868390) (lf 3260687) (lf 3260687))) (node (node (lf 86440483642843358226989070) (lf 927848737299611694) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 855787295642878112) (lf 1125988427059118094) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 66528037642313) (lf 8781713106670514438158) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 127557442535506) (lf 3277107) (lf 3277107))) (node (node (lf 4094009381) (lf 1080976071694614604) (lf 4094009381) (lf 4094009381)) (node (lf 999913480378695822) (lf 7305586267904576503816) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1085498367919587536) (lf 8781596017478249103382) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3195235)))) (node (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 7449600047) (lf 1117010366271782998) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1125974681820889096) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028053) (lf 130849265991706) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 96217938911371) (lf 783715955561054232) (lf 96217938911371) (lf 96217938911371)) (node (lf 104465954168982) (lf 8043564128240474112028) (lf 104465954168982) (lf 104465954168982)) (node (lf 9076798002144061571222) (lf 9395535884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792886373586534460) (lf 1126008766681628708) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 963870386419859607) (lf 963859941058854942) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12684992669) (lf 8043618181331607306286) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 9529753614) (lf 6376054863) (lf 6376054863)) (node (lf 3277083) (lf 15972810802) (lf 3277083) (lf 3277083))) (node (node (lf 29140078370853) (lf 837769597188259894) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762355195970) (lf 127550328438817) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1639378441399271468) (lf 1071939182068531222) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342661) (lf 9224444021117626990696) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11275534473) (lf 3277179) (lf 11275534473) (lf 11275534473)) (node (lf 3288703017) (lf 5829873768000938803216) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369477) (lf 1071931485487251464) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775308983) (lf 13288128538) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 79724190736521) (lf 711654507528044572) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639513) (lf 8043744272225569259548) (lf 8120639513) (lf 8120639513)) (node (lf 16711885015) (lf 107761535320076) (lf 16711885015) (lf 16711885015)) (node (lf 16577847487) (lf 115454224252966) (lf 16577847487) (lf 16577847487))) (node (node (lf 50029859676187) (lf 918826693899681832) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292319) (lf 134151224172660) (lf 12819292319) (lf 12819292319)) (node (lf 761945) (lf 1044913185855258638) (lf 761945) (lf 761945)) (node (lf 3260709) (lf 115461874925636) (lf 3260709) (lf 3260709))) (node (node (lf 22542605918217) (lf 954865386523361338) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 1126008767151816774) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856700463) (lf 10066739222) (lf 62129856700463) (lf 62129856700463)) (lf 3457359))) (node (node (node (lf 42333143932933) (lf 131952334995523) (lf 42333143932933) (lf 42333143932933)) (node (lf 8855234388183685070992) (lf 5829873772398985314328) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443449557) (lf 8707908112678497615880) (lf 16443449557) (lf 16443449557)) (node (lf 136905775325369) (lf 1099009158747635738) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537345171) (lf 954870333855924252) (lf 10537345171) (lf 10537345171)) (node (lf 4228341811) (lf 8043564129339985739806) (lf 4228341811) (lf 4228341811)) (node (lf 138003676356819) (lf 135249326424076) (lf 138003676356819) (lf 138003676356819)) (node (lf 3260675) (lf 1098987168514752550) (lf 3260675) (lf 3260675))) (node (node (lf 12684861581) (lf 954857689941966892) (lf 12684861581) (lf 12684861581)) (node (lf 1056817) (lf 1098966829160628236) (lf 1056817) (lf 1056817)) (node (lf 1777873) (lf 115458251046926) (lf 1777873) (lf 1777873)) (node (lf 3195179) (lf 129755660517446) (lf 3195179) (lf 3195179))) (node (node (lf 3959808045) (lf 119857706909768) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 7231763262812585050120) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991998988336) (lf 9002902903167637831702) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3359067))) (node (node (node (lf 17043571204107) (lf 918823943845543952) (lf 17043571204107) (lf 17043571204107)) (node (lf 1499191) (lf 6862900449926877265948) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 9076437672385918910476) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 127550328553508) (lf 16980599019) (lf 16980599019))) (node (node (lf 47832447000599) (lf 783715955963707422) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 981871586225750046) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 82472901722126) (lf 8389369885) (lf 8389369885)) (node (lf 3440913) (lf 1108016358136594470) (lf 3440913) (lf 3440913))) (node (node (lf 105014031999119) (lf 981880387217866798) (lf 105014031999119) (lf 105014031999119)) (node (lf 680003) (lf 1044923634303172630) (lf 680003) (lf 680003)) (node (lf 1621357445551554600) (lf 82465922433046) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424565) (lf 135254024044626) (lf 3424565) (lf 3424565))) (node (node (lf 7315234829) (lf 963883580894396494) (lf 7315234829) (lf 7315234829)) (node (lf 1071978770998018190) (lf 9002686722688942260232) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1085497268139327664) (lf 9076870023447705403414) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3342691)))) (node (node (node (node (lf 4630814725) (lf 3309943) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 1117012565295038554) (lf 131403519221903) (lf 131403519221903)) (node (lf 50033618231379) (lf 9127116808) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 107756703334426) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 927828394321764490) (lf 837759151089598488) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1107989974287310998) (lf 837755297430192156) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1777753) (lf 1107962482066227212) (lf 1777753) (lf 1777753)) (node (lf 139105067180221) (lf 16375513124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330573028833030774806) (lf 1080953531370700830) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564735) (lf 981886979388538938) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 1107963581577854990) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 1108000964973576242) (lf 3440925) (lf 3440925))) (node (node (lf 1315079681447624741) (lf 927841589735833654) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14362927298) (lf 311329) (lf 14362927298) (lf 14362927298)) (node (lf 139104127639725) (lf 82466727837718) (lf 139104127639725) (lf 139104127639725)) (lf 3293511))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 7583703081) (lf 6198817656675055681552) (lf 7583703081) (lf 7583703081)) (node (lf 12544308438262711230546) (lf 8781532959386884407304) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2039929) (lf 15838576666) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059465) (lf 783715955829489692) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 6346436652957855711262) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 9002893890470824935436) (lf 16711884953) (lf 16711884953)) (node (lf 137455464071358) (lf 134148203626534) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 50029859659787) (lf 981877088682983464) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564831) (lf 74769341095944) (lf 1564831) (lf 1564831)) (node (lf 1056857) (lf 107761669537806) (lf 1056857) (lf 1056857)) (node (lf 3211559) (lf 134153572876356) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 981891933633462330) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 1108013059601661985) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090831) (lf 1107967979624480790) (lf 132507192090831) (lf 132507192090831)) (lf 3227987))) (node (node (node (lf 95118293049483) (lf 734172510832263184) (lf 95118293049483) (lf 95118293049483)) (node (lf 168229171806259) (lf 6346391613663047041048) (lf 168229171806259) (lf 168229171806259)) (node (lf 16443416773) (lf 9224416946743304585224) (lf 16443416773) (lf 16443416773)) (node (lf 136904835801273) (lf 1126035154961088538) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12147990681) (lf 981870486714081308) (lf 12147990681) (lf 12147990681)) (node (lf 3959840795) (lf 7896026205547059920926) (lf 3959840795) (lf 3959840795)) (node (lf 137453719216338) (lf 8707908114877520871436) (lf 137453719216338) (lf 137453719216338)) (node (lf 3326211) (lf 15570108454) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 1116987276527599660) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 78067741761550) (lf 1564849) (lf 1564849)) (node (lf 2900034) (lf 134149948997646) (lf 2900034) (lf 2900034)) (node (lf 3326251) (lf 137452242026566) (lf 3326251) (lf 3326251))) (node (node (lf 1342104577880981514) (lf 138549404860488) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 131405666967751) (lf 8707502788712033533960) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107217) (lf 127553416003606) (lf 132507192107217) (lf 132507192107217)) (lf 3375457))) (node (node (node (lf 43432789794827) (lf 963877532305375248) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638307680295) (lf 7822131141761518780444) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804250415303) (lf 76968230076428) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 891820483057057828) (lf 16846250203) (lf 16846250203))) (node (node (lf 1252047979033067543) (lf 819744752982736926) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094074909) (lf 8855419026968287068190) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 78067741704206) (lf 14832853149) (lf 14832853149)) (node (lf 3211543) (lf 1044942872669356082) (lf 3211543) (lf 3211543))) (node (node (lf 999903581619609750) (lf 819754099167117364) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 46734412161093) (lf 1125988427595989014) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355549880488) (lf 1062931982679490582) (lf 136355549880488) (lf 136355549880488)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935))) (node (node (lf 130304812884109) (lf 1117005968225271886) (lf 130304812884109) (lf 130304812884109)) (node (lf 7583965263) (lf 9127018504) (lf 7583965263) (lf 7583965263)) (node (lf 16846348531) (lf 3355738138) (lf 16846348531) (lf 16846348531)) (lf 3211631))))) (node (node (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 1062952877965025420) (lf 981901277938794580) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 7583965257) (lf 882780298319003656) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867061) (lf 134148203511834) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9961593105864873598986) (lf 734172511369134104) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65424633258007) (lf 9297870667660967264284) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116164807) (lf 1062926485121351692) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 1126007667169984548) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 118208171548823) (lf 107212987498526) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 1116985074618269736) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 1044913185855062030) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 945864778902454322) (lf 3375385) (lf 3375385))) (node (node (lf 270365) (lf 927848737702264884) (lf 270365) (lf 270365)) (node (lf 11953868501719538221060) (lf 270362) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16846266603) (lf 82465922514966) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 137454792163436) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 1071961176731410574) (lf 1135039058432458864) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 133605092925651) (lf 1107960283042988040) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440148023) (lf 135247849472026) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9346855575561) (lf 927848735823216664) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655833) (lf 8043618171436002656284) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 1062926485121449996) (lf 5973385289) (lf 5973385289)) (node (lf 16846348527) (lf 1062977062656868388) (lf 16846348527) (lf 16846348527))) (node (node (lf 14563877015) (lf 1135014319085289502) (lf 14563877015) (lf 14563877015)) (node (lf 4228309023) (lf 8855419042361449857082) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 1044913185855160334) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 1126034055449444402) (lf 3440927) (lf 3440927))) (node (node (lf 1324087980348211239) (lf 1080963977066709046) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 108856349179937) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 1044917583901671446) (lf 139104127393965) (lf 139104127393965)) (lf 3539273))) (node (node (node (lf 9530605707) (lf 3383707) (lf 9530605707) (lf 9530605707)) (node (lf 16174686383) (lf 711647910793822224) (lf 16174686383) (lf 16174686383)) (node (lf 134705007206611) (lf 129751499767816) (lf 134705007206611) (lf 134705007206611)) (node (lf 113643749955258445145505848) (lf 1062964968028782618) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6493974569610265067656) (lf 878304192388087836) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711622825) (lf 6862963501421172195358) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195859) (lf 8707754992490189996044) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056881) (lf 1071964470836232230) (lf 1056881) (lf 1056881))) (node (node (lf 10404369013426366930954) (lf 810742501865848876) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1056831) (lf 1098966828892192776) (lf 1056831) (lf 1056831)) (node (lf 1827037) (lf 9224254820455253835790) (lf 1827037) (lf 1827037)) (node (lf 3375401) (lf 9224416979728653418564) (lf 3375401) (lf 3375401))) (node (node (lf 128104984289417) (lf 1135014320964337722) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 8559919828922833928200) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 8781532967083465801750) (lf 16040943791) (lf 16040943791)) (lf 3391829))) (node (node (node (lf 112711552966797) (lf 756683906732064784) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363464596172608782372) (lf 7822176175558769311768) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232641470487) (lf 639588116256112652) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056315) (lf 115454224154660) (lf 2056315) (lf 2056315))) (node (node (lf 116558702772370) (lf 1135014318951071772) (lf 116558702772370) (lf 116558702772370)) (node (lf 12752224443) (lf 7822257243650597011486) (lf 12752224443) (lf 12752224443)) (node (lf 8389369947) (lf 9224434963340837355532) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 16778215462) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915343) (lf 95668450951214) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 1062938032275816462) (lf 1515697) (lf 1515697)) (node (lf 1597603) (lf 9003056021156922195982) (lf 1597603) (lf 1597603)) (node (lf 3162419) (lf 9076843028238220197958) (lf 3162419) (lf 3162419))) (node (node (lf 1417261) (lf 963882481382768716) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 675614713446580232) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057856721) (lf 137449020801046) (lf 132507057856721) (lf 132507057856721)) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 981902377450422358) (lf 4228243495) (lf 4228243495)) (node (lf 16174948559) (lf 1044909887320260616) (lf 16174948559) (lf 16174948559)) (node (lf 1675407238955171892) (lf 311322) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 96217938927759) (lf 756694357796782104) (lf 96217938927759) (lf 96217938927759)) (node (lf 93696104730989123407757334) (lf 8043555121041219354652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 76969169682444) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419772) (lf 1062958370958917668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 819742003801809042) (lf 954852741804097566) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058221) (lf 783720897994670124) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 78068681310222) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 14093533234) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 1080962877555081268) (lf 1319069) (lf 1319069)) (node (lf 116561924366530) (lf 107756703219745) (lf 116561924366530) (lf 116561924366530)) (node (lf 68727060930605) (lf 945838390623109142) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195205) (lf 135256305746036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 92369178460297) (lf 3187075) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288719401) (lf 6346364587667236257808) (lf 3288719401) (lf 3288719401)) (node (lf 8929206032956583854226) (lf 9127215112) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775538359) (lf 945863679390810138) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 82209907429036952849072140) (lf 1116982327987077144) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639541) (lf 981870486714122268) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 1062926485121548300) (lf 5973286937) (lf 5973286937)) (node (lf 16846282943) (lf 107756703334438) (lf 16846282943) (lf 16846282943))) (node (node (lf 7969822190145161576584) (lf 819747502097350696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 1135019264605519944) (lf 12819325087) (lf 12819325087)) (node (lf 778333) (lf 882783596854001678) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 9002902928456405270596) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 102265520717882) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 137447141163041) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1135037413930401964) (lf 1107967979624382486) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3490125))) (node (node (node (lf 24740957921293) (lf 100066497421366) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879653521) (lf 8855148803294062952464) (lf 11879653521) (lf 11879653521)) (node (lf 16443416787) (lf 8560235080896750436360) (lf 16443416787) (lf 16443416787)) (node (lf 136905775554745) (lf 1071986461069115418) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237139) (lf 927831143905607708) (lf 1237139) (lf 1237139)) (node (lf 4094124083) (lf 8043555122140730982430) (lf 4094124083) (lf 4094124083)) (node (lf 12765570287955625000986) (lf 127552744914956) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3219847) (lf 945864778902454310) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020239958042) (lf 918828892922937388) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 466993) (lf 88520081571852) (lf 466993) (lf 466993)) (node (lf 1810649) (lf 8781541969884674048014) (lf 1810649) (lf 1810649)) (node (lf 3506473) (lf 9224444001326417690692) (lf 3506473) (lf 3506473))) (node (node (lf 127555161366664) (lf 113262784528456) (lf 127555161366664) (lf 127555161366664)) (node (lf 1062963875027648652) (lf 639585916293333000) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856946281) (lf 7748524306153106620438) (lf 62129856946281) (lf 62129856946281)) (lf 3424599))) (node (node (node (lf 918828892453707914) (lf 819744752043212816) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16443187381) (lf 6346391615862070296604) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 8707502790911056789516) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702428837122097210) (lf 135247849373732) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1237015) (lf 1237015)) (node (lf 16778772667) (lf 9150422816960100646942) (lf 16778772667) (lf 16778772667)) (node (lf 6241820701) (lf 675618012786769934) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 1071984262045827110) (lf 3293455) (lf 3293455))) (node (node (lf 86441664369572614550798358) (lf 954858789453594670) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1597507) (lf 82465788272662) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 9224434964440348983310) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 129756465823826) (lf 3309875) (lf 3309875))) (node (node (lf 3020201997) (lf 1117004868713644108) (lf 3020201997) (lf 3020201997)) (node (lf 1071971074416623758) (lf 82472499068936) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1085498367919587504) (lf 9076743922658138800150) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3228003)))) (node (node (node (node (lf 4630585349) (lf 3211639) (lf 4630585349) (lf 4630585349)) (node (lf 7449468943) (lf 1135024764781297750) (lf 7449468943) (lf 7449468943)) (node (lf 16174948497) (lf 74770146443272) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 134148203528218) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113810124955787) (lf 878297595049787416) (lf 113810124955787) (lf 113810124955787)) (node (lf 135252682408119) (lf 8043591149838238384156) (lf 135252682408119) (lf 135252682408119)) (node (lf 9076770979996205891734) (lf 1044912086343516172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067245805) (lf 14093533220) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 963870386419851410) (lf 963877533244899358) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091053) (lf 8043618184630142189620) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1044913185855143950) (lf 6376054815) (lf 6376054815)) (node (lf 3293467) (lf 16375513138) (lf 3293467) (lf 3293467))) (node (node (lf 24741763391493) (lf 837769590745808950) (lf 24741763391493) (lf 24741763391493)) (node (lf 1468220762757849154) (lf 134151224066084) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 132507057873101) (lf 1098960780235407382) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162439) (lf 9224471044914414518380) (lf 3162439) (lf 3162439)))) (node (node (node (lf 92369178460297) (lf 3342715) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288702993) (lf 6862891436130552741904) (lf 3288702993) (lf 3288702993)) (node (lf 51132995625029) (lf 1107960283043086344) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 1044943972181000218) (lf 16577880279) (lf 16577880279))) (node (node (lf 97316511015053) (lf 878288799225069596) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639157) (lf 8855419025868775440412) (lf 12416639157) (lf 12416639157)) (node (lf 14564384921) (lf 8560172032700990390284) (lf 14564384921) (lf 14564384921)) (node (lf 16577716415) (lf 127550328553510) (lf 16577716415) (lf 16577716415))) (node (node (lf 50029725442059) (lf 927833893154439208) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564855) (lf 137449759055994) (lf 1564855) (lf 1564855)) (node (lf 761937) (lf 1062927584633176078) (lf 761937) (lf 761937)) (node (lf 3309861) (lf 127556503011396) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241189) (lf 963872585778118714) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 14094180434) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648379043718479918) (lf 945838390623223830) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3539279))) (node (node (node (lf 42334217805837) (lf 136350381572163) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439284441139) (lf 6862891440528599253016) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206597) (lf 8781695088973470040072) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238745) (lf 1108016358136594458) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12147957907) (lf 963859940924637212) (lf 12147957907) (lf 12147957907)) (node (lf 4228341787) (lf 6862999530218191224862) (lf 4228341787) (lf 4228341787)) (node (lf 122060556427474) (lf 137448349712396) (lf 122060556427474) (lf 122060556427474)) (node (lf 3285391) (lf 1107994367903711270) (lf 3285391) (lf 3285391))) (node (node (lf 14832345229) (lf 963864889196724268) (lf 14832345229) (lf 14832345229)) (node (lf 96718788214909369626001440) (lf 675618011645919246) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 127552879132686) (lf 1777825) (lf 1777825)) (node (lf 3244331) (lf 130855172161606) (lf 3244331) (lf 3244331))) (node (node (lf 3154485259) (lf 131952334995528) (lf 3154485259) (lf 3154485259)) (node (lf 61028197523471) (lf 7305550239107557474312) (lf 61028197523471) (lf 61028197523471)) (node (lf 111225898279995991730552880) (lf 9076689879462610255894) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3391835))) (node (node (node (lf 25840603766799) (lf 927831143100301328) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796967) (lf 711654507863588892) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 7231799293808627335180) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 129749620244516) (lf 16980599003) (lf 16980599003))) (node (node (lf 47832447049751) (lf 810737553727979550) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124061) (lf 8043699237328807100446) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 7748308128972945932302) (lf 14832853205) (lf 14832853205)) (node (lf 3457297) (lf 891820483057057842) (lf 3457297) (lf 3457297))) (node (node (lf 122606218043535) (lf 1080959579020197934) (lf 122606218043535) (lf 122606218043535)) (node (lf 1614019) (lf 1062938032812687382) (lf 1614019) (lf 1614019)) (node (lf 1621361843598065704) (lf 82466727739414) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359031) (lf 137453047332946) (lf 3359031) (lf 3359031))) (node (node (lf 59926403915789) (lf 963883583041880142) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 9076473698983914684424) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 9224443976037650251798) (lf 16577896691) (lf 16577896691)) (lf 3211625)))) (node (node (node (node (lf 1122313) (lf 3342711) (lf 1122313) (lf 1122313)) (node (lf 104465417232526) (lf 1117012562409111619) (lf 104465417232526) (lf 104465417232526)) (node (lf 1522263958689046594) (lf 1044909887320277000) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1135043461982863540) (lf 108856349179930) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 927837190414786698) (lf 878304192119652376) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 135252682399894) (lf 7527109337371195686940) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973401685) (lf 1125976880844144652) (lf 5973401685) (lf 5973401685)) (node (lf 139104664527069) (lf 16509747236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 84628054252200188107210760) (lf 1116982328389730334) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 8043699252721969889338) (lf 4228341815) (lf 4228341815)) (node (lf 1827035) (lf 78068681326606) (lf 1827035) (lf 1827035)) (node (lf 3473693) (lf 1126015363751493682) (lf 3473693) (lf 3473693))) (node (node (lf 1315075283132653572) (lf 954863187500105782) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 117661570228418) (lf 1318950) (lf 117661570228418) (lf 117661570228418)) (node (lf 130307900154029) (lf 882787994900414486) (lf 130307900154029) (lf 130307900154029)) (lf 3342663))) (node (node (node (lf 1812062219) (lf 3441021) (lf 1812062219) (lf 1812062219)) (node (lf 7583703057) (lf 6346391609265000529936) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230532) (lf 9076680864566774104072) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440393833) (lf 15972810778) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 114910844559503) (lf 810737553593761820) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622761) (lf 6641584558137745408030) (lf 12416622761) (lf 12416622761)) (node (lf 1117012018962530456) (lf 9076680866765797359628) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 137454927200446) (lf 135247849472038) (lf 137454927200446) (lf 137454927200446))) (node (node (lf 50031738740763) (lf 1080956280485314600) (lf 50031738740763) (lf 50031738740763)) (node (lf 516157) (lf 74775448043528) (lf 516157) (lf 516157)) (node (lf 729121) (lf 8560172033800502018062) (lf 729121) (lf 729121)) (node (lf 3227943) (lf 135253084520516) (lf 3227943) (lf 3227943))) (node (node (lf 57727112224777) (lf 1080966176089964602) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 630578717038575624) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194319) (lf 1125982378402398230) (lf 16175194319) (lf 16175194319)) (lf 3277139))) (node (node (node (lf 112710479093899) (lf 734173610343907344) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 6420178589958019465240) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 9003083039456151584776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 3355754532) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14295474329) (lf 981891931620196380) (lf 14295474329) (lf 14295474329)) (node (lf 8254873651) (lf 8043600158137004769310) (lf 8254873651) (lf 8254873651)) (node (lf 137453853434066) (lf 9003056020057410568204) (lf 137453853434066) (lf 137453853434066)) (node (lf 3350935) (lf 15838576678) (lf 3350935) (lf 3350935))) (node (node (lf 17044242358287) (lf 1135001675037114412) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564833) (lf 78068681285646) (lf 1564833) (lf 1564833)) (node (lf 1990891) (lf 135249460641806) (lf 1990891) (lf 1990891)) (node (lf 3506477) (lf 8560235114981610897478) (lf 3506477) (lf 3506477))) (node (node (lf 163831125229612) (lf 138551552344136) (lf 163831125229612) (lf 163831125229612)) (node (lf 114912858267791) (lf 8781289765007005958152) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107185) (lf 129752439291926) (lf 132507192107185) (lf 132507192107185)) (lf 3408225))) (node (node (node (lf 43433863667727) (lf 981874338628845584) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680279) (lf 7895918118056491204636) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311441649815) (lf 76969169600524) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 13153894436) (lf 16846119099) (lf 16846119099))) (node (node (lf 10256777044239291973655) (lf 837759151492251678) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107765) (lf 9150566932148176764958) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 78067875921934) (lf 14832804045) (lf 14832804045)) (node (lf 3227927) (lf 1062957271447273522) (lf 3227927) (lf 3227927))) (node (node (lf 999903581619609742) (lf 837768497676632116) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 42336097181701) (lf 2416189466) (lf 42336097181701) (lf 42336097181701)) (node (lf 16108036264) (lf 1071939182068449302) (lf 16108036264) (lf 16108036264)) (node (lf 3375425) (lf 135255500439656) (lf 3375425) (lf 3375425))) (node (node (lf 103365905588364) (lf 1135020366734786638) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465169) (lf 1044909887320178696) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 108856349065242) (lf 16577880275) (lf 16577880275)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p34480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c4e5978b130b1e2cb2375c15f010e00147e486eaa1bf04841d68711a1be1c42885c027046e013c84746118c2215a2884c6c7047a15c42ec510784960322882c51f0d81440e2928490a20304ac07450ff882e094c06545d78d8e175a87ec2330ba943ee16186170cc143e61828692a1ef15e401950f586fa10041dd50f3830a0fe403f90b38a8a42cc0b950f1830e0bdc09c814ea1df1294079811c82a7062c02884f302a543b60c38301009e054a875c6c309da182c34a50e98bf60dec068844f085d1bde15a84b10a8a1bdc08e50e7805a026a872c20f202d1d163a281aaa11b062c15a84b1211a02c2871c73d03551fd63fa855ca1c30acc0e246fb8df6437e3c587a6a1bb203c37cc7e70df1436e11f840b015d42de27a90b721aa1a5286cc189056a12c408e90bd0c91435e27a83050d2a053c86ac8430e431f9c390472d8bee15a2373c6e70e59434e2b782b321a320542ec50cf85c6078a370c6e10f9210f2866c30509ea1a448418644a1970c14864c4f5218f061c0a9474d901a1d32856c1892159431611d908e8e17209c38547838f060d5a832d06506ad423e0c4908ea1871c2c41386f48eef211c3bb50c1830e04d4289904da09a054285fc2b50c8a048485ec82b0e1f1f9c38750bb8466176285cc109025d42de1828152a16b034421650878c0e421a372c6e503121c3c09050b38e4a1f72858c5450def1c2c41387e08dc71b8c37b50af900a1c964238724871f0ddc1c746cb8d961cba856c1210e36054a855c769102f20c440b50a985c23f32853cfe504b11e363c683868d971b2c3f546d58daa00123bac77504d5429609180cf0225428e2bd81cca0f3133483c455f8abe1872850c0e30c391dce30382ff04d619243b9883d1045427e1c4909da0fa068284dc6e70df53ed67da855ca07b061c81e509984da4124384509784fa405a3f5c7eb0ab9425683e819e8e371c6c41e870890171b8c405509390521e8e40687a2a1231e8441388088ea31b9c3a840d781ae0042847c0b3211b1bd4370870b0241422e7e18796a11308fc20585d8a10f0bfc34a5085860a13d432486952107208c41dc83d1075420630284a909da192421e87c7104541fe39d81aaa0fb1cdc3c9c7db0f251dd63ba8827107d41ee37387108f1b15743c6882f0fd541e616f8fe6a0ef108c3dfc0050f7e200436a50058e7a06b23a2c745200a0e5283ac2830d9d41ce2448398a0e314a42ad506f89fa056a836c5790cc941ae274850f20c541a612481ca952341a417c82f5152141a654683031559419e1ab864720cb20943c15063a09a054a0fcc2f503f11f962a287e5087d41861998243043d417e0c7830b20bb0cac1b6505b86660a52215c42b09ad41661b3835b043d415e2fc8568a0ab0c1c173505389ee13e41c747818f020d5a7d4c55d1f520782215c42b085a180426d438d86ee0e320bdc18d02f541461bc8010a09f1b9c3f448258dc22092826c5450e3620f43ef4267863e099a825c18f0a0e019c0ad47e58fbe1f1e41e87c68f5f1b943f2854483f313ac2c881f88ebf15241f641f983f20eec3af87e70f5d41160ea81428dfb20c437e426785e60a8c12b8357208a099a824c83d0ee5411e1368357208b1dcc41e8780a08705243de871390321c4a820c5870b5d40fe124830f03fd40f60a9826d0e3a40ee4138774a07317f42b45037861e09ca81ac2bf01c940ce187824906d905e60c68178a063161c2b4502f8e420d5c3728786a05b1414352502b85ba3aca814c32b05cd3fee7fd86fc8eb320043ac502786ee0042097c191025d1e6e810879aa0370c1480d5025810e408e39f902190321baa80fc0d1002140762c4856887330de41cc501b8d8613d41ab81530f02406641e871aa02f1b1c2eb881586ae202c40687848f971ef43e0c81910651ec642387ca8db7211c3d8460f8f82183c36d8814a02b1cf40d447ed8fda1572809c7410e032004380479d8fb61e72808c043201a3eda368c6d10009403e020821103c93eae7d58fb68e773f5c39d475d8246126236fc6df0eb940363ad900b800a1b6636d86d8a0131b7c3a250078e8a0e5c802c6df0f3d3ffe1ba8ffe8dd320c437446cf8d9e06b27efc2851fbe3f62801c79d0fb61d0a800c37508d23ffe1cb84231ffb1e647fdc8310f753fe61c486c98f1a1b2c36480048eaf00740d146d38eae067c36987329fef0dd421c8fe88e731b7c39c442186ea10823a9cfd70ea53fd67e187b89f7700147dd81a29fe71f6c3e04ff190021efa7f7c21303c13fb616e8fcc8e7b157439e88310fd93fae06780109fd3108436bc7bf0dae1fc27f3c375084609747f2c7c10fb61dba7f1c21903593f861428fcd8aba3f3412e46cf8e7a1b3c3b4825c9fbf06b47eecf9f0ed13f6e3b486cf0e7a06aa7ecc28504b91fc63f8855c8ecf1d9c7ebc82f0e5d036e06d80109fab3f447e9cfcd0ab93f46132825a9f9f157412d8fcd8fe23f2e400876c9f9320643684fc79f56078a7e2c045013d3f0e417878c9f830b7412e4fbf808a02d404f4fbd834200147ddc72f105e1b227dcc04500213ede02181e49f6b1fb47d9c8310f313ec62ae8fa903c93ebe40c87569f5b1fbc2ae4fab8aba3ea63ab8fa790321fba1e8c031016a0f427d2c2131f3a3e8e0d68fa18eaa3e7e418873c9f3b010c10981e49f37101c11e85710bad) (ReplayFast.packedGroup 6 0x47fe3778086a3fb2ba456c80f514c547ee227842ca3f3009c847468b8d161e228fbc2df1f9943be14390eea09b061c1808057209947d60b786e70a8947ce142882ea3e300741c451ef836e06a284ac01d2129475e8eb825a8e771cec0d451ed8b0a15a28f5c15f010d47a63b7825ca3cf08640d451e5807e402a3b9c2af0ee5478e41d8786a3c3422486e90daa00b084c80251df842606b28eec01d033d476e1c4879323b30dc42ae51d79fca10828eac63f0fda1f842bb51d38db206aa7d4c2131f51474637a870b02411b963728356a1eb07bc3fa873921e9473e06a8010a39b172436051cb857a198a8e4c15b062203a28e3c5030616056a8e2c4f709b5470e19982bb052d457616e915ca38314a41f54b7596ea0db28dfc2f90d2246f641d8780a3770a140d551b9865e0b9a8dbc28b035546d6143825ca2ef0dec2c49176a3670a1412c51b1849a17c28d7c63d0b0146b640d8740a357048c07451a98d16139c3c451a7824600c28d2c3a717fd45a62369168a347103c1cd51a18b96094c04f519f883e4676230839ca3371184315519985ba1db28cbc2851b114656244839ca3273f2c36a51918d020cdc882518f89c60e228c6c3130d49462e15e8660a3130f741cd5095a12a0e128c3c15501c90a7e3ac825a85370a7c1ad829aa30b0b747ec4fed9fda380a8c1c44b071946060688449085d45fe1428be8a2fb11341c6517b8afe15ec1638660a2f3134c26a855aa2ef18042b451758c0210c28b9c0b700d145c613786208d931b241c2516f8b12415a8b6c40f0be115d62e785748ddf1bbc3ad516b850e452a8b4c28b0201459e15a8788a2cb10341c55163802a402a8b0c28b0359457e37e8100a2bb0a143b6515b8e560d5a8acc21103593e8e7d181e0a2af1ed43ef51558fda15747d98ff3083e402c1c08394a2a73ed41ca5151871a0e2c25984ff0ab5453e2bf857b058e453625a8660a297099412c5149852e0aec088514788660e328a2c3790ad144c6898838ca28708440f05141874a0e5289fc0b5006544f61d4839497f70eac5fd50c1a182157289dc39522733ff420f51378e021b5289ac017201544ce805876f04b144c6219841ea25f202c2eb512d897a03a2895c6730ad144a6411883b0d210f161e2838ea24f097c12d512584be1882891c3a707294486234846d1b15442e18b86a4a14f429c20f50fd8bf21a6434050f984b21d9e3b381a28fff0b743ff50f58032067a879c37720ad43be3f690df902e18a286cc439083d435e1bb8568a1a70ca487950cd8246039a860cff3083d42fe2ea90bb90161f7a85bc1230069421e25790dea10b08f48695063830e418a835c18720d507e611c81f8a1031024885505b8d86433237bc1890ded40f60c390b6a0670bf481e47738d861dca80dc6c32109211e36290be907b13a486048318572416a413c18721ad206636190809027061c80d480d8d8e43f2400c6c521b11fee0c490ee8fef13ac87a47f38d8643e23f3c6c5210d1f6e36390ba8f4b0afc819478b85720a521c4c3710711192636286488c8f1b143234151830e05420a7c187029d02ae0c580aa815b062c056438786e20e1a1c2c3710709191636286448d1f1b0c347439586e60e52059c18b016502be0c580ae8ba71b1c2e945d18d8e17422ecc6c70bb104860c48120823b062408e411b8312046a08fc189023d1a4636186908d2b1b0c34a468d8d861a32349c6c30d25175636385d48e471e2c391477d8fce1e92395c7e70e5500163be80048ee31df43b847058efa1c1238bc7db0e2d1c0e3ed87028f6b20343da47ad901a1eb23b1c80d0ec51f3e41387ce8f93209c3e447a1904e1e823ebc83d0fad1ea641e87a88ef720f43bd47d5908e1f523f4c80110251c5640087148fc720643fd47e190621fda2aec7f30ab915163f485448fbf1f8c2a247dd8fc215123c3c7df0a891e163ee854486af1e1c1ab46dd8f0a0d5a002c6dd00091b363668004883f0dd420f442386ea108a884c3771f7105be0c2816e82e306140b8416d830a05b2058c18b01610e5e1b9839682e706140b95107880e442287fc193220d43ae17f90eaa1b7062c86d50f189d243c2844c6c7211142d61bd90b4a0a70ddc829506f831e41ba827c2bf20d1412e15f9036819b064c06640c78326031a065c193019503260c980c882b7063c0ad4181831a06020bec18d02f910b61bd842c9f371b1c7cd439d86f20e721cdc379073510be1bd842e88630dec218417f831a05fa7d3c19321fd0e2e1bb838a90670c54825474b904e1d2a3ffc25d0eb2078a3c4c3570a8a413c3c4477f8efe0d5a3f7c3570f161e223b6c25d03ca1d663ac876c873f0de41f3839e8ce315743f78819106619c21fac0b501350fbe2ae8fa70ffd08a61fa854b07dd088e111835d04511bae01f86ea8e8b0dcc3a24761908e1d8288fcfb30e6144761b98fb4a237109430e5025a04a06b288cc26503391bbe3ed86ee9f9300747e451178c7e18a23e8c7b5101a1f4240dc801103520d64008834a22b0dcc1cb8fb30ea93f2636581a2905f0dcc7e4472f905e1cbc0cf51139f3e1e3a36bc4cd0dad44460d686d9800a1b643a1510f8aba001436c87f28f330dcc1cb80050f3220c436646d78dae108a886c2831f99401e80681e48ffb20c43fe4fc9a00e06b2597c0431f8d2cb603c807b15a9)) (q (ReplayFast.packedGroup 6 0x1a260c7836b0ab217d455b84c58ada2aba169c237046208fc5478a95156e17048d8428d8d06155c2a6836906be0a3436086bd0cc216242fc8680851b0be4361818d031e2a0419181931476299405481830ab20dac0c886250c6618c454d811501e20a9c5be86a70be22adc11f82dd0efe1ddc14640a98a9a0d7c33386bd05a618cc31880a905c606340c881150aa60d9433386a30326060c0c7855906d62bac5298b2b154e29ac5928b190d8613d418280f7094a145c153832716ee1a145bd864b0bea2c9c11f840b0f1102a6333854d06be1af431286bf0aa60d94351818d0306064426284cd09960b6c52b92350d8602a409a92cd23fa2ba425286878fba1f3c23940a98d8606340c881150326060c0c78a75146e2a6455280f1054e0c9c252847316ee1f4c3d8868920f61dfc3c280a9023d0b6e0c6818f0d0d0b4e2a983650cce1a8c0c6818f05a60b6c343c13f027219a454342db8cce15341af86bd0c4a1afc0c9818f25aa0b6c34392cd026a28dc20583ff155216fc550468794ae12c415a855306ca199c35192350d86132c26281930306063c2ac836b241a1ebc2b5882b0bea1914343878925a604d451b823f15514b4e0c9818d148a08fc57642db8aa60d9433386a3246a295c2a6835f0d7e16cc35e862525a60b6a96ac18d031e2bbc09a8aaaa46b06340c79234a5a7064c0c792cd026a0ca451b8a930816170455452cd83260634522840b07fe2bb42df8ae494af06340c7819114ae04d453142db86860d041a384cb098a06340c1818f0ab20dac258920d0f5e15ac415880f0bea191434285d515da04d455442d38cce15341af86bf0b661af4312855306ca1a8c0c9818d030615641b58191259a17d496b82d315d6294c5958a6b16522c9c3618305056a12c411f840b25a641ec3f7816102390b4e0c9818d03060b4c16d8a6502662bfc5808a4d25aa2bf296bc1930306063c0c88aa715762ae451d8a59156e0b4c16d92d58d860ad4258823f08161fbc969c82d1022191434285d4a59b199c2a6835f0d7a189435f855306ca1a8c2b582e325994b4655c813315fd4b3e2d98193031e28ec94983ff156e16fc5594a65831a063c0c88a6502662962906c6c5056a12c49068646a59b16cc0c9818d0306063c0c88aeb14a62cac5538a6b16521b0c27a82b50962191c414882b10164a4c59385bf164214641ff87aea59715641b585790be94b261b5835f04414b1e05892c58dc61b72961c0f1054e456c0b95235a46a2bc2960c21322b943f627c90fca57f07bc0cf51438082450a8a9c187030a29da5d1c189030a11ac07d4b4386e60e948a94b3d97462d0c0db8b3c974706d40df8ba28b6f085c2db43bb803200741dd52bd8d7a45bc36052bb894214542a252b9806a032a95bc2c30c32199222bc24b0199114622884570ab54ad60f8876703c54ace02180048ea71d4c0d152b182be03e2957c317048207fa8ffd1ff03c94ab62c385f90d2e1a02955c40f0be50e1600b8384a553080c4a752a78a5a1af2952c48707311f2e21087cb0cdd3fa61ba8fe8a547088404d52a1835e160284ac1b521291d9e000876704b54a7e325861e96a700f45a9529d829e05bc3928718a537047438dc70b0f050cfe19f83410e36431a94cc3050d214a5e8c9825ca4e31044938529586e2402a918c4f70a3648c2102c4cd0845080e101836304094a4e11f840b0bad4a461bc85bf081e0faa861c3390a5a1704360449b856a12c408f90c30161125e24d8549092d4a3e1bd83790a460fb42aa8490a51b01dc1948172a5170ad4322528986e23ca2943c4cd08414a16259839c9feb107c7fa8386a5070cdc29286390d814a062f9927f882e00ca93ec4b50cbd49ee235841ea4f334cc78a83d71e0949de19e852d02fd49d621980e8a4e7181c6dd5271848a024c06451cd86764732267c7d5099d49be294926d866e1af2935c2470be93c2615d82949dfb3c241d38efc87a710341f843cf87a615441e752698a521afa1c2c3a70709473629491cca4cf14742918430a4cb12cc074462fa39618bc2b4410d866a04342938180a4c70924184836ca4c301240ff525f8f86107a92ec04100091fe63ce87f8a4b7149c0bd507d803a41f28e9c28323a549668c5862f2061495e31a918aa497163c9255255896a198a929c4b3084a1252928c0d3091617fc21641c18ea21fbc13e81c0a49f0c7c1518780a49b0abc3038644a49708e42ea52478a4a491a924c527021a0cd40be5247866e18e435e52458d461624921d0570d49490624783988e371c6c08e523f897a199291ec613062615a42c486a2a4770f1c1c5523989f213fc21742ef8a9e055c22480eb01ce0b0409742ed85da0d641775237a4322c0291ac1351559427600e909d070d48ce4a1893f0b1e24a22bac7ed0fc215d2567cab115ee04cc58f4ac794de2b3c09c8ac6a463109426b522f816a00c2916c721029d48ae0a890db24531b8c38f5227856a12c432392258bae488e4058828a44306f40d4521f8bae4374058521d8506096290dc6df03c5289631f85cf144948665958133157547ae01f91eaa42f12242185215836e405237dc6fb0759484e7eb81a0a4230074907c6cb0341483641287dc87df0fbc2dc520b8fe248267e58258a40f0354035507d870e41f48ee520580820212901c15d0412028a900c73d1fc5) (ReplayFast.packedGroup 6 0x4e40c78193146a0ffc1468a7a8143064c0c680a1148a059420583ff15da0a345724165898a03b452b816525aa12c40c6818f014229d42748183034e151415a81370326291448085bb0b8f008488745bba0f604820d3c0ed02ca4b540c680a10a222b941468aed034e0634570856d17710d0e360854d0ab20fac2438bb6834f02840c680ed0a222b941468a5702ca4b5425882b5032629142a6835f0ad6069c36086250c8e20ac169cafb15c1069e2b580a1031a2bb4076818f14ea13a447f8193148a240c05485b3165a4a4c91a880f100e1c8441d81a6851b15641b585bf0be10596262818d014223fc48180ed051a0d0c0b2850f05a513160c680a111fe240c05483650aa61b0c59b878315e10d0e0c680a111fe240c0768a57094a0b4e57c8ae8851b06340c98a45040f1024570416581da06340c780a114ea13a40c98a4514ae060c3d787870a8a210c80c87c720f6059457692cb15822b8415887d282cb03b40c6818f014229d409b84e914ae02a41b2855302ca180c3529235034f1fcc2c78ac7031a063c53a8305034e012486441a786ca0dac1034165831a064c522818f14ea24041b2855325322bc435286150c2e2b9c56b82ad05fa1f4c36440a182ca064c0c780ed026a28dc46388c30a2602a42ab8369031a060c2ac836b034e2aa42f884c50b7e16ec5968a93154202841469235046201dc1ff8b6716da1b0c353916f16d619845b492d50c82190c34541a782ca063c0768135118e230c52b80a90aae15341b4818d06be06440d382d306864b545928af9153204540788b7d0d4e2b0a1a1c5b30326063c09a8a37152601dc205823f0d8e231409e851314ae060c25883430f5e1e142a28765101e1c9484d821b0bae4a34058856f01e206ac01086d88687063c1b2855309ce2ab42e386a285a703b409a818f02ca15341af82d2834f059407681350a9a063c1af81a705a71b0435f862505a64b541a184e7155a171e33a828c868703b452b84b1056a064c0c78135146e102c11f86c702ca144c0c183650aa60dac3c487af1056191430186a504022a42169c54d06be1b040c9818f026a28dc205823f0d8e231c461851314ae0da40c6818306ca154c1b58191164a2be454c8115154a03c41538b77094a2de42e78b750c961a945bd91a92469069e0c9818f026a28dc20586c7118e230c2898a57030616cc2e385c9154201e414681a725aa2c9457c8a99154a03c425290b2834f12c40d3428d831e231c46183650aa6139c2718aad1546184435241a78326063c51b840b047e1b1c0c187af101e175c2b68a9c82cb064c0c780ed026a28dc46388c5118604f452b80a9068605940b08329064e2a4c54c84c5164a2aa496a840b09360094010900b0e86069c9648ba50d4e2aea076c18d01da2bac1698b27051a0ca42628b14851b063c0768aa7031a2bac4de89b90ab20dac1698b270be22cb490c830509ea0644535828d165212c415a8aff0ab20dac2f8819314a606345758183098a16fc58a8b21046214641ff8788a36344a43244b2d86ca154c92242d3832203b4535828d16522bfc0c78aa70326294c0c68aeb03060d942a9816924321a8c35289b9137a0b4a0b4c23f09620ad41828b2d02d2058c94d518b8e1e0472596c30509ea102c11f84b1056a1e240b086f6851b2bfc07689b9137a0644535828d054e2cb257fc0ed137226f40c68aeb0152063c1b285530d862cdc90c867524850a360768b3315fe0a340c88a6b0326294c0c1835715f62c72599c9b9137a06345758327165b2c9458c4aff831e03b4553818d15d60d942a982fd060a2c5c8c5921895f71c3c25787d2851b064c529823b047e2c0c9658b2681db063453280ed0266246c48c828d094a12c457d8aff15f3155c2a6836906be18c4561d2bd0cc10a360c680ed0266064c52682f714ca0a34561802504760ac457c8afd0816423c0c6818f06ca0dac024804f040e2b1a344c2b10d112be60c9818d149a060c2ac836b0be216fc2628af901422b541ff8b2d06422ccc963428d831a03b409989191236299414682a7056a2b7c5928afea317185c3524b258aae15341af8633257a462a146c2d705192aee1b4835f052d1e0e16986a4898b15641b584c4851b03b40998193031a29342ac836b051a08c411f8ad515fa13162e085f0851b060c0768133098a0bdc3c1870b14ca0a3409046c98242054c21f80210d912ae62c78201158d1f4e0138120898b063436386c515fa4b2c57f428d81da06340998a65032629340138af481db063c1b2855303220a3455d86a5098a185c30a80ec8d13009411d86e4898b154c1b2818f051a2aec352818d15020c8c532855906d62ae415a84b10d1217d455b84c505ea2a3c1b2836b040113160c78193147608fc25882b50d8a180c0c187ef105a13143244689831e2ae4362855306ca1a8c3528603031a2a0419181931476237c46d81830ab20dac2b5916f0c9217c44168ab7047e1fbc17a8201151d0b4e2a6835f0cea1cb495e428d831a063c5408323032628ec532855905f20a3455c86890ad60b4c25882b50d86063c0c98a3b031a2a042a6818306be1fbc41687b71022191c31286c10b664b3c80b8ab70b7e2acc28c807907b11a2615a84b10d86063c0c98a3b0a9a060c2ac836b06be17d455b823f08161fbc41686890c8e405c31285b30d81))) (q (q (ReplayFast.packedGroup 6 0x14bc55382f90d8615045408323032229640c98a3b11b6237c0c186409377063c0988a9302c206342978aa705f21b0c2a08a810646064452c81931476236c46f818300f219069618a9b164a240415a86dd0dc602c42e2c027155d05860c78131154e2a4c17c86c30a8206345408323032229640c98a3b11b6237c0c189bb0b322acc03c8519258619040b045998cce15341af818f171204c435e86250d7e16cc46d88df0b32171496b862d8c5a15a24ddc18f02622a9c17c86c3031a2a04191819114b2236c46f80a10b16060c34988450fde0a9c15a816182c22a6a2a0c18f02622a9c0c68a810646064452c81931476236c46f8b890142162c2ab81830a8214dc202840b07fe2b3c5568ab30b4a165c2d08a931522166434988450fde0ac415382b515162a6c48085790c5d16662a6835f0cce16fc35f4131971204c42cc8a6505ae26ea532c193031a2e240988133149a02840c786c70d862ab458085a10b462bdc0388051166116660c9818d171204c40998a4d014215340c7835f046e08c411f8ac715aa2ab42cc85a30b821afc3608a538bfa1a024ddc18d171204c40998919123629944dd82a7056a058456f49bb832606345c481310266293417b8a6503060d5c57d8af48c271d9434041698b661afa098c0a1137a26e419f819114d6184c48086c50326294c0c68aeb137226f45c480a103060d942a98131164e05a459587838eca1a82098c18d15d626e44de80a10a9a0d7c0988329162a17040b1c6bf0d8205362fe9030826306445358613120212c43628163029a04c40c98a530142162c0c1818f0ab20dac3c1856b0be62b9c3f789bb108a2c440278b5500e2168454984f50d292b9e0c98a530462170458a47838d8a162c80d8649165620b42d187ef046e2c42309c163029a04c40c98a53032229ac050858b0aae0da40c18b330c262cd4332856b15b22c9c8368b03006e00945a34613937226f429ec0a1067f4ab45514163832229ac4dc89bd054e0ad43c18161964a24020a6c19114d626e44de80a10aae0d942a9860302c22cac350814d054e0ad43c19259120105360c98a53029a2c4411b8131032229ac0c181630a7a14d425890ed12021c84599835682c7064c529814d162206445359081163905860c98a53029a2c440278237032229ac0c68aeb171213d40b1890109620ad44098161067d058e301819314a6053458882370c262c9c3618131032229ac2ab836903062ccc8368b03163a0ac457d8356829b180c098819314a60644535818d15d62e24050855706d2053454986c309ea26ec1a7823b047e2c0c593906d0b4a240458f84b1080a014486390630e3a058c385811c93770534549819314a6063457580a10a9a15643098b270b4a2c7c202805113761b8c057807300ee01e458a8b210b860fc24ddc19314a602840a68a930c262c9c2d28b1f02621c7c0a946138d8604c40c98a53032229ac0c68aeb137226f45c480a10b16155c1b4818302d224043328b330ad6422440887ef06930a9c5928782829b04c40c98a530142168c2d38b27163e0144279814d0e3e431a0a6c19314a6102c050858b0f5a0ee2098cb89031a2bac098819314a6064453580a106920d2c180814d05fa0c145888b171656168c59389bb004a184c5818603209526ee0c98a530816064453580a10b16155c059908f0df212ac258880f164624042ec856b256d184e58880a10b3a2c5c0c98a53032229ac4dc89bd13760094010900b0e6e06742b48613172d2b6611f840b21a12b5e0c7819314762a9c5c480a1046e08fc54785a315592b0e273868c9577102c85d908895732adc05092ad031e231e46188c715452ade05092ad171206340c78139027e22cc45b8aa2955b06340c78ab702662bf2552c55906d617dc32591ed0be52a8e2a6835f0d7e1af454cc5850e5924065c4890116512a4e5c4818d031e48da480c18d031e4b423c1cb89031a063c58c8ad9026a2a62307c2650c1e107a3b2c587225519ce33990d68d9317fc24384308d1708fc2ea4643847e102c85f46418962459a308d22901651326273866909a11316325857a8687192c2be428d88d247ca0b2c2b50962419a076c72121e102a6916835681432e241a1818f01da028409f818d0272154c1b286a5150e0be4273828d032628d40b28a8308161b1c054818306d6069c3c3883b15721a4a1a1c28d031e03b4050813f0326063409c8a3502ca2a0c20586c7116e064452a88b30152060c3018343150e139c17c869110861ebc25284b114fe2be45424343831e03b4050813f031a04e445b88b306ca154c35185f90cea15a2146c0ed014204fc0c7818d027215341af850f0992144453f8a7b0686063c07680a1027204fc0c688b711660d942a9828d05f20bcc5438a73247a1a92146c0a101da04fc09c818d031e144453d85c914e20c842d9819114aa22dc459850f14fe2be454282b5032628d40b28a83081608fc0c190170ada29da0b2c0ed014204e409f818d031e15641b585f102ca14442df8a7a82cb03b4050813f0272069c0b2818d031e22dc459855906d617c45968a8705f2139c3618193146a064452a80a90aae0da40c187af0a8a210c83d86910c0629dc013828d150a4b2c33080370d4e2d22146c18d0322063c52a82b50241069e0c68191031e29542578a7682cb02840c680ed027e) (ReplayFast.packedGroup 6 0x63c09f8a55056a12c40c98a350d8a02842c5818305f21a4c3f78843047e08dc3d78a83158e10142d28a788237063c0c9818d146a10142058a790b422a0a026c021031a2e24050804d255a046c09a88ff12062a8a098c121087e1f1c384411b831e028402692ad118d013601b8b890042295c15a84b10d8a02840c98183031e046c2898135146e0584554823f0816013454681670262139c27292350b4e2a7a0b3c18f00422e2408d8135032628dc462813d0b8e295a026c0211712046c09a8a57034e2e24010811b026a063c0c98a3702c22aa4205823f118a04f401b8a57056a12c40b3815f023e1c3437180b3009a443a0d3c18f0326069c51b41678326063c51b840b047e42320b0c0211712046c09a8513006e295c25886c50142060c0b081670a8a41ec0c9818f146e295c15a84b10242069e0138a9c82cf00845c4811b026a063c0c9834f146d058e385811e82c3063c27384e5246a168454f413182ce151484d80b0823706340988ac10326291401b8021171202842a6835f0236101420592cd15c62bb436086bf0b2e1684529411b94ae06340c98a45004a063c53a84e9120623fc15a84b10d8a162c0c183650aa616ec42285450996046a098c18d120623fc0c98a45014215641b5813125a608c456981630b8217ca098c021031a063c53a84e9120623fc0c98a45006e2e2452b82b509621b14050858b030604c40b0856b02c62aec57641638a9a0d7c2ed816282c306340c98a45030615641b5816115da17cc966854520f61f4c570416186d2060c1b5840b0a8a16ec00f81d28263063448188ff1712008452b80370142162c2a6835f0a6214442878ae515d204c40b08aed034e1b0435f86370b0e184a0d3c18d0326291415a85b30d160b4c40741618ab20dac2df85f2826306342878ae90a62240c47f858b0a9a0d7c2b581310bb22bb42ed86c10d7e18dc8184131831a132c0c78a7509d2240c47f858b06ca154c403883b02371fcc3c19234806f00845c480a10b16155c1b48193031a064401b81350272291447f8a6312062bbc08d81310cca41b4570856b15da4224407834915f504c60108b89006e04d40c68139120623fc29e411b80422e2401b8135031a04e448188ff01422b0419f8b89004200dc09c8191031a04d45318193148a009411d8aef120623fc050855706d2063c3308207023602cc0278051158e2b8c2cf862c823706340c98a450322298c01282b10dea1c2c1138ae0806f00845c480a10326063c1a58ab902c204c40d38a57146e00dc08d834f88122a7208dc193031e28dc544802504760d3c05840378326063c51b8a89004a0ac40c68a7506d2155c332856b0b1601cc0af8079154200dc5549089101e1c3c08d40378a9a064c2ac81910bb600dc1f98b3b06ab123c1ce434f8326063c51b8a89004a0ac437a870b153a089e2578120834f0da42ab8021157219942b58b890142064c0c6818f032204fc51a8a5514da0ac411d8025034e2a0c2ed803714ee2d142578409069e1d3c0e1822723a202c2113c18d031e0dac1af80730432089c538434f831e064c0c68a350812064452a84af0a9a156437c877d01620eb4039839107ae0fcc53d41a7831a06440c78b89004204fc52a8193146a0094050858b2112203c0d3870f05620482098cb8900420d2c1b48557157219942b580a10b1606340c7813106aa04fc45988b7069d0d560c9818d0306063c52b8a37118a29d45548a9d027a144c363823f081642242578027101e1be43be87af01660ebc27284e300363fe21a7c3690aae008455c86650ad62e24050858b032606340c1818f0322050409f8a35116a29545418a770d8e08fc2059089095e009c407880b0df21df405983af003600143ca834f0fbe13948c7434f804206340c7850f15f229fa1a5c18d031e4b5409f8a8482c300842ab836915721982098c0210aae0da40c7813115562ae4836413180422e242ab8369031a063c09f8a85156e41b2010cb890142155c1b48193031e04c446f88db154e28ec010823b047e2a2c5568161120241b42bc8aa50cc505860988021031e064c51d816104762a2c1a7818d1502064452c835f09620d2c08f80ef01e21e2c54d434b8262008456b8a93031e064c51d8237151e02845c48aa7047e2ab42d28ab109e210141a58355031a2a042c581830e121c2c41d87dd0d2614642cc8ab282cf057c0b390b1023d05860c78193147606442e28a58804306340c781311502064c51d802100e601dc03c8a9515660dac1af85c9044900860b0818f0262236c46f80a106ca154c010866705332a8c35040218322063c0988a59032628ec14c8aa717120634540813b11ba0084805818f026223742ae429982c215040c78131154e06345408323032628ec050855706d2060c05886f913760a6448086610c8243ec9568a97166e0bcc1ab4299831e064c0988a3b0a820634540819114b20da41af849b01de03c414c8a9a9377063c0c981311476150405886f9031a2a040c88a591376240424d80f101e62a6c31c8ab4937705840c78131154e0634540832311b6237c05081830c8226ec1ab82f5151e167431649bb831e04c446d88df01421d9459b46418322063c0988a5911b6237c1538b25153505860c7818d02622a040c98a3b13762acc0b08077152a172496441618262063c5498161031a)) (q (ReplayFast.packedGroup 6 0xf7c2ad518f86ba08028b3c21123dd457e39e9158891b12341f18398a2bb43542984ab780862ada8aac03d19052c9e020900b164d2b9e2068ae6a273010c895c01d156d447634890d5219543ee95990baa1a30f9c7df4f9d85ba3e72864c21f0b9542fe199821ea17b057c821d043084142ee3e1919ea16311b4413509f85ba443284ec2831fc5426e16e8b36a11b08443675087803a0dc457d5085827a108a840c2130d9d41fe1b88b22a0eb07c458a506d8c76419e19b9268963f0dc458f4b7b81a22dea826c0cf1b6940f60688f0ea0371b6c1ec4ffd819e37723b4c76904b93fe60688e109fcf07c416e8b150eb31d647e84b9781a22e5a7f2c76104353c0e16f81e49cbf14543434b1580862c526f5c037217a047a5bcc0d116f137a606880cf1bb5364e0678de283b3076412d4d8180862cc25c4c0d1171135f606880cf1bd535ee0678d8c9ae7007400d8c9499d7034474b4bb7819e35e25d2c0d11c712cce0af8b32972f033c6f44b89819e363a5bec019007a07bc7dd4b7b819e36da5bcc0cf1af52dde295817c96eb06dc2d04b6d887249ea5b5c03b00092da600d803d16612d9e235843922722b8a5aad07b10892d261b9855c968f070c3a88810968b00ec8054083810640847d64b4394f23f7457f4b3b81a23bea59bc21120e92cd61b983d704321baa599c46f02012cc61b9910e965f0a0c596c1b5165741fc0d04b29814a00ca58fc01d163d2c9e3ad9142810f40840434b2586e64792591c1f105ba2cba590ce3305ba3c0a58fc041221d2bfe0db8afe8ed3457c3b44b1da02645a258cc46916852c5e88e8ae4960300045804b1585ba078a588c1af23752c0e0678d72960311ac1b99154918f231c7034aff850606aa57ec0cf1b012bee01f910e81f703ec08082a702412be60678d7c95d311ac5748ae295ef0e946074af5857e0732578ce75037a397a577c0cf1b25183e21c860e95db033c6cb4aeb8f763f9c37e813b02011b5e23586d695cf001c061920715cd2ba67fe842295cf030c01848378ee220da572c46b072d2b8e235839487930f242ad4ae18a3a47123c6c01d06e21e3256fc24d04a601b256cc30f04012b5e139831101cd2b5625b80e700b200c2569c2c30cc92b3e0c7819300d12b1e18382728fc70b04073473382ae039a2cac1a30b2a1f8c3994ac19fca107a55dc3a721392ae61e4815700dd2ade1b8910e956b010c8874ab385ba28ea558c39319e52abe290817a955b33bc16e8cea955703442248a3782ae03aa3c8c7950f221dc43f48259146e1832554c24501952a9e206839a954b0684904873495470cec35f41fd83fa07ec1b64a8b89662a2a550c4b70069183e132801d083e183c3dc8fd71f86068c2c991f0953f084c8b04a9d842647ba54dc2e31f3904ae0958034952f12e432f4a9584ca46ca549c0d308f6110e221842c951f0074546c37125652a2e25b80e895130e1c8458394950f2a1c1ce419f836e00741b892150fea443c39c81d7033d2a1e230882695031bf407e4a7984ca487253bd113070d29ae2308b4294cb167c3fa4a5988d62d0a52bc2df1475294e02182dd23263f4251dc1f10ea64ad251bc2750c7a18ea4ddc3b123e124061d381b52139237e13288dd85c213348eb48c78872209a462c46b2566497a0e0c2a50381211e0c492c2904f0dd48604131895604c23f9c18b15b105960c481648d13062c34447d3808247fa3c5c4f320991e0e021915c8ecb062484346f78d8a42120fcc40303f1046e18f811a82cf062c0b3468b83124832321c043258119061fd92ba8c6f00748ed462d85e6493a309c6c50ded171e182903c8b8b0dc484f45bb8312211a103c23f040d028611980a08b43006495f459f86e600122cec589207116663618826806f12c401b459788161a2a2abc4f52531074622e838c839f07441b381ce8a8312c4945453d81a6485a29bc51b24a514c627a87f289bf0b1c83644dd89724ada265c52925210d3e19e92a686970cf40bc434986e64a2219fc2c9247d0b6e25a925685a7005c1d5838685331044064422786ba0d9c14a4207881602bc86e868a83a7137c2a384dc834f0d740ff418d895a15b432341618482087a08dc2f305461b72050c5b50bad013628f86be806f0ad432340218a9a06340c7835f0142162c5c48021009a04e409f811b006e14bc298851114f6058454382f90d26210440581a70d7e1b042c38a52834f063c0c9818d146a16cc2df868b150505860c6818f17120084026813f0272028445988b70eca0d942a98298823706340c78139027e22cc45b83650aa6199c14c82da806f2e2402682d7031a063c5c480370042013409c8191027e295425888b3032628d445b86c50142162c2a6835f02c220440d38ac705ea08dc08d853709ce13945438a790b422a0c2ea85b30eca1afa08dc8450b1606340c1818f0a8a1a4c08d8a86834f063c0c9818d146a060c0d38545080a102c53c85a51505069e0c6818f034d058601b8b890042013409c818d0322063c09f8a55056a064c51a86c50142060c0b38ac702c2069e27384e5150e169c53c41619712063c0c68021009a04fc0c180370d8a04e40c98a350322295415a8167158e12c445988b70142162c2a6835f02c22a1c2ce85a31506190c2d9912b0d7d059e17a82370fdd058601b8b890042013409c818d0322) (q (ReplayFast.packedGroup 6 0x97c31e8259215618a23a2c2dd247d19c684c812087eb0e940db874484ff09fc1fa8e4484ff0fd413f801d0ce22c0a6ecc3710aba1e7423483950702209a338c27f003a0fd40a38b011bfd0e86259863a81f306140c480f884ff0fd45db83f51c4219c423583f506e20b7c8fb855d1f5a1fd4413827f0f3a1c0c7f987c124ba10dc21a8ae31746108c1d383a1098e19ac2a2907b0dce05c407d466b8d8619aa6e9c5811b3709442f84671828e38d41facdd307ea19c400e8d9a96d711a420f467196d60fd40a386711ba737645808dd29bb32dac6e94a6586e200740218a649ba70fd40a38dd3003a3a526e9c3f5028e3c341b8924f1db11b5e3ce8ff315c60e0493d4671819e37621fac3f50ce21b5c8264b6b80860dc453246d786e21b5a338c371099a0b843384a9986e2006c5b5471782ee02721fac3f5028e3fb21faca99019e051c1718d8b099a051c0038ecd00860dc492782830036005c3b6825d041208443b787170292324c6048d1302ba0fd254cce9105c60dc40a3801d11be39dc0678147001e00341b890851b422c8c7f08dd31532375a842c01d028e0dc49278ecc9cef033c73b4e91828e3a447f6d1391ce13a4689c80cf028e362c7318aed1d213b562fb864b0c3939de6ea924f1da9393e02190ce975713347ae41478836051a560c6970b512a36560900a828f09847278fed151a41fc0218371175647647d687171fe61f04842846d1e32053478d82e3250e13340a3866f08722d142e34a8da0fe0dc43fa8a8d003a39da882c5250d713fee7fd841ea10b081420f8f1b08724afc78b4fed84c2388272ac35d2209393e130904c9713176c2bf4b4586e22d12463c371249d0986130801d17120dc4463924f1c9d231e13088c7003a2e241b8804305ba4b0490648c7918e3fe2130c26117120a1c46383711fd9393e4638ba484c3231c1308ea29713231c1b88b791712007455a4ac188da2b0257ec2b9052d2be619e86c095831c0c7f99084918f231c00e8e5506e22be4927837120fe39544638af915fa2b0414191f725162a7c727528b9c8a3fdc7204afd9caa2be4463801d06e22bf4927c04322d70b748f94afd84c2390a57cc8c7003a39541b8916b050a2ad483f837115f247dc95e92bf25162bf28b5c8c7003a09841b88ab5249d231e72a826106e235ec74f925f1caa098474f8d7b08da0a0c83f8e0506e247dc70492bf118d2b062368439158245aa961c0350062093c0e6525988da0a1c36a90770e023f2c080813f236943be143846d214d3fde007800d22dd395692c8e5521de0b747fb920d050e11b483c8ee720fe3b8c95f8edea41b098477250b18bf242c2877ce5524b2098483f82dd1d3e0a1c23691b520f21dbc7f9841f08723a6475092bf1d39395692c826120fe0dc46fd8e191c26395470b92bf241a386a72ac4390f1245aa727ce4f1caa4afc72c50b1a1620a1c23690eea583464c8da52bf801e00342c39056a57b033c6c252bb86620b9a7f1c6d91fc54a9e90b92aca26b0b7489a519f8d2e188a568c15f04322b4289ac2852119377e0678ddea103135c0104ceb807e35523bcc371226909863bc8261003a33aa819c15f02910986819877905ba010c130837123e63b6a819c779174916ee25885ba9fef10e47e887898ee242ea3bcc2610ef21e2400e82dd06e244347324789956e1de63bc87889fd3085c0f24789801a003c2b485f71c8210e4543477984c21de42c28e3f029a39145768e0e84f309e43c44aed85062bb2577c439233d2bb616f90808ef341fc71e4261a54e00745c480cf176e4a9c000801b003a00340078aef0ad217f42fb82611fd2003400785690bfa379a130c62516062bb421c8d9b05c2133446e9287208609843de87c30e261dc40a3825d064e0a3c3bc872121961f2a577d2a7176e2bbc92c801d1b363fa617084cd003a006c00083711f5a1fc47e68ff71fd21c4c7e58277086e051c819825aa4b34a9c00e925895df4a9c00e907f0b0e2bba95bc7b108e9237e21c88dea54f2adc5db414d801e00340a651ff85be01048ff529985be361294bc24b15b14a46832864483c3084c0f8804303c1484e29286bea3fb0a1c9094ee985060a1c774507fa0fe44e48fe507fa0fe3882945c265241539260688e489bdf03440678deea10b42148b45245807e057c92286d48fff07c402187fea1df482c87784332249403683a8043201941fe83f837123fa2c8c8fe801d06e207c4945839b164e38fc1f38d02a517084c7d687ed0fd63ebc7cf8fd703be06b412b81a2a0ff383c83f91fca513192c262858104a245b254fc7ed1f3e2a7a92fc46d050e1fc47e687011fe245a409f8422a4b3033c6c34b4580362d1292bc0cf1bc1494e0678de4a49f033c6c151258c7a4492922c7010201490e3f8881b0c55305616f8c14a47f11b456091b4a47b17dc91b51fda3fa399291bc64b0c4148d622d86229b37033c6cd51fd9af638048fe8e72a4530f9c1cd521d85be386a90cc3370529485e19886c0a42b0b0c92a52139b060a0c70c520d850e47da7d2c2dd05063e92888c28322214826247839ea35306dc8d452078676172493451ffa01a403a899c283226547f61b8909ea3e70a0c94b51f1854a059a8f2c6472127424c1d643c987820f228edc1f103c1475e00e837114a547460d79212a3531b648f343e587ca) (ReplayFast.packedGroup 6 0x7e40c5818500ba28fc84282750246037406f88dd20c229040ea8a450616056c1c18507149123760c2818b148628fc0c48187147a06545bf8b5d16de010c95888618dfe40843899045010107e60c5818510c6217c84281f91492017c8e741f9830a062c0fc8fc314890e0e0c5818514960ec4523838f06fa2d841088b9883f301741d8806d007201240c58185147e218484282bb030609d40ea8a4120c228f409180dd01be05545218a4b11ba06545278b6f03f20e0c7db405da10a0c5483184c900ba1f560c5818510c6217c8e744c983160614837815b01ba037c52685091486292c52884c920522912264c60b0a720d441a685330cd21a4441c883f0faa40ec13582dd099142160c4818b030a28b48429063862a0184831855102b542160c58185031228b452e8fc314c6075452f83332107091410f5079832a2dfc16e8b8ca0ef0c2c173506380c243fa82ed1c701d12a3e0318a8ea08702d48215047805e0ae47e05043866a05e4820c10b002140ce8418648a01b0df45b6491b882e246a7fac19516013fb619a8afc9f830c541b682491f813f0e18590289f83092c0174fb7a26e03e27c6c44711bd2ed615d8bb49dcf0aec85c4edd9016084c4064e91865205c273bc2b720b90a7e16e829f1629381e1ba900a9bff4ab428f84f709ad35ee8c280432325209e22788df0bf610b491e851b104e1262646c0e501d2140c0ad4bb5896e42e25d9c4f70a3e156a39dc015036a1cec0d04b77807e40ca5b6ce2d16cf3cd42668f4096033804575cea1099a3a5a3fecedb1dce133470745b98ffa16e256ace050d0a381a55bc09b16ee027a553c4170be52a66284815a951f141c0ad4a8d8a5602440bd49bb8246044248dc2530191237e2fd842e91bb0ccc123836c918f13dc259851b0ab5231681f857e908f10441cd4837801a03a2413d12d0c411fce0ab850a8f9716042bd825103951f0619a82968f7b0adc15e861e8f2b187c070861c8f2712d429286310ab62a9c2484779857e0b0c2c04769930226141c9898a8e930c4c139474592ee25142c7897a8daf10cc41345c7864e211a2e2c51921a5160e1b9900a891b12cc56a44678d8e1fca177c0d105dd09e636185c6837700742e240a187fa02820dcc1bb0372411a0a0c2c104e503ee13c8a5904f203ec0a08edc871300e488742d186f23ee213ccab7002e00741b88279213e300a13ccab7003a09e400d82d11cca0a0c7d2909b05ba1b3c74d8d1504124342168c371213e323213ccab7003a3a220a2c30905cd05062b5814501f6050455b801d1bb239ba07dc37101f604f20a0c1451602050207dc017003a11ac14186d70e861dbc0d681ab04ba096411782d1055607143a787490e1e41241368b6d16ce1eec1d180fa828305141b882790bee010c46282dd201610cc3b79127246d04f6235828307122bac0a0813d0ed10e26141846b0daa41dc73b91f284f30dc40a28467087223120a2c14506e209e41c4848d08da0a1c83c858321623b9a2c1c37124bd123600e8e9e871305141b88dff071104ee2368a8d24b21dbc8da813b02821bf43dd84228713231c7724279828a09e421c8389091a00743a28aef0f861dc47e082831cdd123613c8439028a0dc43a2924f1dc90e2613c8439028a0e2400e87451d250e2613c8439028a0dc43a2924f1dad04ee8b4813b24b109e60a283711f1e497c7714145828a09e42c180ef1cca1de421984391d3a3b5434b8699071219b45c99189091a156a3bcc2dd05061e2412e466da5120e6a2c1c01d0bfa0dc454790bb086610e423392371daa097c34b924f15663b7a233c04322d63b8a13cce89028a03bc20d8371003a475c7ac900d1eaa1a5c13c84331da909e62c38278871317f42aa847d0ca218ec35382270d560a542f882b90b0509e632585fd0d2e3b540a3825f04f209d431d86a90966124a13cc01d04b243e43b781e70f2626ec2d74145828a0dc413c924f1dcd09e600e8ea0828b0b842668145071209e417084cd250e23743de825f0f82051c341866c84f310cc13c446582be246a1c4c467071210e42328ee287130b8494383890f861dc412e828324523492233ce8911be3d620a2c1451f1a05147ab8ee108cb0a0c8ce907887130b84266803f217905167488145087210cc1b884cd05c2443477182798bee48dc76a825f0d06096c41b866e828b35ec230856b028a09e400e839d1d2909e61b890fb08ce11941b88bb51766010c16e92b30f861e542108389070e130c20087df0f460eb43bc875b0ede2c547db825d04b60bec116821504f105162338465099a0b8494388dd0f961ef43dc87c30d860bfc3898fc30ee2097407b8a9902893a467d28ee6828b410c0a2800109ea0e241c3840120c535ee1b890c0828f17dc94f407d80fa051c5db4ba38d2e4102571c28522b12a062ed857a8fb31a5c2d54701887244ea373c35d05cd10de00e8ff4886b17e48cf427f819e37320a3c07d156e00746bd407d80fa2c040a340fb82422a0203ec14708d63a4413f866706e2209c3f8855d221e10dc21a87011fe21e745d1842315ca2b8c28883fb074e13443ec87d520f61b9c3c280fb068e01f40b84f0d85061fb48878fcd1f3e076c0d64147828e38d4748ce9116022ada748cab7003a051c7444e778e0204fc0804aeb88d62bac2114dff80864962581c6230c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1740c58a35005a29b404080bd017602d44599153116e01cc2a1853f06a60d44299801f14e2020c54180d70f6603fc08686250286042c53d808d0022040c14d4143916622dc03982bb075a1e9c3a881c304260f6c53d808d0022040c14e83590656035453a81d514dd03fe15d856b028603fc2f98a7f14f616cc0c1c39307b504360c2818700b20174040818b146a22cc45b810d14f60234008810305764862086c0d70f6601640c3818514e201740c58a35005a29b4040915300e6150c29f835306a214cc00f81831052191c542810d0f4e1d440e1821307b618cc085410d875a04341c9863514fd060e3d183ad021a0e4c31c8a7e81af06140c38059003e01740409153031628d405e802d14da020c54180bb0a8614fc1a888250f42035c53d810d0c4a18cc54285730c8d035e0c38185116622dc0c58a35011a004406c8a7d01ae03fe45988b70ad615cc07f40d78f921e843a58187030a22cc45b85430a7e14e41a98351038a0ebc03e80d701a210f453982651759043608583ad0ad615cc54284bd2395042e1c98a7f02120a6a041c187030a29c445988b7031628d403985430a7e0d4c1a885330ae2020c0e182130bae201440486db104a042c008808d07b229ea085c2bb02060cdc14e86250c66063454240838ae21d3c3a5877d10120eb40508f9b072229ec2d991c08103017402c854306a6061c0c58185003e02042648a3522a600b448d8a6d150615c40418a7b053249c41258a7114de042c3a588091f36176410b81f51695042e1a983510386071410881ef1695020e2b8818b030a061c51a85430a7e0cdc04180a11f3629c42d982450449020e19b82bb101e1df41d6839314fe042431c829c810301740408083066a041429581808107020402e8059030e062c0c28a35116e454c459802d0186030453680830ad615c42b98a8301ff2a142f984bd0b7a18ba041c18700b2061402e818b146a00b406091530102007c04190bf14e208445b24083830e061453685430a7e0d4c1a881c30e8e1d3c3a587610efa20241d683910452061c0c28a6d116a0f541a98345031616cc7cd8a830b8629c410d8041010502060408187030a016402e818b021a042c53f8109018203fa0a1c56b0ae62a1431a925481ff06140c3818904ea42fc538818316b22d5c02180ff0dfe1c4c0a182dd16bd043651a810d14710206230839900b2061c0c284c922a629ec1c98b63031606140c3885b00820204376871517062e9c16e814290b708445cd44c980ba042e19a810502f1017602c8189030e061452a833500ba05e40c3818900b2221c444818514aa042c02e8011007209d45b28b87030646645d4418384222e7202ec18703120164443818b1456061452a88890112410402e40958a5a05f202ec187031201640c28a55066a05f40c38189030a14b452a405980ba0cd402c8095021605f42a3815b06c20a5204ac05d066a016404a831103060adc1b684c9017605fc2a3815a8993218402e83110312062c7e1833503060adc1b688dd1f82225a04ac86100b23234475889f1126218402e83350312062c18582950992216c42c8897012a3faa264c89310c2132402e48eb9126218402c805d066a06240c588eb06c60c2c85f88970192152c0bf48eb90c2016464648dd848600ba44fc861057200d2264c08f011206240fcc0f903f213240084897946228bc0ea8a329127218402c805d066a060c18a8fc106ce07fa446c1c310c71d44416486180ba20c608282bb066a0a5202cc05d066a01643eac2bb01b7041414a405980ba0cd40c4818b00b202d4022885b005e2164008810b02fa14ac4188fbe80b3017406d8fc300b201840608335031205e408590bf01f207e482184c99122075444a41f99126075444b40f9913a227c00840db80ba0cd40c481830316411c0178a2f20c228c40ea8fc31465035612581fe80bb03e406d805d030a035446e8863062a092c03081fe80bb036c02e8189031606145168a5d00c202ec1c040db81f206240c281f901ba222c44680da83f303e402e8189031606140fc80b50faa28b20fcc0f900ba218406a80df10c602f40fc84c890c7062c0c2885f10c60042264c185071e132447588ed06fa2424485801091db244c487801091d72414483801090c303e40c281891f86298c0ea8a5f14c222344458feb106241e452d40f980ba06240c1818b030a001c02280f910c228b405d808b14be0754531830b1cee4172430c2bb02464862264cb5103de2e3a07cc05d008a06240c5818501f228b451f8315099103e602e8045017603e41c0c31503fd03e60c4818514ba00b407c41f98a0e0f3406f838c81f306140c48a5d007209d407c812316e503e60c28abd11e23edc5c88185031229740cc80dd158901760c28275210a01740fc802d0246037406f83810072016407c88f115922b34430838f15960df45a88b71171e00647db4861882a2a3c1b180c881f3061407c81ef169a218455f88f9032e3eda430c185032a066c4758fb681f3061c0c5818516fe2d745b7886101f10e0602e908503f200b406e80df01aa048c0c2827511ba23cc1b78377122623b448388fb032a2dfc5b78b8f00860e047db48f3830a017484281f901aa237401680dd02460aec00888f711d2089c0ca905f16fe2e3416e838291bb23bc4798010870723fc481801083f3) (ReplayFast.packedGroup 6 0x180c270820315b201941ae82410492217445e88b90316102c37088d70f560d0c14b860d11811eae2a786310cc51cd612685a515b1042608487350a0e13e446d4735861e0ecc301804b09c205a40ab87e911a623342c587351191042618783b30c06012c270814b0212288450684f913e205a43f4858b13ba1cd6253837d0fee10fc3e487aa82d3158c39a82028213052c025854704f2432c2c5871f04062b6437187e906ba092c120824d09f221fc4ba8a1b21b601cc03b817f1231012e187854709c2158c024903f040603540ff858b06ba08ac1b3824d04e6180c34f85a90a0e13e41da804b1436288443f830508161a5442082e7101643f40b485d480970c3c024903f01aa080c2c581ff06ba0904126836704e6180c34f85630b52141c27c83b50766003407385652472079c12f804b0b32250c506897b021226ac306c1a50c191b86287841d093e1b843ee460d8aca003491c856305ce43f43fe410992f6221400482270212041450b809b1246107403b8d048097159400692390ac604e4173887121fa012c45a43b591b6239445c88e111d62b0c420880b220e23221d9c56309fe140430683b300920ed4101830f0e6b16a412681fe87670ecc22d873491db007c08f48b5827204dc57588511f750ece28184ff0b160ecc455c7e904051cd607084f70e6a140c28084ff0ac6002400688b50b5e0c3c81b904b06b60a8416182b711da23cc47888ab1162432c39088430a62199c33488fb85d203e2479ca1d1452432c39088430a62199c33482e9138523c627085650ac612c4478894311e623e6173868091e7288417489c516021ff417b81b5215923c62a384e1060a432c856871d0e421c2c421811d0a6203bc33382e902fa23c44d280f1123123c6333866916021ff40da893091db138446d88e5110e22e447188eb11da20fc34982f905ce230a476c4b10e16048401588c891d7199c33482e9118522d628184ff19a21fa6004806b252e01ba39ac565230118362a8854706550ed62b1850109fe16bc1d988b5129e3a6428188bb00aa13dc4ac843304be138476f8f131e720ed40d187370e6a3fcc7e587e908b63e0c22480e114f23dbc448860d0c26143c20f460f8aca158c65a8cad1ae6295c51d8cd7059a1a021d9c503116a22ec280895f060a1b0c27b895909fe253c004806f04be15442a3845b06561124070889111d632546698cb5199a32b430783b3094a41aa475c5650ac60edc02a8ef91cfe3cf451d8685059a1a047a048b58012140c27f806f0a0222d40fa88c783e2325245ac5630b5e0024037889f99a2225e0f78e98912707bc580488991ca164c466432f865e415242dc00d250a0e7425a84b708fe11f44ae894d11220a6c4a4885b006a00c41278861839a0afc880485b839e24a42b9802b108f307c62d828518612026159856f0c8d1fe611f80b08faf002c004901c8fa706b480981008f67033c4dd47a788d21dbc7f991308f4b3e0c1328e988f432ff46238c0b18963f9c617479398b2303c1328c308efb148c1c5840d0ab51d862168ae108611b4e36981e283270dec0c9433589661242064c52b01221044546817f06b20d6c1ae83350196032485247519c960b7c711474f84221f4a064c411019603243a7841107d91d3e09180cf0e9e055c07280e708b609ca3a7c12308fe115c42380308e9706a480183968e8f27244e585688e270c1c1b6402180421e4a195c0210655040e01081028dff00845d946fb8042231a31ac0211ced0f2601083c887cb00841f241fd804207f2228c02108a118be01092628ab700848a84559804245e22a9c02120e114e601087a488af00842ad436d80420db21afd169240645821a8c06508ad06461bb859c80e321bc0d2886a804300840c8835e804315642a98071079a0f2c1a886350c5e00820c9c6012061063e1ba910e80e32ec4038801d00362d3c0c9818f0a7101c61b88193031e0d440388b53221d1bb610889448c6b0024567462f80162b3a0c8c0d1032106760db819c8b7b06b480183948a9b0dcc2a1c6d903510d961b2900e8a7f00740d0453986a201c20c8c18f032211340734533810a408c0d444d1802a06d47de44c988722aea229c4b107b70ad432283c7a31620aa1d6c5870e590dae1b58b1b01e62b6a1b5c0f501e22bca1b4d14306cb3e848ac435f8a9a0d942a9835f07590d461a8836b06ca07fc1008193031e01ac004800b004300842c38569004215342a9860109ae0da21d7c1cb0afd00862a6855309b600821a8c35106d60d9410081ff078e2ec21d6c2e7210106ee073825f086606ea175c25703590086010836506be0baa1a8c3b106ca0dac10085a506a10da61b2835f07590d460f3836906a10eb6173802086d3064c0c8803086a32d045c9836906d6072c5cf9095075615fc5dc434580023e8a195c45308b2156a14ec4b922590a661d485770ff20e52135c3a5151108963319255038712e42164143896e12ec216410d849e0332085c2e305be37f2081c4b30a02156a07fc335022605ea06dc11302f9035e31d86bc811b19e41a7408b8546095c1354083895a00a42b986fb0161020671a8bab1ea1017627287870fae134202cc05d0576016419a80da80b3020402e8059030e062c0c28a35116e22cc041808b011a004205dc3930759023608183331e11020e0c38059030a)) (q (ReplayFast.packedGroup 6 0x23cc399889719c504de09b8896878b19a44f5413783ee164c58089ea80ab0d0c02583b30aa2159400680090ac6039c160827306c60c1c02a868109f201bc2d7813712be28344f889c50f56164451385f10b8207544bd41378012012c2b183b3001a039c1608273060e15941a180550d0213e403787e305e20d8c1ac85510a8e138409b88430e42432c0a78109087e015c4d88875026603341e28908887f15442a3894b10d204cc06688ef078b048c0be41378ac6012c1a183b3001a039c1608273060e159402a868109f216bc33387e306c615442a785310aae0f144a789550b1a18144ad895d026e17c21e2c5510a9e164c2c789e513da18142f889ef026f1a9c33040558fc604dc1d9800d01ce0b04139830705e20d8c1ac83430096138402a9053078a0e3c1e18a2112b226e4361890310fe013c87687f30e4222d442188ea80ab1f8c0c381370766003407382c104e60c1c178836306b20d0c025854f0a8e13842b2800900aa48e427c8a2112b2281c4dc86c3102601241e48069218e1c8c455891902661d443e48ad5087e10e43428e309157151c270817d02fe024408389f9141e19044ea48138d86151c270890310fe013c11b90ed0e42210c4558907026624640be8123020a072c4d2893d063e0a944094907990210e46424903830e15442a384e1019a048c016829502fa24f44d28919046a0c7c1528819826602a202ac3b3001a039c1608273060e0d0c025800900de206402a88f303ea23c647888b491e727142c989b091e307c416f8c8e91d71a1445548b583e2327a455c69105be32c202ac81900960d0c004806f0fc60ecc12f894f12be255402a88ab06fa2532455ccbd0d0a330202ac94f076e01547a08ef914ae39fa40cc56300960d0c2d783b3001a039c1608273060e20644a78955129625341be8f4905be3bfa40cc56300960d0c2d7800900de0ecc3f1800d01ce0b04139830706c60d642a78819136226d402b8ce3197232bc65387330872198466d9251052a31ec1418994903315442a387f3009e015c43a80cd0e6a048c099817d12111fce67382df195d1f8e09b83b3001a039c1608273060e0d0c02580090ac622ec46d88d3118613e403785af11121eac34cc6990e691eae82984d3112e338c65c843919b51cd63068e048d33225c67382e1195d13ee03b88bc826f0ecc00680e7058209cc18382f106c60d641a1804b0aa2151c27085650012158c260842f0a161a0409b858b15720f0c5808b6d09f622ec47288d311861cd43618669027e1a4c459884502fa048c08281cb019a230445c885d063e47c227dc56507660034260842f0ac60b04139830706861a042a780090a8e1ff4580804b0b562ae42c5836306b21a6438e894b0e6a13ec56985db0d7d1cd6720843903de321238ec1390e3e10e43a84699941a26d4878866922b904de00683b301ce0b0413983070982158c2b283430d020d8c1ac804b0a8e1a6438e813712aa28344da81390cd21f2209bc54f058219842b18273060e15941a184c10d020ecc006842f026e271409c8751083a1eaa09bc54f058219842b18273060e15941a184c10d020ecc006842f06c60d64025854700121cd44a588510fc604dc09a838302fa048c08281cb132a24c458087fd032e069480347e38f922b5421f86310d0a26dc20e8e468e6b159400684c1085e04e438f86690ea210e41c68e328e3b003426085630aca1a0421780e71176239446988c30cd21f2409f88b302fa048c08381cb11ae22e420e8eeb1d4a06d46294699801a0ecc07382c104e60d0c34c871d11c6239430288d28e3b0ecc1a183070e66158c2b284c10d02003421782f106c60d6402585510a8e061c09c90f10e3a1c84412873512be28a450686c509521af43128751083a285c92389ab05520c7c1ab8647047215ac2fa8a268f93394c0f88e088e6b19a47298e0903e22554302895c8e6727144e1860513691a6600683b301ce0b04139830706860d8c1ac804b0a8e1a6238fc1391cb60b7c7124699801a13042b185650d0210bc0738b010ffa390427d88bb11ca230c33481f11f2d13ee0068009026a04e41c1817d0246041c08281cb138a270c4da89b7132a24c420e82a9036e206221fc1f11ca10d0e1d9800d062614241a187e304e50d0e27d85050aca0ecc006842f0a12012c12f84e10c06185c34f869906860024037838f05da2c043fe8b6d0e3e183421f8733119110fe18081391362270c4da8057095210fc863471f8e3e22ea399c8d306fa233238fc95512ba252c25490f1087f10fc38e460d83de07c4643443f904a0dc490882b3036e19221a1c959143a281c4f588db060212a402b90c70e3a1f2421f837d13a904260278051129d012e084804b0a0a142434f88aa82130c3c1d9800d206e0d9c160873303fd012e18783b30212130402587f302d1012e187854f0a8e012c56c83c903fd012e1a181870e6a0ecc18785650c3a0b0c08486030096153c270835d0456092c124860d0afe198c38f8a0d144e1b1c20586e10f5718c450b471fa1961c7c39086e31086155c333866905d224c44df89af081600a4059460d910a432c39088430aae199c33482e910e10ed600e859486871cd428381090982180c187854f0a8e0d0c2c583c9207e07fc1ae83b48687141c39a88e111ca1b0c1d988d3061e159430e82c30212) (q (ReplayFast.packedGroup 6 0xd840e6856b05ae17443ed85b3044222f21a1c04b117e04dc47282ff11c20154270800d01ca03ac22d82c509ee236c1a182ed118619a479182651f2d0d0e466840311ca159400485630cce1a043498331108218bc1b6806f1176090c0f788bd1dba329a02ac04b001a015428080ea85ab0c5c2d1820f849a080209bc5010ea10156025834305aa01544c988bf125a0c140c381b1036606dc09b82ed0096264c36184e10cce1a4c1988841108a202c3f7820f12c208842d985c10ba6263a09bc35d0b31015616a875109ee13fc2b1834300aa06c40d981b7032a131c2d7895f1176253c4ac8187066204dc2ccc36305cd04de17f86c30aa2138419881370b6616644ad85c10b7e25144a88211041e14441fc87ef0f6e0f622ccc5b305fe174c16bc80710761a541328f12826f17c4110895b128a100c10990e480ab04dc02a82d7098f0c2495d42d78012158c2d7806f195d015602481ef00aa24a216ac75109ee0d0c02585650ac61a0416a892d128622e4498893d027219a4714813784ca04da16ac00909ee158c2b2868109fe012c0d881b305aa16bc03782d7032a131c4a542d792fe251c0f787f285ab06cc0d884f7009613842cc8993117e25fc182871905aa0b5a2ccc4ff09ee06c40d98199098e271446189b913620bfc2cc82651c42214455a4599830e1b0c2a884e1001a002434a82790b3221140248051026a1fbc4388383041e43fc0478964898f13dc2b185650d02138417982d704ca0b7416f845b1cb50b5e2b185650d020b5c26386c30e32236c3348693175e46f238cc6c3030e1e0441d90190a620b8c0a744c791ca28840c3813921e22e0481742d987f20f6216bc2d705b238a21e2c3c3071d0ece1208220826f250c45c813704f20b7402481ef126224a40d3c309034e0b9a1a1c04b06861cd41d9845b1dc50ece76f85630e3216bc75981e700960b7413283b312fe012402a4343809615942b18343078a131c38c816906121d4427b86811c36382c16f875984ca25fa3a8c04b0e6b003407547198096142e0068494898f012c2b184c703de251c4af82650c163ae44aa84ff0b5d131e025800d0ac6329c2d7849589fe03aa1e2ce130092153c2a38009079201bc0f38e0b0767012c2708265132622fc18290c70e42210c29882df0ece1d640f1434380960034075845b1c2d015618481688097158c02a83c50a16012a09bc9430b3222e2076c9430b1e24fa025c3b3098e0b8c1e284f906860ecc2638669026e236c02580ed00aa180c24a858b0b3112560248494898f0f1427c80ed05da012c00685652472131a24ac1f50e690ece076804b001a0f1427c82ed0aca48e41d98495098f224c4dc449583de0b7473d43b383de38221a1c343076628341e284f91442003409b82ed0aca48e44e288e502721d4420e8a1701da012c02788850092015430e85510a9e151c31892470d7a0d3c24a835d021e048c066404b801a04dc1e284f905da03b42b2923906860ecc02a861d0a9e151c270804b11ca28344e28a21060204e40a887510f921c64263841d0e4a285c31884950d7a0d3c077831d02de248a025c04b001a04dc1e284f905da03b42b292390a9e151c46188db0cd21f243d583c916020b740f88f228f930f14076854f0a8e1f241e48c8a80971f8c45a800d026e0f1427c82ed01da159491c83430766015430e82c30c06012c13882790b16163c47589b903e22c02475c0090cd2286c48c81330e6601a4129836d067607544ba48b58fc600241e284f901da15941a183b300aa187416186030aa2151c13882790b16163c4758669116a286a475c00905da15941a183b300aa187416185510a8e26fc45ad277069e0cf476a836d0d7e49ac12985bf013d1f8e076830300aa180c270911c81db0f1427c813700aa180c1a1804b12be1f8c07648aba1aa155a3f1c3c500aa158c285d0fd060e4aea076c0ed05da252a076c959117619a42ab80ed10850f161a1804b0766158c1c785af078a142c4a7894b0fc622ac78982dd1c7922ae1db8ef910270b7471647e380960d0c285895f026e22ec18283c51296002403780550c0613843d5866722391eae3d58cb305ba322a3d5c2e305be31fa285c3c50ac6012c1a185af001204dc037850b11ca27c44e28057118e1a62399c60d18f91a6630787348a170f142b1804b068616bc004813700de142c4d887330d321ccc1e2850b026e0024025806f03ea23c44d84733878a142c4d88137119a13841a180550c060024025806f0ac616bc18186670aae210c390873303ea431a399c7350266242493b860f021221d404781d512d1183e16e8cae8a17158c02583430b5e002409b806f0b26227a1e2c3c505d910fe2c98598878b0d0c1d981370cfe142a09bc3430766012c12f83110a0e13f40ab92bb0ac616bc2b28681026e252c479889e826f1594006842f0ac616bc1c7813712be183c1e241378ac616bc2b2800d085e0e3c21f8137078910fe2b2800d085e0e3c424895916023f245b640558686012c1d9825f09c21594006856300aa0c4428384fd02ae037413985af085e0d6c15082c3057e0b9c340843f12be256444889551296257449487fd160219a425582f90c0a06dc8d8443f8ac61594340800d085e0e3c21f83c5026e183e510889703ee2c021e2c7f3116a0f14510860f16010f162c983c4887f) (ReplayFast.packedGroup 6 0x3e24ddc903120e234a489c4ab095e2742478c2e911e225f4496897f130200ac45a88d3121606dc1428c5a92170b7c61448f191e224bc499893104ae241c6158c2d074a30c2483cefd07520eac77b4903980a39c41d48e7491e323c44a58995135e06540158c0511e7304c1428c0291e323c4411802b04ae25340ca8af091e322d40ca894911d7095c469cc17036e30c245acc151809224e0998d76909b24ac0ca8944907f0e4c0404823925e00ac4cc47f38a4e12423f3c92f01ea24ea3f1c9510726255a1b5c4970fb61f241b547db8fb6268407889148fb703cc07a88fc8f9337046e883ab17d90dae24b836b1266274c3a88d8b036a2fb23dbc8c911ae0e4c4674781858e0b2401a4767925e1c747fa89a48ea336846d784691b491c7e44781a511291c764a4806111811c66293810f092d168e15c85a28de7094402584b7058a115c2f081cc8c13182415786448887159400684428d0b049c22b4669803a1e62317c2bb0b470cdc14b447b88f605f22ccc6770b51153615b80e88a8f012c284c39d0736148c281c3dd08ad13de00681112386045a26fc565001a10b428d842e898f15940068483073214742184495836a00542a64405880a13c4057869310761bca22dc0df08551166206806c8893003400489b9026a0e0a1ddc4130af50c26006812d01cd07de0ab81f7180e30241d2815883ef055c0de8e61075605664ec856f13ad055e49f89410ada24ca07fc031115e22844478573181e00a442c40ad93fa0e4c4ec405581fe05fa025c1570ac6012c28084ff015a131c2d780551d32012c22c80ad098e012c27f805503ea253c1db8e7e82af0154004804b09fe140c05684c700de3252056c04b089202b20a9c34f067a122c0be40ad8ac6012c28084f700aa159434080ad02a626e2025c04b001a0564025800d01d60154283838f1cfe055c2b1850700aa3a642d485af049a0eec1c041578aca003427e842f0a0e012c31180551d3a3a5c21c89e507760edc64a4153821639ec16e8e08826f00241018309026d02b62b285630d022c0202ac04b0aca00242b180550b16054c0ab80ad03e2251c10181f709ee13fc281806b04960804184897f0d020f1616e82d785be39120fbc0550b16055c02581f1128e0eec10140ad82ae01542c5804b0a0a02b4101894703ee231a0abc04b001a055c02a815304ca15442a382d708b60f141958f3c878b0dc45918e4085af0b5c1ddc04b001a28da16bc05503e2054c132858b0096159495482d707760e3c3118cd3076e3cf21ddc58b25520eec1db845b19a50eee1c5845b1e790b5e025800d05ad054e025800d02a60b5e28081598a1203aa0abc507092902b6004850900de01ac18b80ac82a70154025800d02a603ac0ab81590a0e05a41c782d71df20edc65642d783e2253a0a9c15309ee015422d84491e2e1a145108f0f099a38820a9c05509ee112478781f10aca158c1ba8f1b0d020b347e380431c4104de03580ad8496080202ac56300aa141c28480ad0b5216bc1268157070102b602a85650a06012c28486230776015402581570406251c0f78cd080ab012c00680eb00aa0b5c09b804b015a264c18284e109ee054c263894703de431c39088430a62199c1764153931a264c2b2856312fe1a0409c86691ca5015609b8055009615942b1815309fe16a42d78251098e0f1430f82c70af207321e2c04b015a0b5c09b856302a613fc02a85af03ce13dc4c68993109a06bc2b2897f0d0204e4334871f1c521b2c88c415385ae04dc02580ad132601542a785650ac6188c1e289890c5e09242d181ff0b320d641b081cd02a616a44c184df0bb626444c082210c0a0df44b08ec904263d2a0a9c04b0aca003491c84f902a5168e02589890aca188c4c9854f0a8e158c02483c90b52137c2d1462f809602b44c4856505ae04dc311899300aa153c2b185ab128e137c0f785a39322181413c45998492142e18481fe82a726342b2856312fe1a0438e8b6c815b04dc0258565246a02b409b815307771e947894343805a072a0a9c04b001a158c24a85a8815b0b5c09b805504a202b41a182c5039607344ee802d0ad615e451484ad055e221417e84e1077619244119019218e054c876804913e2257c2d282028777221400482650c12283427f89f100d6014465643438096043600680e4815b0154128804b001a02b42b58598815b0154128804b001a166402a825105ae012c2bc834313b202b41dd883f10821c2c3d6810d0a1627ba086c55109c210041dc804900a2220c086801f005a22bc29dc2ad02410eee87585311412199c27b83bb143902b616b82fd00aa06bc2a884e10a76128425384af142a282445786fb09fe0b1450e89ef0396007c0168883015a14c433383bb8cd20bb44e140ad80a2210442186e30f5a1c8405680b307760544020823702721b4a1a1c2fd09c21f9c1a18843095a12c425487211142274416284ff03962724016815310e50b5e02a804b09c222fc16b813711ca168c2b5857911c623242e9c4ad0685168e02a82d7009609440068599839a0b140724343855e1f9c303903285af012c45f80550a9e151c2b28563026e239416b85a90b5613fc27c83c90492188c46988db03fe182c18486811186390433482dd1e4d0b5e02588bf026e239417f88e100aa138439a84ff119a0d0c201835906c6)))) (q (q (ReplayFast.packedGroup 6 0xbcc478856b202d0ba61b388b5003e032c48580cd14ba14b429287e7047a1b1c2a4850d00e60124045804b0aca003400482c7057a0a841b0836706b6028c11085b30d5a147c35986a105d210c432f856b1396297c4ce89a111fa26943b383fd094a20f252fc1890d8e003400485c7121a0e0c1fe831f202d272e17982ff1389242e52e87e7058e0af4164836106b6297c47889cb0056208c12b890a93970034004836106b6272c44d4a5f86ce22d400f80cb0592297c53188ac94bf194c1b388b5003e032c52e87e701160af41648a5f14c700241b3835b0a5a028c530c5c10441297e2b2800d134e14941cc8113142203d451d851f08621d440da919694bb1f9c16182c914b9244e8578172916b1f9c16182c9116a244c52ec8990056260245ac2c9058e00d43f382c3116a260452e8417131e15fc2b88c4494bb0b2416182c7006a22d44c082bd12fa0fdc3f3836706b621b4524823b20b2088403985b301621be44078f9b0b82263a524c86d130a00244b0809f034a01ec5e84a2f86ce0d6c82c822100e616cc90f491392260b2415e82c70fce28bc2aa808b06c20d6c52d865f11e2095c5244a5b8bc215fa524ca5b005629244d74a5b801a002407c8a498d4e0ba2489c2c9057a0b1c3f38a2f06ce0d6c11089131492293c52a8a57112a22842da8029115a105c42c4a57805627444b384170b6a275a52ac8a500562732527ceef037e39b2524c35b0a96293a517c8231135244e38f81a50056259a45ac54b0fce022c00682bd05920d9c1ad8a49022622d41108a2f1226293e32986c0922720fc37f86590506084c4b148b5801a0b2415e8a490226022c41f85550fce0d841ad89130cbe1e4c37f86590d4e06dc14182e9116a2652489c5550116194c4894a498aaa152c045835b0c622922526c9a723c221ba521c5630bc2172a41fcc17184a099460147e781160d6c52687e70cbe20fc2a58a42945f30445278c348fcf28bc16182c7125a022c15e82c9096a00d43f34a518aaa103c2bf865e949b0b1c1648035145e0b0c163892d01160af41648a4c949f099462f4a4d8c621f9a525c865005e24dc447892f001a002408788e9013a03c403c8bca8fcf223c00681130fce2f945f4826517e928be16382c9058624b415e836106b620fc5258653111e28e4497839b1266009c43284150716241c12b8a2e949720fc2a58a3f01160d6c524c65f14871b04489c5e122f520fe51f82c3058e24b4164888f057a24bc045804b0aca003422b8913107e290c1cc811312761f9c51d851f08621d44523c285148b36cc2348db6948728fc0258a418a4a115a1ecc7b507b120fe1638a3f122618c449b804b08ae1594006839912761aa428f8933127a10c441f4a3f801a0b0c14e4a3b9b7a36641328df89473104451bc86511e7009c49948a3926a24fc43280090ac601b449485ad00a616445e446e593a221bc4cc89a7047612bc2b88c0f032a2524930908e8d130a1c1418c268cb319645f9426d84da211c32ccbe5036e2f9a136c8f104da361c327c1bf1b4d09b60da88f28117022c3c0864f0cb2196c16382c3057a0b24150835b0dca244c208840f0d1209b44e88981131e228c4be49138096154a136c35b0cb6193c2a5826d0a8e1b02451c571108d09b632c878106b60a8416482bd05860b1c32d864f01161b94208868913a21bfc206838b0d2a098c13646959826300c469828513311a26045840d08220fdc1648695114509b6327835b0a961b042d9808b239a10341c5840f08221e0432c8603057a0a84136864f0cb61294257891313a6113c881426d93a20484384870d2092202c136868913323e6c4d3468993a2211c47581b710e6259c59f83250d111b96025892f111e24b40c485530a524734360841107ba103c206892b10ca24cc49f838b064a08c4257802711a61b1c4238a2b04c61b92479c1bd050a3aaa478caf1036a06fc75b408b801a0b0c164836106ce23c40458859114a0ffc34a88a311e622440ff806701c9240e01488a091e70b2404588f110b20b1c44782c311320af444d87810c9e19640ca839b114200a447989028d2b0b24163888f0586226415e889b0c06003434a861501d11a5642c823b03160a841b0836711621b0c17f84f1146a224410081ff0b16012434a8841108a1b8c3f780af064a01cc82c8894946b0ec4004856303ce0654029859300da16bc64c4a33933a261412b89b2946306dc605408b83a2022a515cc2b074a30b2475c1b718320e9460d48d398122bdc60346ff91a63012045c18911e21e0432786590cb6180c00682c705860af416482a106c20d6c07486151456022c4e886ff133226044ee88730d8608ec475890b85ce26ba475c8eb04cd1bfe4e8804b001a0394074839b0aca158c25789bb05ce056c02486ff0d02242c43889b307fe4312485c90b05ba22d40db8bfe811724bc49689331286219425782ff004e04843849049011628be173893094570034074844f0736152c248811301b61f6c1b58bef13a224dc499839312752746012802b10e523c63c0864f0cb2196c00682c705860af4164836106ce0d6c07480e5089e117430a839b13a228ac2a58417082a0e6c2b185a9040223c42b2856311f228b602584d6945715942b180cd00c20b9c47886ff0d01274644d8899111e0034004839b114226ec4e5c25705ce) (ReplayFast.packedGroup 6 0x1d525c9c041042e3c0a5c8c5ff08612e3e00e8d86918b011405a8ab68667090c1998220916b17e42b1804b071a0f3c1e684350d2e155420684130c3a22d42d588c50cc52e3602091da97070dec2ff91ec822b05fc08a4b8188121e1a5aac39300f235423e4c3930f9112ae2558b5521d52dfe1bc809107d9277e465827913bd140630a850108bd2dce35486ad0cc60d9c2f946178626185a525c195161d28de08c8a3714952dc612881cc961f2dbc46983ab074e3a3229dc235045e2c3a255c4ab0a752dbe6038e81037a39825b2cbbf178e06dc5e04a67894e12bc5334a978c2a2a5a164c4bd0592198a3f2c40109d61f925b1c3a517d52c3668881b517a92c2e5848a4f18452c260da81b718ad22ae4638cd08d471a8c27284eb16191a8e58584e31611099e0ca82668b3714142cd86a28c2f0b0c30b827282a322ac0a84b61896a2a02249c54b0aaa124a5afc41308ad2d761e183bd08ad2c1e2b5863f036e197c0e78b0696b3112c46f44458906111422b4611846e1842228c38d098a104c22845038246043a1f1c3e30a052d5e2368ffb22d12aa62088aa895c3131420b833d08ae0db41388ae090c715cc256883f10c6438240fd11702021c16382881e96a72b0c61880fb17e52d467d380cb082a16b25a7c04522e52d3614587d29697010c8aa475f8aaa1d7a3bdc15d08c2045a172c2f304ae18b43bd82e4968f0a9c07a811c968304d40a74b3f846e13d43084635860e18d258dc51d081a115a57bc3750d992bce291855a95e3121c1ce4ae18c9617dc91e85010c3d0e8625c83a095b70d641b1821e95af01047f4465b8bf2196c22a917095ab0e743be839a9553024c5544ad3856e0a5c1ac8272959f093c0634acd80420a4431d4acb87160e34206832a95932fe41328c00958b048c21887b30112148402a4ac395860e948d24ac397f638da1c2d12321160e1255fc12301d2039c1888273057e00d255ecad701d12aee1b1836704e52ae60db853e956b30341328c50951f2a3c6f284891eb52a3e243848b1b992a368e480e6951312dc0734a85817a0272541c5fb23f529fe8cd8398812b0cf404a4a7d8ff60c8c28b80f30e0e1c940b74a7b84a20ae41b64611a1da013c3084a758d860c8c8df4a738266053a147c2a5034a0a3a538c4090e99060e1fd8182911b15bc446880894df441c0148571168d29b616281ca9227028403f83291225054627a830502a1298e193851902e5297e01382a7095e047a52ec33b0d7929462d492af0b590b1e2bd857f058e45341ce4a49a52643742d84a3f801e14ac2918110945f17ec22790b49397061c27a91e30a611f96253837d0fc9242e18c8a8e920715b4849818c907f0abc32447f9847e15b480b47e7820e05f2328c65108ad1e2e16f8f328f030d8c1ac86bf0d3a17c23b3c65708ad18363068c7d03ea38123a6c077046202c238ec0f1054e047a304c4a90c110ffe0c283ff00f21b9238bc41d0a1e1a1a372c51921651a8609985170f151a2616484bd025d0d4620a83508cdf12f416486608807100c2ea41838a2a060a32ec18909621eba32ac6312299194e28b80f7253916c620587f888430ba474781f519250ba60f881ef198d0af6079811e853b102415691f8838b0ec42c9837d0b620e3c65c408b9f963fc441a825b0842182c3374017802e006c5df4021804214a4045417784ca262a045c2c3057a022c4be82c9113600843f3804b001a0b1c150836106ce00d414e845707ee1044207857f0dc9022e01087e70116012c16382c3057a0b2451f845707ee1044207840d14a200d42bf838b029605dc436898f038a15c44c041c58476307c51781a512c105de37f804b001a20fc14180e90cb2117c2458112829727443b340718d121bfa010c7e70096003415e82c9116a0ba403880210f021bfc0a584570caa12d434481130cb1052e17480710fce1e0437f802101160b0c15e82c90d4219641cd8283107e306c44c876901e2149c47b402185d2022c16382c3057a0b244be871705920b1c01a82bd133a0b0c4be807105d21f9c045804b001a0b243c981b701d20e6c4cc8c0911a60e4c1c5844d00422682038c2e9116a1f9c025800d058e0b0c15e82c905420d9c2b5865d0ca6115c03886a102ee00d4066883d113625f44cc84af01ca04840a5870d0e3a1d340ca8235038920f641e917f17ed23ee11e823512b505de174808b058e0b0c15e82c902ee25f438bc035107d05de03888b50096197422b865305d20b1c15e82c906ce00d40bb41f9801a00240fc46a1801a043c293811282ef00340658c170d122f9c0bb810e80e322d4025865d08ae194c17487e70116002416382c3057a0b240178071182e20fc4be8a490d12416438b8be680e322d4025865d08ae1a84038483d8d120a2c61b40718fce0af482c8071057a1f9c82c871f05920b1c286802f0ad60ba404582c305420d841b383ff107a25f44b1807b17c22f3c1328bd2907b08ec52481a512ce12bc090908f0e1a01243a681ff109a071238fc99d034a25aa286c71f11350ba645a87e700960b2451f845705d214343b3c90310b11a86004852d0139143645a804b147e115c17489d10fcd0ba61b388b5003e032c52e87e7001a002415e82c905420d841ad890b05d2226c45283fd0a5a028c4458221030a16cc28686ad11f5143611e8257063e)) (q (ReplayFast.packedGroup 6 0x183417b82f505f2235c4ab8a1703fe018416a802f0afa09b236bc22f047a25c45308a108c1b12c4362929a8c17107c4548021142a1b141b3835b122a05dc4db832305e6182c14d82b90c4a1a9c49d822112e208bc0b2857313a5182e12f841f1152008450a8177136e15944d087db0c76095c1058677142e150630f9272883f008450a8177136e159415d82c1134218ec4c58257041619dc50b861f0c0e36ec106cebd05163c92105c9b7122a283c09f8e271aee0a2c70541778cf2285c0bb820d0ed61f6c454820b00420b0436b420b82ee19e450b820d0ed61f6c4548603122a0cc433f8a0f041600342b2843100962b1c4c5860b0c0e280c50a84b908be19bc1c586a908ae05141de83bf0c1a255a106c915066219fc507820b0a2619e450b84e70cce107c50a8021052a2684193905513160bfc151820c883f05dc48a83310cfe283c10585130cf2285c27386670a8226843ed8327055222a4429820d05fe0c144c580dd11ad083636181850d2220e442287250fde05c41158073041a107a429c6c3030a0b04162898b12760bfc3488839108a1c943f78171045e08d4039897102c2255a2a0c679142e1b0c19881850536089c14a82b90c4a1a9c31a822105420aec49d898b12e222a417f8329045e41942a0476b8536089c31986350daf2854303898a841704d4173830b11ad05de48a820b134205dc6da420b8cfe283c33c8a1709ce0cc40c285650cce0a6c11382950c661a9c31a8221054228544c5861f12e2181c17f83290ed636b20bbc32704ea19fc5078679142e139c006856508620cc40c288530cce2ecc0bb827704161b5c4c58a3b05fe1a9c3b582650c1643046c7476b8d861a446f9884504261fbc4b8822b04411b5e2b28ac700420b0415f863b142a22a449d8d99036e00da105c513142e139c10590551315082e3018a170d8606142b2825f05fe187c34880211072211439287ef02e608ac1058073083f0db456d897082ef00342b2867f086219e41668daf1b0e369431d802102ee107c12f86d70c4505de6c38dad158e05da20fc25b0ede1dac7f98faf083e4ad4219842b1b512ece1428da2976336cc1458eb08eeb180c30a861901be285c4c588d705460bfc3ba85568f3f0034093811086ff00244e989f5072e1034208879f0716279c04d900906fe082427b8db122c23aba5d7c043031d2eb607b82dd136d2eae1328644973f15648ba4b9d865a2b6c1734b8185ba360a581c0df0221292e1be84348a6b14d494e4a3d89420e4c1fd92b70f09164e2c88593144d28165028968946b24fc4eb895b1496263a50cc2131a4928164958961128a21ac51a897a876f35b463883b71a85129e25384a1140527a61f0845693bf13c427988e4938f0edc4638b65135b00a44344449889204e40998918924f0034073461189e618422efc8810ada220a265c6c70d8a288a21acb0f086a06fc0da8ec4886b234c61d442b8bf21a5c21a861d0586177c18784cb085609341b683310b0e1a5c2fc88e70d561abc46c86570bce2e7246cc5f30aaa198a469c8eb11a514e6292921688571a5c2fc861d085610d42ef853911b1239e28f86808a73195c34b85870a7216a246cc57f085522d60c2818b147913e619e80a288571a5c21584350bf2187490a88b5086a177c2fc86970c3a0b0c85a84f8916b17e434b861d086a0b0c21586630a92161c2d484cb0bbe0cc40fe86c1116a47b246ac14b0cb122de1438b02885710d42fc86970c3a0b0c2ef842b061e1d9e355836c89fb34f403e8d54885717e434b861d0b0e16a426584fd0d0243f495f851f0c6210aa389c8e10f6e232445e88cf0b6a15c47b146e180ee3592346c9a5133e154627186e08a9f057423087db01ee226a27ec54f0bbd132e21a85df0bf21a5c30e82c306f6132c27e84f88a9f0d740a244f98b0e1a0428f84d70a9e154427c86630b521a9c329c24d0be513f621a85df061e4aea265c5f90d2e10d430e82c30bbe0c3c3b3824d06da0cc421a85df061e1d9c12685f90d2e187416181ff00920db418e85e70bb6169432b8ed506f60de42c3858b0c06199c34091910a3e132c8818af90e26138427e89df0ca6245c4f48a19140a27dc0c285190d861f92329c9df0942194c45b81850d19194e13c89c7135a249c17b81330ca5232e0c584a117011d9e2bf85df0d2e161c2d485f90c3a195c21a85398a7240fc35883c88e271d9c2f9468d91aa239c46c88cb11a21b0c276868d0a2a0fec8f146e789f2146c22b45df9746161c34b85ab082617e430e87130bbe3b542ed8657254e13e422b45df973e0dec5d185df09f2135a2efcba30b0e1a5c2d584130bf2187421a82c3255a0c1c198836d0bbe1b9a5b9cb0f11d6307a389cba30b0e1a5c2d584130bf218745b985870d2e16ac2fc861d086a0b0c2f4851f255a1ac43894ba788da0a2c4d04b9f9746161c34b85ab082617e430e8435058615a40258b9f255a0cc4183836d0bd2177c5b984570c9a4a9a5b9c54916e52e7e2fc85870ad2012c2fc858717461a5c2d584130c3a10d4161851f08ae195c3268b9f0d5e177c138836c973f39542f94b9d88ae012c2b446e78dce17ca2ecc239080e17625b7c02b16de30ec0db8c18878f36143538d7e806f00dc25883c69737113c0744b9998c607d468c47558c6649b2339c6750ce516e656b82170b72) (q (ReplayFast.packedGroup 6 0x33e215ec00906d509ee0bb81a9044a02a4105800d022e012c2b2827b073a115c2a9851f08621d446f28a45050a267415e899886d70884111824501390af61c98dcc84f7008400684b90cae2af2112c04b0aca1aa4328863a835302a40bb800d009615940d48021044a1aa422b864d07422af2112c0210416003408b8565044a198c1ce84b90ea20e3496181cf042a09ec499890717d109ee0e78215125e223c499883d050a0dac1d38dc8835302a40bb820b001a045c2b2863b04f606a40e7892f11d2250444783270946189c1548bf71b5e366415e870702390af628b87250f6205cc23a8041042212520d4c1770152082c00681171b46007c13d856502ee18ec054820b001a045c20f84a71b7a37c41ce80350062375c12781cd06b60a8415f82bd094a047c387882b0c1606a44d48bab12f9182e48f8bab11ed0af64508393074a22946e48529159506a628b827d094a0af4383872502e601cc10881a9043e25e22a7c173251a01e444a91cd114906a613b827d0e0e1c3c392882b02e605bc322821105ba09940d48fdd04b5129e0bb827b083e02a4105800d022e0e7401a8031049e073415f84a71b6611a46db8541a2ea110c2ac44a780120a1447e889b135226644be8265100215b44d38aa70b8216fc4b180a3133a01fc558441f803e159431d80a90416003408b8d991b12364414288fd113626a44978517094a0ad415e863f0e0e365c392841f049e07341ce82bf2242187c6c7867722e9107e47e800910de4a344b1833b239a090c04e821e84f705dc054820b001a045c0d7826d806a085632c821504d9082e2a787db111505de054804b001a0cdc0bb83670542008415c82b70576044414d86250d521a9c22b82210b0212742f9820b006a059613d8b0b02ca196410ac1b50c9d059659e84cb078e08bc1098215083e03cc48f88f7123a15bc75b826302c9107e2658899115e22b42b788091d6e20b413187ee878f23d4079889484f709b41e380f3123e23d413d891c878f22bc456889504f715bc75482131cd109b632c8d87037a3642105c8e9111e03cc447894102ae00da0bbc3370096003414a829702221aa434240a980960034054811702220cdc15d82970d5205dc3cf845682ef00340548117066e044415d82970d4e05dc48a8337052e18943198a15041625c419483f70d8a0614136836d03960bc449d82b30dae1b743f786e3105a160413d8a11031a274a13dcaa710f6274c014874c84db25c4136827b12760f1c20f85eb0af9107e1678211042e293a167c2cf037a06fc68643c7801202fc04d437f8422085c77742cf9a2e06d4693427b86c625c448a80090ac629ec1278249039e284443d809b12ae0eec03b89e70b5a01b42c8805318dd09b61b1826d14f615ec0e7426d92e20e7448a8009127609b42f5840f0826274c4fa80a30716234c03f8bda84db24ec50a8a110afa15bc62b820d8426307a105c3f704ea0024104822306660884122824700e6027449d822b10f628444e983d50566020c2568029105e22320e1c1c30416347a0e1c211042e3aea0d8c00906fd05de3d980a8829f070c11040a9922a06140258565001a158c0bb89b704da06c435486ab0d4e0a544d0863b015203c445484bd0d120e7422b83f7041a0a0c12b8bad13160b3c30b80e101ba1a0450b842d1406235c26086c309da3844706814f1ffe2ba480c8519094e1e1a106c009041a3aec13d822112e2085c68f837f817a026a13dcebb001203140e1809b12e2085c68f420d922a03c44548009041a08844b881a50422084c49d90e71a71083600480c5038625c404d82110417084c69c41c3818a090c01940a984da06c4355829513421a9c48a8177136e0c8c0548d891b3a36e4109897104420ecc1218245048e255c49d887b142207c40f682a5036e119a054c177136e0b740bb89b70aca06c413686ab052a18ec4d082571316185c50b82f90d861a9c48a8323030a199c6ba82770386235c1e384f5042625c4110822b0151070e0c2831104e60db407186030456280c2768a74836305dc4db8667053626841068a15041619dc2a081b105ba107a0d8c66702ee083450a820b0cee15044db8a1705f21b0c1ce84c1053626841368915064606142b18dbd1b1236746d9827b1aee04cc46b837f03861c943bf822b03d206c44ab893b10660c5410081cd0af216a21bfc073042225c419d91cd043e09144fa807910f5070e0218dbd0536268448a804b0aca00346778a6313ea1e64800837f0aa6070c6db4541936e285c17c829b134224542b280f1115219bc30185410eea280c31184ed01ba1a4446b8843026648b22a0c915053626841418287175a3862105c29b134226dc48a8a0f04161dac305420d853626841368177136e24542a0820d0cee283c105876b827e47f2106c63d053626844db8565142e1dac4c5861f04ae181c106476b942e245414d89a101e222a431e89b70aca03843068a030c3a235c302813323fa38922a0c63d04da05dc4db89150c1619dc3b585410c1a224c46b4541942e18f42b2854113151dae14d89a1136e245412b898b0c1a235c099841e8c1b159418890a104e5182e14d89a1136e2454507820b027e107e6ba82851b0509b648a8177136e0c8c0c2856506b60d9c1b082a10042285420f88a90c16262c15b82bf13421f6c31d893b0dae) (ReplayFast.packedGroup 6 0x89c31d43338012026c20880a282c701740a1816304f7045c11141638152128c0b1850f025a158c2b283310cf201740a1839d0a960fdc13d8333081a104c1dd85cb09721b04273863b044e0a5415c863505420aec01a8165111e055c345433389461b1428789f1121237944b484e7030a1a9c1948229216601fc4f0427b8152128c36281630aca0cc402e8143073a13946f286a70c7608a414a82b90576160401a821511d224dc2e2892a82c719fc1988679028604b41fb80a91232287451081850a2e1b14251816313d613c43ee8825249a41544c64163815219fc48c8517143a04b4198805d0286103420984a7057a045e3538de480bb050c096839d07ee02a42b2800d0ac6199c077811702220cdc15d82970d4e18cc0b1843100ba1a0413d90550d860ccc48c8a1d131a061428b84a3249a0abc303882b20b61ebc46d84ed01be281a199c3f709ce0ccc2a0818509ce143c36185450fba1c5c3918825068249344c480df117e0c145a0434189ce28244c882ff01be2d044714333923e23dc25182ff249a181c894405d8ac6002419b83f70096199c33c853500ba103c2088229099615ec2a0807301360ccc1d98221029e01b42d683630d4a2a6430185330a1e13a41a08909120a217c47788e90c17014c2a7c02916c913a627484e511990d060c287dd216620941a083230c8a270a299c919137227ac4ac86a111b5017629a800907ee0af40518533082e0b54036805d123227e44ea887f13d625641c9807900a631a202ec009014611c402e891f12122414486885f0d8a13940c58a3c80bb150402e86c5138602b409f8b848a670fdc2658009014611c42a0854f094e01744848905121a247447a84e50b6a2eec51e405d830a01744d989e1027e0c8c27291f480bb0614299896512d204fc02e454f8012028c50e891f12f214cc4fe453587ee1034209841507760af429a8541894612844ec45358996002405184710a82287448f853513f9150600480a308e2129c2a08905121a247442f88f50ada0e4c03d8d4c8a8314d44d9887712d627ec4e6813f00ee15b468345358a662594435813f00f2340a299c185065201fc8598d0309863552253c91913f2275450d84a712e912ee38988b884f715541fb85650ac61a045108a2920aa143c36284a30c3e09ec2068413057a12e213dc923030a012c4f884e50e2e28341c5845e82c704b40b1827a8973248c51489dd13fe289c4bd84a78ada244a238c5170a2a243217bc4ed09e2279213dc54b1459058e33f8677001a045c19b811105760a5c31986a701de050c09680a9083649440b1827b05ee22cc472851711c611cc3d88821249a038445f42f7801a2c0a13dc4a301be238a0b1c0ef073a0fdc0b182f704f6145c099832302de1c9c3e7853508e509ee0c383f7123e248c36284a309ea1a1c28a890d081a103c208822912122474482885f00e616342b6805123c1058e0c388ff1386271428b86c5094613d43434143801a18940a181170c5e04420a1c625025a0e740548565001a0a6c0a1841b22ea10b433f8163041611bc06f827b1762387c47e89950266230213dc28711fa265446081331c69058e31281631b460a146da41778ac6103420785a882c70a6c00488fd132a058c4ce91cd0822258c437809b00ee2ab20b1c8fd0646058c556807f04f5058e47e851700e605cc4cc872709420e4c3e784708287189414d812d073a02a40048563044a0fcc47e814302c611a40bb899d094e02740518415082e02e4528842104062522253ccf3042209ee03c896310de0cec8414177853600248e6841112c6026c1088cf282c7089414d80091b9e26641c9899d239a10444b1809b042233da0a1c39d01522e9c2378f50825b02a42b2800d02ee045c0b1839d04f612f40a184bb0c760e3411284a707e6213c0968ba708de3a2c795841f1e0d04b62b2800d028608941f9899909760e3425e84b91b9e37141d3812d17e112e64cf856508d210746e089a5087219dc30e8dd4894f159425e863b001a050c1ce82251bca3d6c25d838d0aca00340a1837308d63a8c78e8f45083f0074786427b873a00340bb81170152012c2b284570d52147c218827b044b1d44112846d08de3b3a112c2251ee909ee02584570a3e00342b284310d520e740bb8117015209ec6f28f7508d63d6a13dc00d0aca012c22b851f0862154c1ce8177022e02a41f988fd04f626721f9c2850516291213dc0090096154c22b86b10d5a0af4051851f001a1594218839d02ee045c0549279050a26644b1841f072601fc5d38d4a844b11ac76b41a98ea2291c6f24163873a09ec0bb81a9044a15ac054820b001a045c2c08163094e128c1f944a782c609ec0d4857b02ee0894054820b001a045c29984a709723682299c27b035215ec0bb80a90416003408b8db3097302b42df91c0894f0a146eb80ad239a16fc4bc82131be90fce0d78627055236f46d78dd70c8e09f44108725006e222c4508517072605cc2a78041042214ca0b1c00d0a8205dc44d827b13520ad405484a511fa145c4cc81a90b0215ec12881af044a15ac105800d022e1d4420f8549094e26748e685bf12c61b041f9832906b601cc0e58173003e058c39344a7856a0e4c1fd8db31b1620041328aa5002a1d9220fc04b08ae154c4ce88fd00121ac435682bd12c6028c03f836b8426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a61128215015203144d4822f134d053e2a5805d15f20cf40068297029e178404a927701b6045c21f447190ba21a402b88aa887f15fc09181ca87e7092452d43c78bc215548bd415182a2155c0848841225e22021b5c563082206c404785ca86830c7c172414f80ba053c93b42898ae63bc2122cce508d2336a0d8c5630822420c2e54167863e059a0a7c5550cc6017419e82970a962be42d9839d07ee01cc1f08117039a0db4178812d0412430c047814f1342285449d8a1110f60aa436b856f045e062c1a0414f8996053c12289a913fa288c4418515051206c21a0d01714920a044784289831608f415289fd10ae0fdc1ec86dd063e0a041448fab1c1506c60d88ee5031608f415281b7037a39e42d8826d84fa4b12122c3f705b209b44ce824513f50b66159886f1102189c2b7823d177a3bc484b8f2084db0fdc1368999048a275a136c23b0726020a122c627045f15bc0d8cef11d5606d4524414f925e250449b8627029d058e16c84e522ad053e499815707263d9a0a1c01f149104b61f080090ac6027c20b85ca822f0f84004821d017e027a062c2831cf206dc79040a981de2e9c23783f31d163d7c0db892e80bb02a40968555073a050c02e81170042031414d86630cc237941058689003e09b42bf802d038e053c19d91cd025d053e1fb85650012158c3338333045e1abc521836d081a0bc434d82710b52188c06f806b0406053c42f892311662cfc477414f830a145c07b89a71332266c4d584a1029d04be004824303962a1410f40c5822e008402e812d073a02a435586a70c66058c12280c5025e06c4174c243044106c61998228829f13c4363858d23c61a4a097c2bd066604bc486896b13f61b1c119814f10ee01dc1b58cec829f26744b58325030a093c4e681cb06da128400f802d05e2229438e82a70e3504be15e833307ee33d403d824f039607341b6801f005a15ac178812f00fe258c4b38895094202ec388871c825f23f447a891d11160c9411985b503120a9c80b407b825e23d403d885e818b04b41ce805d022e18cc0b1824501520ba40628032825f01fc03c886a818b017408b812d01520e74353863302c61aac12282e9006a053c0d88021028615542b28563082a104406280c30afe11c41b686650d3609c430185a90c46080c06f831b097619fc0c38341025e0f1c3b4843f07261f8c38f81951b0d10fe2b2856313aa27743a3894d026a10fa1e3cda11b1606dc6e84341926624fc49b89350d8e277c51e42e98d120ba420a84110afe0e2c10a89330f9224da174c57f11aa223c432893305d2009c2068bf317da0e2c5b14245881e105c1368689048a0ba40a58bee85d328dc447424580420912136c417004249fc87b8b7082c7045c31986a70d56008402e812d073a02a41058689003e053c0d88163005a08bc122c57916e108be11788f5120a217c48e8229121a16d41c9807b1a9d08be07b8963134e2664437807714e21bc436d8165045226720b2c5b50305058e0d8801f07ee058c93f812f01ee258c4d38033133210442508571133a02ec84880a0825f23f447a81a5123a24142bf857106fe349a08bc05d028604b41ce80a90aca045c136812f0d561a9c31d8223052a0ae415082b7057616041e38035045e03cc25288e902ca103c20b890d0296217c482839300f62f5a117c0350b02223c45784a302ca103c2098417114a0e2c0a580ff11420e4c4758c40825f09b408b805d028604b41ce855501520a6c105822f058a04bc00f802d048a03dc4cc886f05d2103c5aa899c85d326644d4857b134e07342b682431de235a41088962848b150447e891f120a0aa4174857b123a15b41228ef085d30fdc2078b71121a15ac13dc39323c908be14d858102c609ec00f822f11fa247c25182e911ea0694778857312090ba6154833b0446087c2e0822b123a15bc446824585063c82117c01f0b0203dc4d484a305d208bc4b1833b0446087c8e685b30b8209144ce89a710de15bc03c8a48845f0acc00f854b045e0d0417884a70d820d7494089a70ade22341088d68894f1abc1b680c500650d06117832905661b140c283f70dba1fbc371882d0e9a20244378417134d0ba60c2854b06b60d9c1b082c120b21b044be82e912c509ee14d81630b0215542a5812f06b60d9c1b082c120b21b0413d818501ee258c4d4897d05d30ca41748949032a39bc1088d1c85d30fdc2b181ff0402162c1e085dd0b52269c33c86f705e6265213dc8fd11ea01c40d28e6f037e3bc2136c11700ba04b41ce85550a9602a4004856306660cec1a086a707c208742e0829b013a15ec10580bd082a02e409781cf071629441b0820102c609ec07b8905121a09b4477427b933a26644a4826d87260ba45874163925e03dc474411780ba050c096854b0012045c199833b06821a9c1f085c1013a15ec05e8df1042a073c0ab411780ba050c08b833b0446087c35385c9048609146cc8daf19f616046f881b711d224dc03c8864822f045c02e814302c636f42538b8112c9058e08b805d0152159435586a70c760a5415c82a10576160401a821511d2223c498892b03860b7453e411780ba050c2b28331022e058c13d8979094e18ec14a82b9057616041368940894f36bc1088cfa84f7045c02e814304f5045e096833100ba050c2a58333022e0d062b286c10442) (ReplayFast.packedGroup 6 0x8fc2c683050809151611b8593060233846538405042625ea29ac021001201bc20c8115867a0e742a58411097603d41a58115005a2b3a25cc26900ba002433384b9081a10440bb806b24ee01cc04c8533136225a40ea92a88a67002403582030a6a14cc45d8a9111ca014c2a2453384060424299895f138a164c34c4533840604244ef83050a8a256c4a585330b1a183a2a2c2370b26101229ac20310d621c40ea88688a67256c45d81092455139e4348027112112e62b280250c760084134862500ba0cf42a58563097210542d484bb069604540778343127e24ec49a8937126622e4363851513be061c51e4343849e0d0a25dc39d017e02f405c81cb040603d225cc39d00ba0cf401286a704d210fc0048166894b253428a88ca894322ec3db8420887f158c11082230766090c5a785ab01e90ee650b895f01522772134c0250d4e017419e8009081e105c0418166848f1594566424580522c3c4758c44835315cc587814f83e2315207ac93b125224dc05489328107091c110402580ba0cf42a5800915f209140d4805d0772053c0108083144609a41b083670a96017457c85b3004a257410081ff0b1601241034025829e00840418a2304d2017419e854b15f209142d980f513de00941dd929313b20d4c7cd815681eb014c2c882068107017419e854b15f2091404183b101ea0f8420c40f5a4ee0172041c08304d2053c02e833d0a962be4122836106ce16cc01280f5129e27b410081ff0b16012410383b980e649da07ac80f0df2201436d80210b660fdc2b1840d0776172c82c807301ea0d4c1b5893a81eb0d841b3823b015e02c4024802903fe2532012c8071076203c37c826900ba0cf42a58af9048a00940a7802106c20fdc02585630cce08dc07a840d0776172c82c8073015e02c4024804f003e073c0ad88b9005223221b5c937030624ca07ac1e7009600242b189ed00da16b435289f10b1e0c0c2988693119a139c83789ea810709a402e854b15f216cc0418a11252615b44e9408384d2017419e854b15f20914012814f06c20d9c2d98555094603d4041836b040207fc2c583c90b2e27b21b5c95b252615b44a6408386c216cc1fb804b046e020c9498597249615b42c586a513b9020e01083f70ac627b420683bb0b9627ec4eb9059072601cc041893f06a70b1416cc031039d03d6134814f0042132c02e833d0a962be4122802506c20d9c2d983f7009600242b18667076203d41a981e7046e014c16c806d0b5a210435286e30b2602bc2cb8ca700e6084410f897686a70ec41b0836700960d4c2cb858d0b160804352895e86a70d841b3856312b6286c2cc820085b30ec402580090ac6079c029806d0b5a1a942c985971932289c0f684f10d2503d61d8818b073a0fdc2b2800d0012158c260850f09ca10c43ef87ad05b2079c03685ad01ea108216cc04b05b2162c10086a5069b256c2c6895e85b313941fb859712b607fc02483b884d3053c01084cb00ba0cf42a58af9048a00941b083670b6615541fb85630cce21ec4408883094609a4434820103fe162c1e485a910ea19dc43f850f09ca0b644078403101a17441a9886b0ada41648e689cd00e6058a16cc0211106128c26583f70f5e19741a6885905760b142c082d910c909a6010888311020d842d983f70096158c0f3823904d22214352858b0b5a175420688050b9621dc43986db20b201cc0c142698b1e0c0c925880710761a3c29886070c0a217443680e310f1091620b836a804b017400480250353103c8618167813e49da07ac053118e0912062c87b10d221dc43980a987261082012c603029e0084150836106ce152c02e8af90b660e741fb8565001a031433b869708620804012887b1102220c43484a3047202342b7886505720b14437811310b203d40d4408da44a1922012c14f06c20d9c0628697040219dc02e808d0042132c30182a10a962be42d980250ad615f415c82c5057e12940548a11136e255c4d08269131502a62518649105220ac405870f2526269c5a388ac804b053c1b08367040200342b284310042152c02e8af90b660cf41ce843f004a0adc16082bf022600d41a58073015100962d9836106ce080421f818b0042132c150805d004a129425184a102ce269c4df895b131e189c179831f046e4a420b3c43f0542008425284a309960fdc11f84b90c4e1914414882d1016175c2b684bb128e059c4bf44bb847e062c25d894b05e60c7c3f744bb84d226ba25cc54b001a24bc16280da894b132c4d48a23138625741348990894312844d389bf12b6263c12b8627032a39e2012c36106ce080415c82bb006a129449f895b131e22b40ca80251815129614d80ef05760ae41b083670402008415085b3047e12e4250899113862574179819509491286251856f0942192225cc03500420d9c1fb85631282223c47988a30936103403990c8894b0ae415d803500420a842d984a5111e23cc60544a5897222bc25280250ce112e6251856f107e12869119292887f062c01084cb05420fdc50a8a11136e255c11f82f5087e262c13489a105720aec49d8035115215bc0ca8025181d09a617a823f0316095c08d862d101641242cb81f104d110fe0108a1505420adc15f89a112760c7c117c56f202d03160a780210aca09bc30f40a9801a044c0548941125e223c31380f51bc9)) (q (ReplayFast.packedGroup 6 0xb62058c0ff00e60e741fb80090afa00d40d480f5013e02c44a08865127e28e411f849a81eb026407a40b180e60fdc4e880b11106220443985df047a047c91341a9817202fc1c081a8823f01cc1fb89d1016221cc43585df041902c6158823b0162126c37a8a150e16150408f40ff915222bc45688a50946104404c857b0062216444a81cf047e223c07f814b05662c2c109888c84cf103451c88a2835315f42b18415082227341c585ad13fa24dc4a88167805606a209cc02b14ae276409bc56f244d02a645488a10152224207ac9fd114a27ec49b82b30ade00da062c025021218cc134857b018a03d408480250d4e017419e854b009615940048563071610341de838d24ee027c1108363205204dc340844d09ad04de025845d0d49041649f85911251015e18280571175031609c80f5004a042413486a700ba0cf40068667018a45d404a92770faa19dc33f824700e62a0c01881cf073a00342b180e5206e2aec2d58221079e14cc43a8935048a2722062c10900ba0cf42aa804b001a031422f8735056e0a540828abc818b042402e833d001a03143ea80e4818b180c09c80f504d20094084863309961a9c02e833d073a0fdc00685630cce0adc14a81050062073c0b3827106da095407382230132186c2d5843f018a128409b814b167e13d42ab883b0949059e07a805d067a04e401286a700120ecc101869702ee059a09cc0f5004a1a9c02e833d001201a403583b3081a3f1493b40f580ba03d405c927681eb00940848633027219dc02e862504d203d420a85630b5219fc19e800d04060c6c3ea8c8c81eb158c20a84110b520e741c583490af6132c13a833d0a960fdc025825f056e1fa414a8137040603bc08284a12586061c27a81cf01ea135c20d826713a627644e684a31cbd099e90589ba827300940848633082a0e2c02e833d0aca00342b1843102721a0482a855500961594006861f08be03aa09cc00d0aca10c40128109082a0e2c02e833d0aaa012c04a92770faa091c05f836d0d36117c55e4109804a15542b2800d0c76042433b86170862099c09c8415071614040754139801a042433b867904ce159421880250c76185c1348667068e04e418b828e82730b9422d840d119e21dc4fd89b3133a27e44c28187046e1b1c09c834085cb256c4a488bb129621a44a389590d8e08fc18f818702720b9222dc5630b5a0024034830511550d1e02e833d001a0024084867704ce49dc2b28431004a18ec30b82690d4e0f5404f822106c60a3e14780ea860b0c140278578860b217402988cc84cf01741339276823724fc4978931125a1b1c08d426784d20094084867700ba1a9c33c8266851f155402586150a021a948b283bd0831099e2b2863b00420cf418c836d017e01cc11586170c4a0e742a583f70096003404a8a9901b603bc02480df0246099c1d98833049207ec35286030c960c1423884b9031602bc37886e30eee116c363834712ee0a3c4d344b9871e21d44398a4b10f111c61c789e713a6292c501445b871e1a3422d855113d6292c4ea445b936a046c4c4430590ca24fc49d8933126a24e449e818b0d8e143c3f24267817e08ac004800d0aca10c431d8617073a15542a583f700da10341e483bf013e40b412186030c9628d4363826710ca24ec49c893d03161542133c6c704ce10d4587857115860c141dcc3a7036a3b42182c01d175e313a133c873133225344d789810316099a084c56500ba0cf42a5800d0ac6042406d830520ee1a02182c54b0096159c006845a822b158c1d885a9071615fc019811513ae26644ee89670b1a06947768c21037e39aa08ac563076216a421a8115060a22044bb89a7005206945b943058ae216340b2cf61074e315208aca27110a26ac4bd85710052069460f41098aca009431d802104d21a9c312805d067a0e742aa80090cce04540d784b908e204241d98203009201ac20880b90afe1c4c1a58665030e03bc3018535142e289c4f889ff13ba1b1c4ef83b88213199c02e80250d4e09a42b2863b022a11c425c81af001201bc0b284110afe0c142a781090af3015c43a454f835e00cc2bf8545069a2c4c2a78874869b164c1a64545994e32640da8bc8860b06bc019800900de217445d88cd0c16232202bc10900ae21a20b2c66700ba009435382690aca18ec08a8471035e10640b280bd216e0d2a0b2c66700ba1594012863b00421a9c134811508e20e7425c800900de04dc2508555035e15fc33286030a6a13d430183050d22210440588390db606bc2bf838b08320cf41ce927700e602fc047836d04e228d42a2895712a225340b289448a8b015c2c79107139114d627a8305223911c625c81af00420e742aa8009081a10542bf86650c0611c403480c5094204dc36184f50aae210c41d872121da12964ab84a512a111c619e800908e112e619e80090ac605dc2d485ab082a11c61d98166822b09a402e833d0ac612e408a81450b55045600484b90cfe1594012863b04d21a9c02e833d073a199c08a840d082a10fc0b343b98a2a28f209bc203077227fa08ac00d0aca10c4010839d07ee002409b806f022a11c443a89ed13ce27c446689eb25521b1c2c781090a1e108466d8463139511c6010800900de04541ce84710a6a08a403980990a8a22ec47282370b26014c18184048a8b04242a2895b12be) (ReplayFast.packedGroup 6 0xa9e01084b5075e1992059c5c1013d013e059804f006201740118527009600344a4894d10d2139c15384af08120cac0868301125208ec546908f0966015c22b8413024e15fc26e432b80620034195892906020392195c58b10d2253420484af054e139c011804b001a08ec546908f024212cc02b870d08ae202c209910712b50c6e011804b0ac61a5c2158ba30b5612cc5af40b3801a02cc072404f80620ac402e86671136228442c8887009e2244101858b0166226415182fd063607fc28583610d3a22740e588b1063e223c3618531047646f218dc22b04920904126888f0a1a29bc45640b38406008c293804b00120c3c8dc81ff06ba2aec120824d02fe10ac9568139013e115458d404f91422164204888700620ac4027810d0602223c0a582a501650c06025800d057e09c40e58abb0c322a32059cb3901650ba660181ef178109b660281ef178508de14182851bd502ce1808237009e02cc5e0826d17850b664d48573133109ee018857b039e24bc499888f10ca055c49f80272112307c618880f05061c3c52f4127806215ec0e78203024e24cc447892910ca055c45c8027009e2f1a093c2030af600c40a588fb0dfe2d9416c80b1183e31540fa895d109225344ad8949080e0a1491381f5007a3ea2089c233047e21aa064c20318e206a43768ca88177186c07340ad8c621b02054c053118e151202ed24900450166004841500d20f3a012c3df0735008e02c8025009602b422b802300ba1a9c3e080a9024e0252054c05d001a044c04a4059804a012c056845708860e7402e8023015a0094025845705d202ec31280ef093a1594006833d24ee036c31d87d500b2032422a831b015209ec4ec40a9806e15ac96181cf065602a40ab432b8012020c2f982532382027a18dc05d067a159401180ad004a012c22b82e90176003406d863b0faa0abc2b1830589ae1a02157c00d05ce0c2c18380e484f700340c3874901c9061e025831901c60db40ad8991045602dc024829d1105032602e833d0aca008c05680250096115c17480bb001a036c31d87d50c4a03bc24e8abd0c06187433b83db143a28242718a150a1e1074064405980ba159401180ad004a012c22b82e90176003406d863b0c4a03bc02c40c988e610f43e387cc80b30cf43ea88af0d8a22a493b804b08ae127425f88a1065611540c3827100624b0c02c81c704f603242bd836d055e22943c088990a2a18344588a3d09ea221a0c3c8a1115e00d42c0888f0ae626ec21a8b0f060a22641398ac701c640dc55d82f1062608842f98186860b1e4c13283a71ec909ee450801f00624b0c048856b114a0fec13d42718396073c128857a830f22bc44a88a1110e223c456889d04e2061c20383210ded036e19e84bd0c66036a05dc00d0f8202ea174c09500b90b664438891009e2162158c18b03122162134c64d1579091e004824b0482027a0fbc0090ac608748d0416389c61c5a094c253154d02ee0938112815b14b402e402380460d6c012805d009614b422b812902f9008e010802500ba012c2968457097e0cac011408d82962194479888e8047017429680250096115c2218021004a012c02e8361237214b422b835b001a036c15c8581006a0e7404682b7015a05f412380ef02fe01cc24e85650ac6039464684d70d021b0405d802301421e4c37f8a2b1265028648388f11265008e2d9839d069200842c0836123720a841b381f700460284447893b12660474013870710ca1b6c134836a814300842c08035073a0d9c0a5826900c2242c52a80a10d8a058c0158b0f032a22420b1c5650ac6274c450874713aa14540c483f902c5008e01a8023037e06f45878dfb05ba26ba011c88f1266008c1d483ab1d823cc46bd8e2a83ef00842c0803505421e4c5648ab5023e223c4a0893b1266055c49e8189023a1b142df84c320f6190449b40bb8042160401a8899125a2604015811e815b159434b861e811b0d6c02e800d0a5a023415c80da811b00940108367011a16042fa408d86c2009402e804b0aca158c04686a50a5a46e422b86810886135a046c35b00ba003404682b90a5a036a046c26f004215f4301836106ce08040fb8035051e02c447d802105420284056808d0c9228444eb89fb115a20a401583fb0f4602ea056c4a3095a274a050c399142a276445780ad00563102046c08d139a26144a88a55032a218a046c2a10c9220a440587a306ce0d6c1fe80a1011a16cc110896712e2225401580ba851f0084150888f126e24a44a0893f02ae0ff411c84b1011a0d9c1ad85b30b6a088449541f7804a0174025852b0cb6115a0acc0350afa052c0ac8c3b0c6e303a0acc1f711d60562138c8ad1122163c458426981224ae2082c105126903fe58580ff1cda06f4754426786c60882106c359231d06a664d81f119c1015e1828057129d04e62b18ac0821300c40e78139082200cc133888e81eb2c2c0fb8ea8818b0ce417440b18152288c2b889d8815315bc2b989d6804b017419e80250c4a1a9c13481090c66031404a92770faa03bc12380f50afa00d405880a9027225044478157006f0ad401b41398296047e6228a31183903fe6088b09184502a61ea80350afa0e741fb804b0aca158c20a80b9017e023c1c5815b07020c4418c85ad146a187c25d80a9047a04e43d040f581ea093c85140f58af6))) (q (q (ReplayFast.packedGroup 6 0x804120809b04920d9c115820d0096115c0248023001a158c33383f30b961a9c1ee84a7052e495424c860d021e037c08384b9030e0454484807712d1041e47488651256250c49a893f125a01dc06ac2ff0b1a101204fc563079216a2028c04f009600242b1820300a216942d38159013e0354083845702ee02742e5813986760582083c203004612cc25b842b020e249c55d8380820f041c01140d5849603540a28381061e04e204fc0510046027c0ff8351154205120ffc09f00a20564011804b03fe10340b4409fa07e027a0ffc009009e0274111805104061694011857f03ee008425a86650856186404f41f780ba069e019857d0012026c05f8187125624fc2da893682d3156c1e6409f82d2027a0c3c0b100d105a6419805082b31494011409f80a2080c2d381a7013d051610180510b4e012c2b285630496105428588e708ad04e6011800d096603aa028c05105aa09340b4850b07020c3c04fc5630aca1a04006809f00450146011852500a1040e03d890d10ee01dc4b540518406158c2d4831703fe0d9c09c80230096003402884570206043625b8abc80a3080c09c85630b520c5c0ff8abb049208ac1ae804f14a200240ac809b0b16008c02583f70aaa05140ad803301ce01440c08187021a217c435888110da061419182170d8e09ba086c58b031604341918077117a25844bb82fd0556119c2b88966821b013c0118667123a23dc363810d06823b9c47e418783ee062c0c3891d11ea23dc3638217064209be15582f3102a17520fbc85f026621720c3c13309f5060647f887100ee2592028c2030ac616a418b804b02b60d740a28159023e06046318d0f05ba230c43880511361060655d824906ce05f416786550b0105f65e98be105ba1d6208fccff179a06d467e40e791d221944958935127e24b449888b900ee0bcc09984f300a248aa05fc07b042e25aa04fd23101d501a61678bda80bb15fc019805d01622c2c754405d8afe002404d88e910ca24ac0ab86e0809f49dc011805d009e024404780bf023e12dc91780b700d219e433b8049067a12dc25a84b3093a012c00680e701d205540318061048e0db404a81cf054209bc0778481231a162c0be81f9023a060438489d91412027c4f741818d8a062408e87090e1e1ea40c3802b0ae60604423899a830f26644d7894d0a760c7c17a835683031fdc0158573108e267a0bec941126624dc4478935127a1a8c20085110c2501a60118527017e0cf423d84b7009615942b1806906090596025815a82b30c5c06a411f804602fc02584b7096600345464107896e12cc41b40f5848e03a205fc563009e024401185270096115c20a838b011e04b401280bd017202fc20b8565067a02b457c857b039e0254083848b09ae0564086832f0d020c4c1b680d50b5a1a94301828f023e03d452a8a5703f1056602780230a4e012c22b8415071615940ad8311106e0c6430f845e829715ec0588165086903162bd81cf0a8a055c66e404f8046013c059c1070129027e3d487f680cf18c424c404f8046149c025804f013e0c440718067004212d422b833d015a49dc08b836c80cf0cf41c68031013e091c0e7808d009e0c4412f805d0046149c0258565001a02cc23d842f08ae06040ad817d02fe19dc0c3804924a201cc3608695025a0f842e08419018a019c9198c3901620562059c031013e091c0e7808d0166047c0a541818a4e012c22b8547004a2be4247818082970e3401185270096115c0c381cf00ba24cc49c8a670296104c49a837d1871061e0e786ff186224cc0ab91a3145502ce1c68031013e091c0e7808d04be15940c380b30c3a1a0c0fb8c3318561bfc60281f1003a24cc49c837d0b29091e3bc87ca83ef02cc24e8555009e027c188825f0062017401185270cb60db411b82470bda16fc0fb817e848f02c40a54237981e30ec62a8159803a2acc5ff414b839e223c497894102ae0ad411b8c1e81671554027809f062200c402e80230a4e012c55d918d04e62b6415f877902b605f42fa80b308fe48cc1a6814b0162056462c8c3b0872313a0c3c04f013e0c4402e80230096162c21582730ef202cc0ad410998ca319c1428c748167149c004804902fa05fc24080730d8203142df80b2818b00c413d814b0162211c52640bb8af6042420c409f867a008c29380bb001a013c18c8a9901d2040c259804b02fa05fc04f86a507920d1c91d841908be0f842458af8813f008c29380bb001a013c074810302fe00940be80ef096601a4018805d0012180c34b844f0c2a124431286a7030e073c0629289013d061e00680e900620b2c2c0824702961bfc0c3889b113a095c44c41878b7627642578186848f223c2298940817720dc01185650ac648c43408069867a0aba027c00d01ca0024027806900d6012c00682470b4e02ec8854247804615940068563065e1a0493b82470df6039a123c3c1081a091c56c404f8046012c2b2800d0ac604341978a8d009e48c4340404f8046149c025800d021a0cac54684b308ae00c4180804f00ba185c189918d0b0209cc2c5835b02fe0d1c13d814b01622d940f78c0e868f002420785dd0106027a195c10d001a02ec0118527009e079c18d810d065e00c4180805d0aca158c340833d24ee0cac1a392310c390d1e02584b5015a115c2e0812c865715fc09386312429) (ReplayFast.packedGroup 6 0x2b42bd81cd016204e420a86e7096e4ae209cc00900de02e409c8217128a25ac1eb842083fb0d8401180c7009e019402880cb0caa0d841b1857b039a02c40abc37f12ca213412b8e74818f002402780a300a2008c2b180c702ae05640fe85ad066219e405682e706c60d84183857b039a02c40bb80cb042e1d144268ea682ef080c0bb896083ff002403780a30206015c6338c7318c631bc7f38c6083fb002405181fd00de246c081805718d507f6025800d00120c2c173815b06b601b4563841703f72a2c22b41a7850a0a0c6f241698012028c037891b0206015c084415780461494063804f0046012c006815708ae12cc25b8169034e020c17341a7801a0c1c8c34157882a104c19880ad05ce0eec0d3836306c20732063c0c70012013c05180230096356c081841502b2115c0b484b3096e018c49340cb92c2261403f88f6818f002402780a325760144004856306b20d8c1b0830d061616bc03780c900ae246c06580c682733e4c7268ea91fce3e42065c023055e1954016858101623dea035c285050e36aa032c8fd133a01fc4b1406182b2115a028c05100d6019406180610046012c0ac845709660c2205cd279038625aa032c0650272014403580b900c2008c025800d0a4a07da032c05100d601941c5824b03ce013c01184610ac607f47d380cb02ae05142bf84110736172c07f896712ee24ac5878571086a0ee40fd40ff842e03fc49b807f11d107f6028806b00c2013c011804b001a002419980a30a4607de22b81bd89662a220abc0650716092c0f385631f4e032c208839b0b9601ec07a89671a4a0514495857f00d206f44694145839e41a4010857a81eb0e6c0fb80f5028a0e9c1098d20828b084c69140f593ae16d44e6407b97be346c6958d431a9e06d48ee911f224501ae0278023001a01ac2aa84b3096a12dc018807b028a03d40ab41f784262f420abc0090412026c0e7865300ba02c410b8176828b013c004807b0412026c011806b096e00c42a485550ab612d42598565028a1604046815703ee02c416a85bf0c3a0e6c08186a706922f5c5ea8bcf17c22f8c1d281b723a907de1088bda82af008c03584b70062051404684b50b02013c004807b0412026c60f8bd1020616fc058408386b62af203dc02300d612dc01885490aaa156c25a84b3093a0144024804f00f6055c12481cf20d2413c2bd835b05aa17c4041897b0b1621ac4b3896f112a258401384aa82af00c40f38581011a055c6078c3b003a0dc40ff833b0765055e2c081fd048217cc058c0b102ad01ee011806b096e00c425a804f0012051403d820103ee07f405885c3013a04e2100c02300d612dc0188145011a12d42c08c4483ff16040468031181e002404d886b12ce22544958bdb0476010414e8fba80f7008c03584b5096e00c40a28581009e00241ea809d027224ac03d806903fb259c4bc8573125507de49b892b0b86055a0a2c4b5039e41a45b0857b06c2083a04fc2131a1901ae011809f05aa01ac2bd83170afe0924100869701ab008432a406b828a027c16a805103ce035403581f706b6083434b903724760cec01980ff06b61994058804f0012026c0c381fb0cf20cdc10b818111e2258c12b896083ef01ac06a809f05aa013c1d981f7006602fa0fbc03303ed07ee0348c0f183e30ec1b8801d164d07de02580230a46115c1fb80ff009e002404d86c1015a18940c38229042e0e444bb886b12ce25e401482b3095a240a035c0d5013e0b5402881e7009e008c0258565001a00242b186af023605842e586a70cee154c0198547081a440c035842f152e037c0588187011a211c1b48c1e823702741f489e881ab027c18b82d500a2012402788b510ca24fc11f81f7048208042c586970b4e035449a85b30806081c405807302c2416485f832d206e046a0fbc93f081608fc02788e9125601dc05786f10e4a19e433b8931127a144c09f8e9082ef349c1098d6481ab027c16a893f10ca013c47480510092008c2c581fb0d2e035449583b304460d6c039866502ae478206ac93f10ca01dc8f08033054e055a04fc0510092013c02580090cce056422b809f08262b7c207806b013a0c54100858b0bba179c11180d506b60d4c94080bf05ce05da05fc009013a088c07f80bf059e01a45e781b717a105de47488651256250c49a8931046201dc17c840481ab027c02880090096056422b841300d60c5406a804f081e027456f82010bba088c2f3858b0092199c0fe860d039a4a04355817711d221944958943126a24b4118807705fe10120bbc009013a088c07f80bf059e047c5e98be30c862f4206ac04b02b2115c028800908262b7c10085e70bba008c010863111b1027e025815908ae014402780230012158c04f820d01aa103404e81610b9602b420685630b960eec0fb814584920d4c0e640d580a2056404f820d0096115c1fb8049009e008c004866700d60c54100822b06ce09241208145015a18340838009013615942be861f02ee07fc12680d513de260c2b78202849b132c48e8a231102263c513818506520acc05782ff258903562b2861f01aa264c4c8858d0ade358a06ac2030ade220c06a8a28840734d468b82651acd07fe4b0897712f621ac06a896882ef017410b896112ee25ec4b4897912ce02c4278858d0ba50516027800900a2056404f806b062a)) (q (ReplayFast.packedGroup 6 0x46c10f85cb081a16b40368077085e037c02b80e705ca03140ca8c9680ef0144004806d009e008c2128677028228140c384b9022a01dc48440eb8196020c0648023096e00b41ac804b02b2115c06a854700ba296c19f86a7092202b40778051009e002420b8413081e177408d821f020603ac2128677140a041c08f82cf02fa2f3a083c92f126623a44a089371286219419284ad0d8a0bdc1ff40eb8aca003421780df03fd032e0168023010612dc2a380c902b20174025845714b60cfc353849106b245f400680ad01de0bc4028804f08c2199c186830b01d6109408385bf0195041e06a8a5b0a8e012c0048563146a16ac02c806f0176046c02b8b9d0a9e044c08340bb8162132c06a8a5b07ee16cc2b184110362172c03982090176028605082a5056626a205dc92f126623a44a0893d126e12b40c2832709d21b92050ca3511f6175c4088125202e02ec0938847014209f41408ef0824f25240ca897c817739d40e080ba824b2cf45ca40d5806649fc05e81b0819300b406480cd8d5e0db2064c083024a0322065c417082617042ee81fe8193008c063c4b7018e008a041c05d009e008c006810f01062af425980c78a4a02b601680230a8e1a9c24c408380420b2a02ec02d0d5e008c0068083176a01740744083806a42dc784405d804612cc16d802d00a2013c02580090ac63b9c041845f084a02b414b829b06c2121422b80b700ba172c0639059082a027202ec05100460b6c77380b7005a01742c0804f0096002420b808d023630e482c810317b62f3c5e88be117ae2f8c1d28b06818f014402585650ac616b435288f881772c3c74685bd1cd102de208840d081e02ea056c6a70059020e011802d00ba45f431c9103004501762a3847d08fe0a6a016c023250600b201bc0230c722b4a016c0510046012c0068009005a148c065805d00da104422b84b3096e00dc0748abd15760afc95c4037804600b4291804b00a20024065805d00da104422b84b700de003401b8311230d00de02e804b004600b429180510012032c036841108ae12dc91780b701260034027810f096a0e2c041836d015a091c15f92ab055e02c40fc86c10c4a11f423c8037042a031c48280f1133100de49788e9128203c401b40c780562dbc5a98c4e815b00b4028800901960174036800d0046148c025841103f5020e02e804b004600b429180510012032c036841108ae12dc00684b30105024e049822280bb01740568abb02e102b60118051005a032c056805d00960e2c2918565001a158c07280eb096e117c22b8425081e16b406386810d4a0cec13340c7865a099c17340c591ee251c45f898d026a1cca02ec0ad0096008c01680cb0a460144027805d003e03140638456818b158c1fb8411081e0ccc02b85ad019203144a288bd10d618444b440c5842e084c632405d815a032c011802d0a46012c028804f01aa017406384570822103c12a405d8a46012c02e840f2556115c25a858080bb0e2c29185630b5a15fc15380cd01621044199805700ba325c65b8ca518da03141b8804103e23ea2066c04b08ae033425b812681ab02b400680d514da40d40e540d580460d9c0a540ad804604fc05680d50297195413840ad804604fc025802d001a02b42088031058a103c0a586550af5055e477807710d1052e09f804b004600b400680ad082200c4162814b039902b62918457096612dc018824f015a218209fc023005a148c02580d5027e12d43328457081e15fa09fc00d0096008c01680d5027e032c028804f0012158c2c0815702e2026c0b28311063228142d7916d0162017410b817682e30cec11041578096052e1b1815a828324cc494893910ca24d44a18053038904fe29184110273115c086c4b302190356025836102b5032e011802d0a46012c006840d08ae12cc25b80d5239203540068023005a148c025840d08ae12dc2598063157a013c004835b06ce4a8c06540d5801a008c0168523009610340fb40cb8046148c1e940c7896612dc493402d809e00b405cc33b0579027e1098d4280cb027c68d402d8012013c0518023009600340ac802d00ca040c20b8fa704a6115c2f984b3096a12dc2c080ad83922af2032c009009e028c032839b017101960638009009e028c02880d500ca02b44a288f512d6258c28c8327030a0bd416e8cff19fa2d6c0b8827703d2456a056c2dd042633fa032c85112ca084c6968fd51a1900b60638009009e028c028802d00ca02b406580d59a12346c6b882dd04ca096c4288fd2815b002402780a300a2158c6878d3903863404056894511ea04fc0f889751a6e19dc2d540cb815a032c4a881d512d5032e26580cb12b607544bb40cb8b6a251447a897912c60bd411c81850a320c9c154825706ae171c4b0872b112a05c406e8133117902b64df89650b6a26ca032c0d5004500b601180d5015a012c01180c7009e040c028800d0ac615ec032824f039e073401682bf01961a942d6890b01c9032e027802300a2031c08180ad00ca093c2bd81cd057e00340e7802d0aca158c34080cb01863232065c00d0df603a2032c57b0736019408180090146012c00685630162055c06581411576043c01a92b909262d4407f917d231a259c4958745029502b601180c702b2013c081839b0012028c02885650ac60d641b1836103fa0c4c18885ab0d02) (q (ReplayFast.packedGroup 6 0x46c20b806080af01740258061005a01445d185630012012c05786a70b961abc82c8adb21060a5c03680ad129204240ad8056815b02b45cc40af801249fc20b85e107360e2c03680a1814201ec056c1ef03e231ba03dc929129a01a416788d280eb0024036892b128a25a4054886a80cb01740168051009e008c02580090ac6082403a80bb0146019429285cb08ae0c6c93f841708260e6c1c5806d015d0196011804b1482002402782090176028c03a806500ba00b4028802308c2152c18d807b082610542bf8033017e02b4494407b80ca0024063806d0186105c1cd838b01ea35b40f8807a818f0e2c06440bb80ea082402e802d00a2013c011804b0012148c22b831b06661044206806d07160324011840d071610440198051001201b40278333005a148c18d83dd015f02846ac805103e224a45ec81b51a4902866888b991a262f3c1d3894c80eb082402e8051009e008c025800900ea149422b80830822103452d806d0d4e013c0288157006608240168565042207541748181011a19e416487948107158c2e58417020501d610b807480bb008c292805c80eb0844770405d809e020c104804b08ae0ccc016805106360174004807508221034036838b0192055c10b81a903de07d4756407580ea013c04182090096115c199802d00a20c6c02e839b018e02bc05d859101420824081807f082a2422057c04f00a200b402e80830096115c18d8075018e08240578103042e10544f0859104223bca057c04f00a200b402e80830096115c18d8075018e082419980af082a27842c88d29042635b2057c05d009e020c104804b08ae0ccc032802d00a20c6c03a80c703a208cc2e681c307ee106443b8059079e012405786f9101e032c0e783530062073409180dd02aa0d7417382271465032e4e6856b03e21762063c209066623bc4a8807f0b6a356a03ac04f010608240258457066600b4028831b00ba00240638075081e105c1c5810300da032603280ad129e28641db407584120ccc0d78009123a256c42a89ed019210441c5806d110201d402981a8819327ec03f80a0818f082419983d3082610544ad8103014302b40324083804614940288083128a0174016804f0096115c18d83330142105420b8411018b25a44bb896b0736164405dc0bb1eaa0f5c7c040bb815a3462050c33311ea251405083d302063454056c1f11ab10286435884b128a06bc004806d12d2014c0d4838b00eb014c4638c6f1932329c65c807523ce007436c408380ba090c0b8407785ba401a02ec04f0046012c00685250d5e1a9c2d1845700ba090c8e6821f025e0094162810f0931017602580230a4a115c2b1805d0b96290c20b835316e10176027804b0046149422b86a70b461abc2d9800d0b7e104420683dd22061264087805d024629b202ec051001201b4025836302b60d8c115800d009e168c0878051001201b402580230a4a115c1fb802d0636180c333805705ce113c87481230cee073c2b5805d11de22ec4a5895f0266054202ec73300ee183c02e834d121101de4d789b5138a07144d8405d826622243074037830a0624445402d806e00b402780230096003429286af0d4e01741b382c5057e01da02ec023005a1a9c01b8525001a0434025856308ae0f1c02e85e5039e090c04185ca80ef01dc932845681070f743ae92c280ef155457e800d00ba0b140878547093101761e381cc806f00b4028804f0046012c2b2800d0ac6199c02e8abb006e056403b8273158e0d64178831106261a043538655010612dc0708457014203bc056890f11d2247c47e8923095213b430282a5019246c42b7891c815b0fdc2d98563015a03242d580bb1252250449888b9128603b449c81330c0a394205dc327030a031415280c7017623ec117895a8177061411a86dd0efe0d5c40587250e4202ec2b785d68177238405d89be819316fc2e0841302d1031e0c280c511c6257450489c3145208d42768818818b1b0c3628a28817704cc0b7816d0a5e01cc0ea8a73043e22f2056c185129226a449789951182267c11a86c505660c8c27788188143008c006804f00ba00dc03b85650ac609cc1898ac70d0200b435380c70107043c29b8abc80ef017401b802d00a2013c00682a100420b04353810f006a1de403b8083109e252449782d91136208c10a8c31183e303c0cb8f0c81070614028832700e224cc4948941111e12b436280f1023a1c3c041835706060bd44a186791261020e11c822d127e17044954071842a01c407888f1115e22841438283051101de00682c1021e23a447e82c111161de44828215005601c202ec05d00ee0d9c011804b001a149409c405d80ee0d9c1ae805d005a16cc028804f004611841fb854b0aaa296c06a85e5022e151c33280b103621a9c12a8491041245f404180a1015a25f44c0886d0052211a056c2fb0f2626b44a640a1925a0bec4944083946a0284497892d126623a44a08865116a0a8c19387f880ef017401685b300a2013c01184610096158c04184b70a8e03241ac82f102b202b422b80ef07ee296c19f86a7092203548be80cb01d602c403b84110b96082405d8677014224bc49689331282250c4988257095a1dca050c0b10996028205dc4150aca45f4006842f01be02ea03bc0b101aa296c01184b70a8e0144027804b0aca003400485630cce) (ReplayFast.packedGroup 6 0x301a099cc91002a2f12098cd2f04223aba093c1b50a7d04960cd8fce823f057c10887d2823b39cc7008e9701f6363208dc3751e69045e82880390f7e2bba03ac075223e44f208acfb52245044e0df8298821b099490740898246469c01a824f011207341ad817e82130dc439e410786322a62082c3a70e01040e923926f073104061eb911515ad03fe0af8b4c81eb086484e902323d503b6235810081d700741b887390ee200140ec875681cf008c2ce40e1803a4a5206ec5270fcd03561cd8492819b0b7c69b40cb808244ca064c0410422150a063c227217d03165c686ef23d502fe92d817b0a560e6205dcf0f099a3c6a057c703015d02e614187fe81530a1405440af88da0a1c08040ad85ba2dda054cfdb229500a61418028813f02a404f8d208153084410b8ec6809b192c31d83370099028613280748127008c1bc85f923d9020e24792410f66048c295805480f700545964075837e00540d04071893e058a036cdff085501a6068882680cb0dd409d406186e604f202ec0ef23f90166296815280af001c24640538a562dfa00bc01d002d014600e8386809f06d40dc40378c9617dc30e8313247900b61c58451098a192c2a58dd280530a1c7654025808638ea011c03700a600b42b28023004a12d4259862100a2152418d85550ab612dc32d804f155209c40468028809f00c496180930b8615ea014c25f048e09c40144037805a008c01280510a920c6c2aa855b009600dc02783cb12d1013e0118025096600dc4b784eb12ce0df425b8895096a25e415a802d0c06196c098801f005609c4495403780a600b42b28023004a12d425984b70c4201442a4831b006e0afc13880312586093c2bd85bf22d900de0278023004a12dc01b84b5093a00b430180510b0200d402c847d08fe216c14d822d00ba132c058805711d22504447892f06520ad432480f1105a36440f687ee80af00b402880250a920c6c032822d004612dc25a804f00c200ac02b4065829e303a030c29b111601c444d405d804a008c23e847f0536014425a858110b612dc2a4804b006a159401684b30c42097c18d85550ab600242fa825307960234036826d05d208dc41e82d9125d016602c8023004a12d42b2802d0966188430e84b7009e003435386af0cee237c24b810f056e0a5a02cc0250aaa15241f5805280af008c01284b50996013c25b8037005a1594259861d093a180c48289d911420ca415a8649105a19e43f782f5135d014e01685650046009425a84b30c4201442a4831b0aaa156c25b804f0ac60e6c029805700e6016402e8581006a3e9c03085cb01fd01862c0894512f222544b3816712550176011804f00a200940168549063612d42b284b30c42187434d80530aaa0afc12781cd06da15ec3578d9a80b3008c012804f00a200b42a4831b096a1594259862100a6015c03982230d5e420a02bc023009e0144012802d0a920c6c25a85650966188430e86830d36014c2aa84b700ae15ec2c0877904a203346cd405784be156c2308057006a0afc9614057873600240e780570146082493584cb0162016462a8eed0e763a9a02cc1cf07360164494894d12aa10d4587837d076901661cd81f11d1a303c7348e8103e607ac1d38905139a22842de85190b8d015e0e78fa700f602c46b181f11a2d014e1cd85490aaa156c25b84b5001202740188247039e0234029810300f62f740f88bce80a712d412381cf04be15242aa855b005349ac0588237186100960168051009e0024012802900a6015c5d18059082e01b402e889f03ea22aa02ec8ef12a201e443440598096018202bc0530046012c05640538046012c52080290a9601d4353802500e6013c04190590d5e0a5c0d8802d00a20c6c02e80230aca00341cd857f0832124424c80c72306043c02c80dd01be1882014c02500e6019402e802d00a2008c230804b0012148c22b831b0822103c206806d006600a4111892b128a25a44bb886b0b22014c2a24029881a0e2c207857f082200cc004806d07aa0f7402b8929129a21a44ad894f086a00a42b889c718a9015e2bf8033001201b421080570afe00cc004806d12662194451874b014e0ea4652405788420e2c02b89c9015221ca02bc435161e0e9c1d281ef178d0096032805d005a0144011804b00120094291845706361044207840d00da00cc2bf838b00ae0f741f080a080af103c2bf84110066015c111892b12ee259c2b8806880af10341c5840f0afe1044019804b07ca015c494894d048a21a202bc033001201b42108057015e24fc4998865126a228c1d4805323c1015e2bf8033001201b40828057015216444404057871615942b18747048a21d2012c023004a015c292807580ca01740168051009e012c0048457063601d420a80330afe027405f8223125501d600480750172028a057c8970a8901d611180c51289015e012806500ba00b4028804f009600240ac84570636105c93f8413013a088c03a40258046012c0128057015b104c5204057804a0ec402e802d009e008c230804b0012149435384570d5e10541cd80d50afe046c24880c7230602c45ed8d4d070a34fa012c05d0046012c02b80ad0a4a1a9c22b80250afe124405780c7019219dc05d40c9805a008c2b2856322361a02063c02124a902ee874802c815f00b433f90e8815b002402780570096))))) (q (q (q (ReplayFast.packedGroup 6 0x444923810e818f008c176804b001a00240b3816501f2031c0a589b8818f008c17689b3001a00240b58383018e259403f84c102f626540788cf482f7008c0068565248e10c2063c00d0012008c176816b07060824063899501e235e400180bb0086363403b917d003a370a0b8c0bb05ba02ec011929882d715940068aaf24b610c20b3d27702b2008c0e980bb05da0034004816513720e0c0b3816b099a376c09c8d5482d735840af8de682cf056405d8d79166e340a0b2c0bb00460f120acc02303a602ec17687fd13720b7490e41578fb60a0c1058a68826b008c025851d09b502ee09a802300963c1405d84c709b6059209ac13507aa008c0258565001a02ec3b084610a46136c739842f0966115c206838b1c423be40218668826b055c05dc02303a60bb47108135017626e20abc15902ae059601182ed0aca00347598f05026a14f43648db505363c64145899482af055c09ac13505c638820b1c003003a1fd49598e2082af15940068159085e10cc739815700460bb44d989b900063acc28881350fe23eb431b878d106a3ebc1fc84e5074619ac5d48e210f0a403c54d901a82b3055c09a802305da012c26d851b098e137c2198e211ce63c1417189b3136e0e4c3c641579df2008c0ab813500460bb471082e3137245f405d4157a2fa074a0a7c055022104d60118f1a826711b40038fb30dfa3e7c1cb83d506bd022e001808b0fe1029e8af800386e2053c77c8371029e3b0c053800306e2053c099876d06e63ca414282831e7e0d546e1413386e2053c4094103842e2862053c133014e0e3c2268167020504ce1b8810304263b0a081c371029e3cec0818d3d04223b0a081c37106e63ca41ba8f3507ce0e7c95290730266120c79f8dc302ca0dc408186bd066204ec4cb40d5804645da05fc445173e1d841cc40a782b20dd40538373073a3d42053c37502b202fc06a813502ae0efc20984150afe00cc7b68c43014e05f4433415782ae02fa0acd17d017d052e28f84da817f0dc41b98f29017e0e7208dd1351e7d02fe05f840d02f502fe1b883751e6a03441b98f290912370c0a583cf08ee121c06a8d3d07961b9c28284ff15563e340b18f3d1c5a02fc0ac40d586e20dcc06a840d023605ac7948171029604d424483cf079644fc177417186e20dcc0b5839d1e5105ae8be811b86ea0dcc7a88371023603542068157073903560b8837506e63d4406a924102fe0dd41b8811b06e63d440ab918902d505fe0b8837506e60e647a840d586e2046c1ba83731ea20e6406a815682e305c4226838d02e30dc41b783731e523be49528f3f02fe052c24483cf1b8601141438171203d05fe1b8837307323ca20acc15f02b105f60df8e9682af2bcc1cd838d06ea0dcc0ab8f5082e30a6c427415982b224420b6c0bd006104d6230817102da0d2424383710912370c1b88f3f035e04d20bdc39b069105c68be816c826b04d4761416f95aa3d420b6c37506e63d441cd83710efa046a0b5c1332209059e1ba82131db504ce1b881330236053e56a814e8267053c23b8483026605dc8c48456826718040b7813282b324843028924826745f40a784770906115c243814f0266052c1cd840f229e49f40ac4163858645320acc3711e6e3cec79e8f3f144a3ce20a7c15906e60dc48be8f2882670dc41b9816302663ca4225814f0cea16242af863102cd053e099837306e2053c794416786e604cc0b38f531c6a052c7aa85251eae1b0429c85cf06ba17bc78282dd1381059e099837302c60dc479485f90046435c22585250cea19f42af8ed516b212d406984988267058c011837108c21224243917723063cfc6e18ec31e76084c099416386e2074408d41538516047a0a8c02320ad053e01190f28297058c1b8816702d6052c0a78f36829711840a9816306e2046c2448dc3090e3cfc0a581671e7a18fc0b2815082d70dc408d81698046064a0b3c15306e2058c08d8487090612240b38093085614dc953416786e2058c08d85fb02a6121c79f84891b86118477c8169088e1a7c45b414b82c60dc40a9811b090e3cfc2448dc308c205b40b3816d0096058c1b8811b02963cdc0c9814f82c60dc40a9811b090e120c0a7914d06b61af20a7c37102c6054c08d8487150244120a5c37102c63cf40b684e102a6046c2438f3f0912370c0a7837508c215ac31f865f13b612bc0bd8171245234f40a5842708523be45058a1f050e207c21d815f02d6133c3e2414b82da012c0a5417b82da058c1b8811b02ef18040b7c4d3230105b60b1837102a6046c2438f3f0912370c241814f08c2115c0b68f3d02de3cdc1cd83e502ca34f440f815f1c5905c60b1837102a6046c243910482df179c8a7416d86e2058c08d844f085605a60b183711e823be40b4837102c6046c0a781530906115c1ea83e507ba34f479d82df0b7105a61cd815282cf17ec223869f116e3be20b2c371050e3be20b1c14f07160f0c1de8a40814f0dd46668c43014e35520a9c15302b30dcc1ba8f5082af0dcc1b8844d1e51054e1b883731e52053c292844d16ba0e3a0a8c0fd0e0a18a20a7c4b3071a0dd41b8834908ee3cd20a5c36f23d9050630084570ab21214218413f86ea404209ed0150fd6075c397413b96420b8c16f8e1c82730b7c59b4133851604cc8b04135851646dc099d1ad0c55004e09980190026) (ReplayFast.packedGroup 6 0x1a5c32584c500da051c2c085e9060e0afc3b3405980061fc2025c0090759009e0d583a514ed008e283805f02b500860019014801b11dc1f2400982ca009c01182ed0096159400680090102017403386b30d6a01640968457004226fc2df80a3012a120406d80d68043008c176805d0aca019c02580810d66009c02c812d08ae0e844da849d132a2594192862500e602ec00680090ac6173411985cb026a26e4217815905060694498807110e2024412783830a2605cc058872700420afc41289c30c1225fa038c02305da019c4ca80bb0102009c02c85630b9a172c2b2805d00961acc09684570742003409a842f02b20a0c4dc86c7136a1ad43128009014a062c2058ab700e212044db405980ba020435a86b300460bb403389950b66009c03980bb0aca00342e0821d137e1b1c02c80d700420db417880b3011a023c438818b016e037449882a50dba09f40b5843102b103760e681cb0ad6050a05bc02305da009c04080590b9226cc4db85150b8226fc1fe85b300e60f62059c02305da02042e489b300b226dc28a8067132a16cc0138073001a00241c1832701ee05cc39487b5030626ba02cc02305da02042e489b30b8226fc1fe805d00ce265431285b3004e01cc00680090c62270c1548059070614644d7818d2036208202cc02305da019c4ca805d0c62270c15480810b9226cc2e089bf07fa082435a86b30c4a009c03980bb00960034004809500b2023404780dd01de136443882b101f2126c4dc815909622c0413e80c70e75019e01182ed0166270c9238066816718cc02e406780ce020401182ed0166481c2df8965046626fa059c05d01021ad4033802700460bb400480b3012a0a5405182b90b8224c411e89be8167008c17689b300ba02044db84a30c4a16cc013807301de02ca046c081004e008c17685c1011e26fc11f887080cf017401182ed001a00249238633136e270c033883101f2025407784a300ba020431285b3004e01cc01182ed011a26cc059c9af0a2a0e4c0c187d108e9023602e8625010216cc01182ed0b7e26fc04689ae80cf008c176805d0c66270c92389b70946009c04086b50d66012c0068067052a0444059812d0d0902ce02e8625010216cc013802305da00242e485c1136602744df834307fa24c4404856f2449019e006800900460bb41c1805d0c66270c92389b70c4a02042d9802700e60a8415d82b901f2019c49880b3065225942e485c1136626fc1fe81368167145c0b987270e161fea02ec023069e02ec01182ed0aca0034004838300ba297419d85250a3e0e744db80b309ee10c44ca822501ee0a146f2405d80460bb400680090706020401380bb00962594051809b06660fa42df8553026a49b435e89bf093a26e44ca835b06ba08cc28980b100ba03c45d684b7113902c601182ed132a259419480810b66009c03980bb001a00240b987270e521c2c3b1821b04ee06944988343039623b407c4081804602c435c80b10102009c01180090a5a1aec19d80a2816302040138009016214b435b82bd014502c604080270046002435f8aa309f1020605880270046012c2b280b701be41b4903852924d20cf41998457097a020206fc0230a521ae2063c6c504ca098c94840b78046419a059c00d22920a6a058c52500460bb40588aa312c902c601192470412009c01182ed0162227425b80b30096002405183330a46115a058c023004e003408c80b1021e05d490940b180460bb44ca800d001202c40788095070502c605d80b1018e361c08c80bb04ca36b405b8158818f000c7e740b7801a097c5cd40b188c2084c00180231bee36546bf8043225615746e38ff3040a45f46f64067801a002403380f8811b101c2b692268103159400683a10c760084134402782fa009a033c9b701e60e0a013c027010204d406f802305da012c2b2800d0aa6059c3af9285085e0564033817112ca084467a40678aca020409a800d0096009c2a9875f250a10bc0ac80bb00460bb41418067248e05944ca4067801a037c0b392770176055c2a69218804f020406f80bb0046012c2b2800d0a961554208927702ce031c1f1808d0eaa009c033876102ae0562013c03100460bb4006800902e22fbc07c89af004e21c2046c0df01021044018840f0176008c05b857b028a02340588bef183e2f6c09c8c5c818f152c04081350046003411480c70d921ae2063c15924ee0204208802305da04bc0638965042605ea097c0bb00460bb416e817e81bf49dc06f8d0302fa008c176818512ca02040c0821108220564097814a830b037c063417d8102008c90340df810202ec01182ed0aca003416e817d026a052c4dc840d135e0e2c4d892770892230c06f842f201a26d20bfc22312ca06040bf417d8a5202020a5c04b08ae0fb425b839c825f15940069266818f008c16b80ba81030594011804b02960034004802305da49dc1c189b3018e012c04084b70a4a115c097896500fe05f40bfc1031ab505f602584b708ae158c2e586f31486104c498927f059e0e2c1cd89af11a62f6a097c525001a00241c189b30046088c82c85c114ba0cec2d989bf0c62420c09789c30b0205f4438408180460bb44d989b7001a159421889b9073202041c989ae82fb24c403c82cf0ade2922063c167018d05ee1088d5a82d7008c025852109b5059e011800d24ee)) (q (ReplayFast.packedGroup 6 0x2e3211dc1f1043508e678581f1031634c211bc213004108d602182dd03b108ce02180f8845f007459d422b836e0322113c015036a07ae0f591e682d706dc0b542218516060210ec1b703ad086e0fa91428283034c0a04217824e1d6a053c285014d085616f8124841f0a1c059420d803203e2092c02f01f21b7c09281e28417085c0e3420782ca00ba101c2df038d080601c801083ff0114068801083fb437c096411586ee04520fdc01501f107e664481731a1107de0f8921b005d07ce0f98d0a83eb1b7c01741f382e6322a0f5c1270e8507a60db802083b3084c0e3413d8426070a001c0030279075e00190f4824b000c09240c9800603220e7c0030e79032e00180ca80ef000c03b40098012409a0e5c0091705071e0018fb0838b000c90041c38006401a0c8c009032107060018d7a837f002416841b9800644420d8c003226506a6001910c8343002481c419b800647ca0c9c003249d06360018a9e8317000c5934187800646a20c2c0031645060e00191fe8303000c922417f80062bea0bec003215105ee0018b7c82eb000c529417380123ee20b8c00923d905ae00191d282cf00248b74165800649720adc0092061056600183ee82af000c8b1414b8012435a0a3c0030d99051600186d08287000c36a413780061faa09ac0031f5904be001855c825b000c3f641278006402a08bc0030dd50456004872c82270024828411180124422008c0090021041e0018fcc820b000c7f040f98006443a078ca9d1f423fba06fc00906f640e422790e90cf63b5204bc00906f640e432585fd232a121c31d86ab0cea1ef414a4089812e140c85285270111036e3a191608163000c26840a580120ddc81840a180123faa02dc0031fa90036006839c80a30a140784037850a02ea013c45d0855008e004837702463fac067845d071e433407483110045001670080051c1e01441c68ad5086638d471080371c8209940138d7908d60a0c85340279c02388401b8e4104ca009c002838b06ee42dc0d7800900063fac8d3803900b63ef400c8c82811f000c78640279c0238840018bfd004e38ec01b8e410d96028201bc1d10009009e0018005002a383c0da8027016200241bb845d0e5a0e3c76a80370ce6166a017c0030fe9009e72180051c0238840178d7900a20e34219802721dd00be7218e0f1c4201440178005071a2b5421980a51c6901d602d91a6809f0f5c10c874a805f2ff47008e0f036a390c0028e2123761d047e591b3004f09940e88e40800b383c02780751c5a38040028e35004e390401780f71c4100be13a80271c8200740288e2104ca0a0c6bc90a508c243643dc91d1216d009e0288e21003a01f406f80dd04be00bc71d81b707ea009c2358433235635e2017c0511c42037c06e825f0c9648f4219802f011e35e2017c14700fa048c06d80e505260a4418c810706da03040e3802e81bf0144710801d00fa09d41418d790246429423080db1c7609ac8a084330f2e03a47eb825f1571036e03e8503214a149c2408123098a42dc018825103922b82047c0df0f7649ea002ce2d1c4200240018051011e390400e807d20a200e40338d7922662bdc002825f1f3e42ec57f8433247a38ea047c00900060074028807d022d01d67008075000638b47218e0f1c420a14028804f00fa38d406e825f011e0294063c12324e902965b587bb1f3e2c4485b40759c86383c03a8e20812f469c04b90b680eb0a1403a4097849e0ae40e6408d8c7a037a03ac003073a1184921404f80a238840278bfd1c5a383c70081b500ea390413284c9011a38d41aa8d7880eb38b47008e0f17fa06d4710804f012e073c05d800317fa38b404b8e3b075617dc0da80510c4a106c5c3828304fa09dc6bc83551c6a02942198075083a2c140e986a7085638fc2ba8e3c814b0eac0da890105a6029421b907d0f1e118c11687e1018e15da04bcbfd036a025c05dc00321c5025e32585f700a209d4141863b1af211842478e35074e036c21b825f086648f2027ce2d17fa01447218e21009e390421c8097017638d2027ce0f17fa000c3018285170e2e2c9058fcd0fda0bcc7cf91bb035a0c8402740bb950e014204bc46902090246004914480f700242b44051974a38e405d807b00a217fc8be8e2d012235e470780031c42107c700409180120dec7f58123158a00c2028cba500f62ff471c85ff017610b4219807b1c4238e42ff8e010176024471a8a2f22fa390471682650f22014203dce39012e38047108e431c1e01ec14280f91c82099400e8b2b035e043c85b8d78821f000c20f410d8a421eca07cce39017628ba03dcbfd01f2388405d8e39145e3904132807a80a30e9c02840f9850a388203ac113224a01d207bc26501b903ce069844d157d02ee07980bb1c7602445358e34817702ec079ce2d22fa38e2078c0032009037e7cf92a1035502ee0018e011c1e38e405d8e43091635e420f8e20817702ec70740dd8006482a06dd123223e049a06bc003022902ee00184611c420a143fa87f12012206c0d58629035e46ba05bc0031fc502ce00191f68163043472040a585a6444c910400d801a0e6a048ce211c0238e41ce8091012f45f471640918912383c001808f803a3c346bc408d802a2cba040c0350cde1602038c0030711019e24792410106025c3d9405f80063ea202ec0090326) (q (ReplayFast.packedGroup 6 0x1a403a808102ce039c04380ef02be11ac141849705360d2c56e40879b26494c3d38a9481030204038925681030f5c10c80f5051a494c0a6823b1bbd01d60678dc300e311ac141811e80d3003c77c8055209a0e34073815f08662d5c78c40559e2a40f482683d700e900ce0118027006634f456a8d488067009c007803f0066007c0da822702ae1d0c02a8ad51e0a3d5c8dd80e71eb5015600780c51df2039c8dd8f3e8067009c019801900aa2b540ee8f0504fe02e47aa4055804e003c61c8f291df232d41cd839d15ce148c1f8816701ce3cf479f8081035e02a2019c03f024e1dbc0198ad51e0a09fc0e88a791eb100ce01f8127103a3ca477c839d08c2062c6e181b3091e3cfa013c07d1ea2098478740238046005402a8033004e34cc03481751ab901a68be8d3d145e118406b402380460074019802722fa34f2011c02300aa00cc013806906f608040794069872233d46998069008606c2034c25f04ca01a46ae40238066009c038801d17b2008c69e4071804e0dec03880a080ab009c04380548123010c079408786f6004401c81fa80ab015400e8033004e0dec0488011010e45f469f809f03d1024600e8091017e0e740b4919519e2350423b848702ee14246a281f1013e0a2c1a24091a2fa34ea02ac03317b200cc0488d490066009c02a8113007203ce67a8d5702d634ca048c02702ee00cc6a4839b073a120c23b848708ae103c8a7860121d219f404840df850a019616e81068067009c0198065003a00548be8c3880cb0194013803f028a3ebc0b4823d1e25032611381871889031661c82271e7502fe0b4860102962bc42c4838d0896110416380bf0bd645b41cd4065807e0192044c03f028e3e7c044822115fe3dfa044cddd03da3792043c6010fad013e6e68aff1ea500ce0198027009e00748be81c2809f00cc01380c5009e021c0a880890d4e03ca027c03f028a3ebc02780f301be03240b4823d0f4903ce01f8211226a06e46f240c5807e050c38a8601009e0314230818b226a2a3a065c37b01cd03260ba80cb1bc50316218839d098202b46e64033804e00cc00e917d1df100ce0138033009e36d459a80d51e2902261bd8088806700cc01380c900aa007456a8169073604c46d880c51dfd0326019801d004e45f477b40558c020152061c03f028e3e7c06440558a7a1224091804709aa0152023c4890f65008e01180f28067009c061919507360e741ea847702ee044c1f18047006606bc108811703d636e2061c1690471013e0bb860106f6028454980470282030c8d34027804e013c0b7c0010489015e16e805a809f34cc0278027002a310c0bf804f004e007479a816f05ba0e4484682750506376c02b81011ee105fe0278f0e822b086c010408395fe404c5994075843247ac3cd8ae4809f009c041817f0722005402780750b1244d416e908d04ea0a0c0f38057189a17f408a80a50f41079e1bb80e71bc9015e2c4837700224294281804700ae092c3f94075802a000416e807503ce082c62441e7a11a09d4011810102a7016c7c44075a11a0a0c000820b1bc1013e013817f009e01d42c4824b1e3101d6013808302fe00542348153185e0ddc00c8cad1b6a004403a838a809f009c0418015185e013c78a846b08c2084400083d71b6a1ecc852815d04ea4092027cf150002013a0bfc17f002a007461c81c385ba423413a82831b8649dc281417f803a3be208dc7c30ee21eec7cf91bb033246ca041c083004e05fc1bc80e7023505fe00e85891e52092c0f34083804e046c00a8019003a000404181dd02fe07c456a81c281073be479d8f2918723e940418dc28237046c01341e79eb644d4782411b8032007408d81dd047605fa0eecad52476330a08dc11b1df1070e02f8f56832b333c91d8f3682ff3d5456a8f388113022405040279b02009a0a8c22b1ef503268b38f10812744ac77c406d84ea1dea02ecb250ede1d6c01f805d047a0324789823f05ba065412d405d964a1dbc3ad803f0422021c06481af00ba01b43538f1502ea3e22036c0b117123c5202ec58700da0b340ee81e7032a1f6412d85db1e29009e0bf80271aa900ce1cd839d0066148c06183f0804f009c02e8d59008607c4703875b162a34ca013c05d0b0e35241bc804302a2068469980271aba357c69e84390f122a5202ec05d01260de401f8e070eb608f47898f9d02ea3e040b38f82812700fc11c806585ba08440e1405d80ba019401f8e070eb61d0c10891ef1e223e740ba8f7b01263df2032c22b1ea5017602e8ad50b0e0de40d08151007e050c7f88e070ede0194058d18502ea3e3a032cef915de3c5a02ec03f1c0e1dbc782918502ea3d6c02e8f58804f09346af8d3300ca33d40138d5d04ca02a405881af216e2f62126c5fd014907b60db91ba83670a14315418b850606020b2c1b5002a02de00180f8810f062c1eb81f1042601040c5808702ca03240a38187016e07b4193880303661ba42db84672409092601e824881bb03740cc80ba841b00f4106408780820844043814482030f5c080877b0e9d04f616e813c849717f40a54249803603e2062c3d50189091e0218244847f0b7411f403b803200ec598424585ba0492121d14716d5013e0278197832e017a110c46f0441090616e85a103de08fe12e81a503b907ae01f81ea8437065c10d423d8422) (ReplayFast.packedGroup 6 0x56401283d520e636d2012c28b0389008e01180a9002e081c6928d6115e200140178d5f05c2009200bc01d002a370c61c8017008d02a601180a91a4a35845768d5a8153008c10380a9003a3cec5768f40814b35cc65a80191cfd008e0688022812336340048da280472bc48ca80911a4a008c68a409181220014058919d014902c66c680231b4502960c080a51dca0a1c759409195e2465404840af8c863a7a048c0a1053602a40048e9b1ce636340d38091000a088c56840a99cca007476140a580123a6c74f8d8d043203fa050cd3d003a345204bc2dd038d024692d8aaf22e9011e2448047214a3fb485b408d971e367a043c28700c9020614280dc80ef042c0e3405f803232fa02bc2df02090156000805e802f033c02b4013802e004a029c0cf0a05012e2088052806f010c03b402d850a01940024027801239ca012c7711fb100861bd81fe801300840128019003a012c0138009004600b41bd803722fa015201bc0d1005b006400e8037005a2e5a010c0250042012a012c087001202040124087801202047a980271eda012c5788f7f03820012040c09100460204043808d012e0dec03a8b4b01f1025e0db8dcd037e075c63c408d804e02340488f50811b008c0138087009606fc666803d03de2dd407887311ee2205c04683e7050a29fa046cf750d4e3dc2043c081036e012c0138b7905ba010c369810503e237bc0a68d7c8103023c02540718466001202ac173196d00960128b30806f33640888f42804f009c0388009006e06dc02a828315fe1d047e5825d00cf0b740024055846e02a201bc0370032009c038807d00123ff414180050ffe06547bc4037804e01c4033808f036e003c5db803700aa494c073925680cf009c0388009011e3ff2010c1b70002008202fc1b70005015e0338112805b0a0c06e4009805a0024007804b00ae017c040800505ba054c7d2805b1b25020606a80e71ee9017e02b804b0012037c5d24057809600b40048057000a003c03e805f05ba01540a980e71f1e09947f3817b1f0a48ec66a405f9e7a3cfc13285fd01ce056c79d8f3903e200bc02f87390002068a02bc04b005a0024040800515aa015c3d3918480af015c7ac4081850a01f407b8f3c8097002481e80278012012c0138023010200140578bae81030e2c1c684ff1e3217f405280d902da0f4202ac0430102063a025c009014240f2013c009207a00240138ad500463c141c6843316d61eec099904c804f18940048087045e009c05880d51e1d009e782802702d23c4c83f8ef8805b012c004800f00aa02340b3838d089600b47ba408d811a012c004800f02ce025c00240558012012c02a8ba501a2299479a409781a2190c7b840558096025c56a8054812f012c0468009001e059c01380d3000a02dc04b80df00c102de7ab8fa51b9901867c58fa51bc9012e004808d016e0744030402d809600b2030c07d001e059c79d80611e7e012c79c8135025a3ebc7cf81e123be0a0c5db40b780fa003c0b380b7009600b43368f28816f003c0b380b715aa3d5c7ad86431c6902de03e800f02ce3cec0288f3e811b0024046903c8163388478a804316f63c64109858301b5009e0138f34815f005461740a1810e0022046c00903a2021e03e8ef8806707240954009801201c40028023006645f40048015003a30e40118009003a0064002807100660dec0b9808d18ee32ac7d280d5197500ce00c803306ee05cc6664033803a05bc77d4009806645f40198071000a008c1bb800902e600e409387370eb61dbc66680871e1d02360bb8601152602340a04033806602466c08004811b02f48d34075808a0282027c217162900ce03a8071000a008c02181c1024e1d6c7ce9075006648a40278f8080eb01d477c4089873e2a3c6ed92091ee901d689c800480e3001403a816f00e1021e0218240810b010c0ec4071804601d400e801900e1020e02180928103065c11b4075975e0012038cef9022232b2010c125004204dc05d825703aa3f5c0ce406984220452030c469050a04b404681fc80bb06dc05b4055a2fa3d42027c3790b0e05a40d08f7480673d440b48f548047001401180d10066008c027805d00aa13f46ab80911a650156007805500c201a47b68f71019e039c6ed8f750506020a034c055003a01d4038800f24ae039c929811b0485018602a83d7043203d47fe91ef0e7e3ebc7ce4055801e0154788903d209a039c0db815f010d0176027805d00d201846aa4069801e01a40a880e7019e0222034c03f028a408406481eb07ae08640d78b290109013e034801d0102013c27e8d570123033c0e88cf516863572027c01d0162003c04880a902be013c05c80e71fee02fc57f8b430e8602bc7c740bf95aa3cda05ccf7b1e762d0c0e88f88809f03bc7ab804f01ce1d0c0578f5a8153003c92b8ffd01ce06dc9298ff70152364a058cf6d1e6a033c0e88ddb16863dca048c21901220a0c84e87411f9609640cc8020812307a47fe40879e322c748db40819e0a2b5477c406980ba01a4067809080d3003c01f81270ede01a40a880e71fee02c2034c03f027901760618d328067008c0688023006601746aa80690002091469940699a66018603080cf19e9017602e8015003a01a47878f351886033c1c68ddb03a203641418f73006a29e40d78fda80d3017400e8391001e)))) (q (q (ReplayFast.packedGroup 6 0xfc1bd83790092007c24b829b044a25cc0258073016a00b2025c37906f6089424b8da31a4a057c1a58916806728fc007922f251e053a016c37b06f2125c112887d134608c405583251fca1bc2005c209001600fc1bb80051d860dec76d8eb301f60b74021876d005a368a005c37900160ce402580990a56058422c83ec806300fc0058031024600cc05a806307aa025404e4063807e0dec01881231b460de476d8b171d9900ce1bc8d250452088c037896d02063b82018c03f06f2007c0198031018202d46928035035e018c037cecd07ae3b82031c07701be088c1bc8229001e273c453896d031212bc03183b106fa27cc03780e5230e261c831836d055a254c18e812105f608b43878ba106ad01be005804901c601bc81b8ad90c06186c2c5808080c7003c4f180630376039206fc3771d8502064688279140100ce9178077007e003c2b08035006200cc15f812901ca418c03185ad010101466928da302f2119201fc051007e0376091922e817f0dec0078379024642dc05d80bf0e320ae401880c1039902fe1bd800f06f20cd401880e901822bd205dd0a51fda1eca028c0050086036409780dd05ba02e201fc03f0172001404682dd01ba04ba01fc03f01b2002400280bb118a082405c808d05ba1db43c18050817700243578086807f02fc04d807701b200fa04dc00b016a025404d403f81720dec0e98005007e0bb416e80df137900fe1bd8377007e33ac05d8d3281bf0dec1bb912b16cd02fe10480050172023416e81e50eb6037400480be81bb00141bd837703a60bb44de8aeb01c22d9a064c0c901f1036e699818500ed013e0f8804f017103660048076816f009c05b40d79cfa0024799401b803a006a06acdd901f1034e74680091ed1032e7578b191d7d015602a821501710206692802f0dbe3b7c77081031719006e03b801b010103260208d48817302e40b18e72818f01dc0b98c9e818b034c24585fb004610c2061c08924a2122c08691c4807b00f465a404786f6011a05cc0271df1029e0208cf4809b00f400d859e804f029c013804c814f013400280a7001201647e591851d3d029e0268009014d01368be804c812f00f463c404d812e01340468f0f042a3dda057c21d1ed1025e0268097247601647f8838d08660014943820d19ad022e020808a8033099400c4097812e3dbc02c8ff1012e0e342198005250e3e1a04bc04d03e200bc36f8097000a41d47278f1e812f013402c8ff1005e1b7c1c68433000a41d49438f1a811701a407c408380823562028c2831b3101367508b0103a23a5c00282e31ce6022c74e401980320142011c5f70099000e05c80228003000400140779a2a399403b8e89012e3a6c0418e72812f025c1bc80051ce644d40738e9e80ef01dc74b8e651ce6030c74f828515c61d0440d80ae818702fc04bc0971ce502fe3538086814f064404340979d420186020806080ef021c03b80cb014d01de0208e65042201dc10180971c11029e73280a71ce501de03b8e7a814f029c74f40bd85be07da05dccf501f634f2036c7151f9601b2028c05103de1d4a036cff105c21334102806d04b902e600e80191981017e00e805e816f007400a8c388163091c00240af88d218aa056c07d1cfd02a616f80a0809f010c027405185be0142050c1f500a300f4028408981a60222049c213027d004e0b9801281230dec03a408f84263f7a036c06d0291021e0438e9a8113122c5c840879ce63994041c235000902060b98c92802f005c0024065810203e2030c211040501460f781e2802f2b5400b8e73002e020a016c27500a5005e006837900a2005c130802f04661b7c0164017802e39fa028ce65002f44e400b80090276023409240179d860144843800d04c2005c69281bf194607bc14f825f018e2a1a028c01701f6368a016c0a505ba403c0b980a0802f2b540068f0f1e6a005c76d8e97001a00740048f7705c2041400683910326060c0448d54802f00347b88f0f046a3b6a006d19515e2003478c800d1b6a00b49148016805b0144006802c80a30034759402d831a3c52006c017245200b40068061000900b6016800d801a368c0438ee4801b035456a800d00a236746dc8d77008607641718dbf00123622028c00d1e2a003402880651e32084c0849160811b010c0024065831a3c02028ceb3001b00340288dab1bea037c6bf4051801a01446c182351b5d01460288d75011a08ca006c00d00ca395c77a806b85ba06a2032c06b00ca024c047801700e6106c1bc800901223a12049c0b3020a0b7472c40918036037c72481f880cb019470a400d801a02440c68087850e021c0598e1a801b05dc00640919dca3e945768e5c801b003400bcad5002d008e743801b193d005e00b8d330082024c7394017800a008c00b8d1501aa35840218214802f02a400b91951b19005e0548391000a00fc00b809105c246546d181270ede3f647e88a8f145e378a048c0a9015a465404840ada32a379a054c0a91cca02b409c8ea0815b035401140a9800a02a457882e1007e02bc09380ad23d102be00e820f1e7d02a601180a915e202b48ce8180815b00fc0a18715050e02b40ba84c121d23e3a054c01d01aa3d0203dc03f05c2066a023c5ff00f5009601786df1725008e0118e9b1ce6399457880af0009008e0118eb31e2a34cc10c8af11e32) (ReplayFast.packedGroup 5 0x7e1bd82df00b6072c0b885fb020a3e3a008c00f005a007c02a800f005a007c0b48011033e022c6a3401f806e00440b4801f1e8e2c7c6b5401f82d2004401b8035003e341c015c069005500d66b280351f29004601d808706f6004401c804522fa019402f80f8807700dc007808700ce122c002837b007e28bc01d80090f56016c66f805519d100f60488066806f0dec01b8087003a01b45984037801e009c043800900de00f41bd801300923d3c10980371c650126033806f007a021c00482df00b6028402480c5012232f2024c2df02ca30f4047804880df00f4043800f00de009c5ea809f161a000424a406f810e0146045800e807b003c01e8067010e0024013809f0276030c3678275050a35140288f4c807b003c0138087001e00240058067007a04ec03280a100b632fc0628cbc80db00e4008406b801a0dec01f8cca80c700343c5806280cf01ac0078067035101ae0358bef001e05946c6406b801a37348be800f00da01dc06c806b1b9600d4678406d801600bc04b80a50b3d01ae053912a80333d6400c8f5c8063003401840639d820d9469d401b968a2d22003c0070035018600380c680a7001c0364013800e004a028c0070201012e00381f2807f001c0b9400b800e002a008c007002100d603080b88067070405c402b830602e2003c00f039e00a40198283035a084c01480330506009c003803f00fa00ac06b817d1c5500ae0978027005602b401f402b9fe6002401f802900fa106c019801716da00142118461016e3d0479d839f00f613f2003c02900660a0c0e781ad035604bc0d78209006600fc2358029050601f4003879d0e060e5457280ed01fa0f540ae807f023200ac051803517a900fe068803e809345f461f403f809600fc02482471ff1012e7338049807e00cc0358027007e00cc717810f1c0500fe05c8eb48067033c0198dc300fa37a2019c0271b45007e1708084802b005400f403181723ac2016c027001d00a605c800e803f08cc706400f9d6602c4732400b82e600b400580310b6600fc1bd837706f2007c0078073016a3efc0198da3092e0a6c11289a310fa17045098a4900523ac41438ed6805301247748a59005101260658eb480670374007c033001600c42b08123017e01242e585e3001e0cf419b8052801f048c01a837b001e0de40e480bb06da440c0aa81bc80930cec10f80c111b900ce01f837b1a4a002c1bc8497044a0d2c4fb891700fe01e44b9887d0676030410f400b801600b40918032805b00c401f800506f61a9c0e982ed0ffa40ac4de400b800a002c018803f005a026c1bd86a703a61ff435a8050805b001400580310b66)) (q (ReplayFast.packedGroup 4 0x8464a802d049239fa006c00f004e001c008800d1d1e008464c8e8300363812008c011005a00840038cb9003a08cc6434011805a003c0048007001a00447a48b691ed5004605480b8800f00440168169001a00640038f331e5a39f402a8ec0800f0064008803102d200341bd8007003e00dc007802300ba034a011c2df00aa04147b3401f801a0064008837b000e3a24008803102d2003400f800f015202ba00fc011006205a4006801f00463b6401a8d25004a072c7694035807a00c2011c00d02d20044011820700d6354a011c011001a01547a9401f9942332c02a8cc480330044018806702d2003400f80350112122c0e58023010e006466140358022003400f803102d200d401bce631d2a015c7494035801a05a40088031006a3b640548ca0806b00440188169001a083466580571991007e008803100ce00b40b4800d06f6007c73e8ec1006a3cc4142807500c500d6008802d001a00c40b4878b00ce022424581cb0046016c797401f802200c4033837b00ea0034008837b000e004400680c8802300a4008802d02d2003c73f808d005e0134033807706f62cc4009806100ea030c16f81051939004600780b90022003c00f8035005e44ac80480eb03b60baa01ac02d02d204ea00fc10500b6007c2c2816906f605c402385fb1f31) (q (ReplayFast.packedGroup 3 0x21c002804301aa3a7c3538001000a02e408e8043000e3a82004c005000202e416e807706f2047400b8013012600cc74d92091d3d001e02980588007001c0018c1b002a398a003c0031d1202dc0384003805a000c0038ec11a4a01048958e62800f000c03b802d000e0074064400780ee035c0158d3a800700a4007800b19863a2400480a91eb90006007800d0116003c003800d0002000c06c80db1a15001e0018007001e036400680111a6e35bc066808302490046028800d80ee000e0168019001a00440078009004201cc1bd80010006013c025400183e202e416f80bd016600bc00086df034a077a00cc20d0023) (ReplayFast.packedGroup 0 0x1480b1005a003c00180011d2d000e73f80090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34480 : (runProg 6 (evenMask 217) (s34480,get4 s34480 0) p34480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s34480 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4644,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),(R Z6790 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2936 113),(R (R (R (R Z7403 u37 37) u77 77) u82 82) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z321 u3 3),Z4034,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1373,Z5068,Z1373,Z1373⟩,⟨Z2225,(R Z6936 u77 77),Z2225,Z2225⟩,⟨Z3156,(R Z7525 u82 82),Z3156,Z3156⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4211,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5305,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3427,(R Z7695 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z775,(R Z4430 u100 100),Z775,Z775⟩,⟨Z1727,(R (R Z6307 u77 77) u89 89),Z1727,Z1727⟩,⟨(R (R (R Z2678 u100 100) u114 114) u115 115),(R Z7304 u77 77),(R (R (R Z2678 u100 100) u114 114) u115 115),(R (R (R Z2678 u100 100) u114 114) u115 115)⟩,⟨Z3615,(R (R Z7808 u37 37) u101 101),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z152,Z3858,Z152,Z152⟩,⟨(R (R Z1196 u83 83) u85 85),Z4702,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6813 u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2996 u114 114),(R (R (R (R Z7436 u37 37) u77 77) u89 89) u101 101),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z351 u67 67),(R Z4082 u100 100),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1413,Z5140,Z1413,Z1413⟩,⟨(R u48 Z2247 48),(R Z6962 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3207 u128 128),(R (R (R Z7545 u37 37) u82 82) u101 101),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z591 u10 10),Z4243,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1574 32),Z5727,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2431 112),(R Z7097 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,(R Z7721 u89 89),Z3456,Z3456⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4490,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1819,(R (R (R Z6419 u37 37) u83 83) u101 101),Z1819,Z1819⟩,⟨Z2774,(R Z7323 u83 83),Z2774,Z2774⟩,Z3654⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3877,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1229 96),Z4770,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2164,Z6850,Z2164,Z2164⟩,⟨Z3055,(R (R (R Z7465 u37 37) u77 77) u101 101),Z3055,Z3055⟩⟩,⟨⟨Z391,Z4142,Z391,Z391⟩,⟨(R u96 Z1451 96),Z5197,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,Z7000,Z2295,Z2295⟩,⟨(R (R u127 Z3262 127) u128 128),(R Z7588 u83 83),(R (R u127 Z3262 127) u128 128),(R (R u127 Z3262 127) u128 128)⟩⟩,⟨⟨Z638,Z4302,Z638,Z638⟩,⟨(R u32 Z1628 32),(R (R Z5998 u37 37) u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),Z7132,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3503,(R (R Z7747 u37 37) u101 101),Z3503,Z3503⟩⟩,⟨⟨Z1011,Z4539,Z1011,Z1011⟩,⟨Z1966,(R Z6718 u83 83),Z1966,Z1966⟩,⟨(R u127 Z2822 127),Z7353,(R u127 Z2822 127),(R u127 Z2822 127)⟩,Z3704⟩⟩,⟨⟨⟨Z287,Z3983,Z287,Z287⟩,⟨Z1311,Z4924,Z1311,Z1311⟩,⟨Z2189,(R Z6886 u77 77),Z2189,Z2189⟩,⟨(R Z3101 u128 128),(R (R Z7491 u82 82) u83 83),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u74 Z501 74),Z4174,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1485,(R Z5258 u100 100),Z1485,Z1485⟩,⟨Z2348,Z7027,Z2348,Z2348⟩,⟨Z3333,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z736,Z4370,Z736,Z736⟩,⟨(R u96 Z1648 96),Z6129,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2516 113),(R (R Z7151 u37 37) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3536,Z7782,Z3536,Z3536⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4590,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2013,Z6745,Z2013,Z2013⟩,⟨Z2872,(R (R Z7373 u37 37) u101 101),Z2872,Z2872⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z4662,Z1148,Z1148⟩,⟨(R u48 Z2048 48),(R Z6797 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,(R (R Z7410 u77 77) u82 82),Z2962,Z2962⟩⟩,⟨⟨Z328,Z4052,Z328,Z328⟩,⟨Z1378,Z5077,Z1378,Z1378⟩,⟨Z2230,(R Z6942 u77 77),Z2230,Z2230⟩,⟨Z3167,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3167,Z3167⟩⟩,⟨⟨Z548,Z4218,Z548,Z548⟩,⟨(R u96 Z1547 96),Z5383,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2390 112),(R Z7078 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3433,(R Z7699 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4442,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1737 u50 50),(R (R (R Z6318 u37 37) u77 77) u101 101),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u113 Z2718 113),(R (R Z7309 u82 82) u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3619,(R (R Z7812 u37 37) u101 101),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3862,Z160,Z160⟩,⟨(R (R Z1200 u83 83) u85 85),Z4722,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2121,(R Z6817 u83 83),Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7443 u77 77) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z372,Z4098,Z372,Z372⟩,⟨(R u32 Z1420 32),Z5144,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2254 48),(R Z6967 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3249 127),(R Z7553 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z601,Z4254,Z601,Z601⟩,⟨(R u32 Z1580 32),Z5744,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7102 u83 83),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3464,(R (R Z7733 u37 37) u101 101),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4502,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R (R (R Z6501 u37 37) u89 89) u101 101),Z1828,Z1828⟩,⟨(R Z2781 u114 114),(R Z7327 u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3672⟩⟩,⟨⟨⟨Z247,Z3915,Z247,Z247⟩,⟨(R u96 Z1238 96),Z4775,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u74 Z2169 74),(R (R Z6859 u37 37) u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3078,(R Z7470 u77 77),Z3078,Z3078⟩⟩,⟨⟨Z403,(R Z4150 u100 100),Z403,Z403⟩,⟨(R u96 Z1458 96),(R Z5212 u100 100),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2308,Z7007,Z2308,Z2308⟩,⟨Z3317,(R Z7594 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R Z644 u9 9),Z4322,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1632 32),Z6026,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2473 112),(R (R Z7137 u37 37) u101 101),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3509,Z7762,Z3509,Z3509⟩⟩,⟨⟨Z1035,(R Z4554 u100 100),Z1035,Z1035⟩,⟨Z1970,Z6726,Z1970,Z1970⟩,⟨(R u127 Z2833 127),Z7360,(R u127 Z2833 127),(R u127 Z2833 127)⟩,Z3710⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3990,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1329,Z4996,Z1329,Z1329⟩,⟨Z2203,Z6892,Z2203,Z2203⟩,⟨Z3115,(R (R Z7495 u82 82) u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4190,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5262,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),Z7035,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3384,(R Z7616 u83 83),Z3384,Z3384⟩⟩,⟨⟨Z740,Z4386,Z740,Z740⟩,⟨(R u96 Z1653 96),Z6158,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7161,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3555,Z7786,Z3555,Z3555⟩⟩,⟨⟨(R u21 Z1096 21),Z4600,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2023,(R Z6768 u89 89),Z2023,Z2023⟩,⟨Z2879,Z7377,Z2879,Z2879⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3832,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u21 Z1160 21),Z4678,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2065 112),(R Z6802 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2978,(R (R Z7416 u77 77) u83 83),Z2978,Z2978⟩⟩,⟨⟨Z335,Z4062,Z335,Z335⟩,⟨Z1396,Z5100,Z1396,Z1396⟩,⟨Z2236,(R Z6949 u82 82),Z2236,Z2236⟩,⟨Z3181,(R Z7535 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R Z560 u67 67),Z4227,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1557 96),Z5459,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R Z7085 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,(R (R (R Z7706 u37 37) u89 89) u101 101),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4458,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,(R (R (R Z6369 u37 37) u82 82) u101 101),Z1765,Z1765⟩,⟨Z2750,(R Z7314 u82 82),Z2750,Z2750⟩,⟨Z3637,Z7833,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3868,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1209 32),Z4737,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2135,(R Z6833 u89 89),Z2135,Z2135⟩,⟨(R u127 Z3031 127),(R Z7448 u77 77),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z378,Z4114,Z378,Z378⟩,⟨(R u32 Z1430 32),Z5160,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),(R Z6989 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3253 127),(R (R Z7579 u83 83) u89 89),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z620,Z4270,Z620,Z620⟩,⟨(R u127 (R u96 Z1602 96) 127),Z5879,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2458 48),(R Z7119 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3489,Z7739,Z3489,Z3489⟩⟩,⟨⟨Z990,Z4518,Z990,Z990⟩,⟨Z1924,(R (R Z6538 u37 37) u101 101),Z1924,Z1924⟩,⟨(R Z2786 u114 114),(R Z7343 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3680⟩⟩,⟨⟨⟨Z262,Z3931,Z262,Z262⟩,⟨(R u96 Z1245 96),Z4782,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2176,Z6866,Z2176,Z2176⟩,⟨Z3086,(R Z7480 u77 77),Z3086,Z3086⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4160,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1472,Z5223,Z1472,Z1472⟩,⟨(R Z2319 u37 37),(R (R Z7011 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3321,(R Z7599 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z695,Z4338,Z695,Z695⟩,⟨(R u32 Z1637 32),Z6061,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2478 112),Z7143,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3515,(R (R Z7769 u37 37) u101 101),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z4562 u100 100),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z1974 u101 101),(R Z6735 u83 83),(R Z1974 u101 101),(R Z1974 u101 101)⟩,⟨Z2861,Z7364,Z2861,Z2861⟩,Z3721⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4006,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1352 74),Z5059,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2211,Z6897,Z2211,Z2211⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R Z7513 u82 82) u89 89),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z518,Z4195,Z518,Z518⟩,⟨Z1519,Z5266,Z1519,Z1519⟩,⟨(R u48 Z2362 48),Z7058,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3392,(R Z7621 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z748,Z4398,Z748,Z748⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6253,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z7167,Z2647,Z2647⟩,⟨Z3561,(R (R Z7799 u37 37) u101 101),Z3561,Z3561⟩⟩,⟨⟨(R u21 Z1102 21),Z4614,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2027 u101 101),Z6772,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R Z2890 u128 128),Z7386,(R Z2890 u128 128),(R Z2890 u128 128)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,Z4688,Z1167,Z1167⟩,⟨(R Z2079 u100 100),(R Z6808 u83 83),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2988,(R (R Z7421 u77 77) u83 83),Z2988,Z2988⟩⟩,⟨⟨Z346,Z4070,Z346,Z346⟩,⟨(R Z1409 u89 89),Z5127,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2240,(R Z6954 u82 82),Z2240,Z2240⟩,⟨Z3190,(R (R (R Z7541 u37 37) u82 82) u101 101),Z3190,Z3190⟩⟩,⟨⟨Z565,Z4234,Z565,Z565⟩,⟨(R u96 Z1561 96),Z5658,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2410 48),(R Z7090 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3451,Z3451⟩⟩,⟨⟨Z897,(R Z4474 u100 100),Z897,Z897⟩,⟨(R (R Z1812 u100 100) u115 115),(R Z6409 u83 83),(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨Z2764,(R Z7318 u82 82),Z2764,Z2764⟩,⟨Z3644,Z7852,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z194,Z194⟩,⟨(R u32 Z1216 32),Z4762,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,(R (R Z6840 u37 37) u101 101),Z2144,Z2144⟩,⟨(R u127 Z3044 127),(R (R (R Z7461 u37 37) u77 77) u101 101),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z383,Z4126,Z383,Z383⟩,⟨(R u96 Z1444 96),Z5184,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),Z6996,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R u127 Z3258 127) u128 128),(R (R Z7583 u83 83) u89 89),(R (R u127 Z3258 127) u128 128),(R (R u127 Z3258 127) u128 128)⟩⟩,⟨⟨Z628,Z4286,Z628,Z628⟩,⟨(R u96 Z1606 96),Z5955,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2464 48),(R Z7124 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3496,(R (R Z7743 u37 37) u101 101),Z3496,Z3496⟩⟩,⟨⟨Z995,Z4534,Z995,Z995⟩,⟨(R Z1948 u37 37),(R (R Z6606 u37 37) u101 101),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),(R Z7349 u89 89),(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩,Z3697⟩⟩,⟨⟨⟨Z275,Z3974,Z275,Z275⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4916,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2180 74),Z6871,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3093,(R Z7485 u77 77),Z3093,Z3093⟩⟩,⟨⟨(R u74 Z489 74),Z4168,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u21 Z1481 21),Z5247,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2344 u77 77),Z7016,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3325,(R Z7604 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u74 Z716 74),Z4350,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1643 96),(R Z6109 u77 77),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),(R (R Z7147 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3522,(R (R Z7773 u37 37) u101 101),Z3522,Z3522⟩⟩,⟨⟨(R u21 Z1050 21),(R Z4578 u100 100),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R Z2001 u37 37),(R (R Z6740 u37 37) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2866,Z7369,Z2866,Z2866⟩,Z3741⟩⟩,⟨⟨⟨Z309,Z4022,Z309,Z309⟩,⟨Z1363,Z5064,Z1363,Z1363⟩,⟨Z2218,(R (R Z6924 u37 37) u101 101),Z2218,Z2218⟩,⟨(R u127 Z3135 127),(R (R Z7520 u82 82) u89 89),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4203,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),Z5287,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2376 112),Z7064,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3397,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3397,Z3397⟩⟩,⟨⟨(R Z771 u77 77),Z4410,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6278,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2672,(R (R (R Z7299 u37 37) u77 77) u101 101),Z2672,Z2672⟩,⟨Z3578,(R (R Z7803 u37 37) u101 101),Z3578,Z3578⟩⟩,⟨⟨Z1121,Z4630,Z1121,Z1121⟩,⟨(R u48 Z2032 48),(R (R Z6779 u77 77) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2924 113),Z7395,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4650,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2946,(R (R Z7404 u77 77) u82 82),Z2946,Z2946⟩⟩,⟨⟨(R Z322 u3 3),Z4038,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1374,Z5069,Z1374,Z1374⟩,⟨Z2226,(R (R (R Z6938 u37 37) u77 77) u101 101),Z2226,Z2226⟩,⟨Z3158,(R Z7526 u82 82),Z3158,Z3158⟩⟩,⟨⟨Z541,Z4212,Z541,Z541⟩,⟨(R u32 Z1534 32),Z5368,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7074 u37 37) u77 77) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3428,(R Z7696 u89 89),Z3428,Z3428⟩⟩,⟨⟨Z777,Z4434,Z777,Z777⟩,⟨Z1730,(R Z6313 u77 77),Z1730,Z1730⟩,⟨(R (R Z2679 u100 100) u115 115),(R Z7305 u77 77),(R (R Z2679 u100 100) u115 115),(R (R Z2679 u100 100) u115 115)⟩,⟨Z3616,(R (R Z7809 u37 37) u101 101),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z156,Z3859,Z156,Z156⟩,⟨(R (R Z1197 u83 83) u85 85),Z4710,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6814 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z2997 u114 114),(R (R Z7437 u77 77) u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z352 u67 67),Z4086,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1414 32),Z5141,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3208 u128 128),(R Z7550 u82 82),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u74 Z593 74),Z4246,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1575 32),Z5733,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2432 112),(R Z7098 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3458,(R Z7726 u89 89),Z3458,Z3458⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4492,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1820,(R Z6425 u83 83),Z1820,Z1820⟩,⟨Z2775,(R (R (R Z7324 u37 37) u83 83) u101 101),Z2775,Z2775⟩,Z3656⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3878,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1232 96),Z4771,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u74 Z2166 74),(R (R Z6856 u37 37) u101 101),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3056,(R (R (R Z7466 u37 37) u77 77) u101 101),Z3056,Z3056⟩⟩,⟨⟨Z392,Z4146,Z392,Z392⟩,⟨(R u96 Z1452 96),Z5203,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2302,(R (R Z7001 u37 37) u101 101),Z2302,Z2302⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7589 u37 37) u83 83) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z639 u9 9),Z4306,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1629 32),Z6005,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2469 48),Z7133,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3505,Z7748,Z3505,Z3505⟩⟩,⟨⟨Z1014,Z4542,Z1014,Z1014⟩,⟨Z1967,(R Z6720 u89 89),Z1967,Z1967⟩,⟨Z2823,(R (R Z7354 u37 37) u101 101),Z2823,Z2823⟩,Z3706⟩⟩,⟨⟨⟨Z288,Z3984,Z288,Z288⟩,⟨Z1312,Z4926,Z1312,Z1312⟩,⟨Z2191,(R Z6887 u82 82),Z2191,Z2191⟩,⟨(R Z3103 u128 128),(R (R Z7492 u82 82) u83 83),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u74 Z504 74),Z4178,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u21 Z1486 21),Z5259,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2349 48),Z7028,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3335,Z3335⟩⟩,⟨⟨Z737,Z4374,Z737,Z737⟩,⟨(R u96 Z1649 96),Z6133,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2517 113),Z7158,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3540,Z7783,Z3540,Z3540⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4592,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2020,Z6746,Z2020,Z2020⟩,⟨Z2873,(R (R Z7374 u37 37) u101 101),Z2873,Z2873⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1149 21),Z4663,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2050 48),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R (R (R Z7412 u77 77) u83 83) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z329,Z4054,Z329,Z329⟩,⟨Z1380,Z5083,Z1380,Z1380⟩,⟨Z2231,(R Z6945 u77 77),Z2231,Z2231⟩,⟨Z3176,(R Z7532 u82 82),Z3176,Z3176⟩⟩,⟨⟨Z550,Z4220,Z550,Z550⟩,⟨(R u96 Z1548 96),Z5385,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2399,(R Z7081 u77 77),Z2399,Z2399⟩,⟨Z3434,(R Z7700 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4446,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z6319 u37 37) u77 77) u101 101),(R (R (R Z1761 u66 66) u100 100) u114 114),(R (R (R Z1761 u66 66) u100 100) u114 114)⟩,⟨Z2734,(R Z7311 u82 82),Z2734,Z2734⟩,⟨Z3620,(R (R Z7813 u37 37) u101 101),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨Z1201,Z4733,Z1201,Z1201⟩,⟨Z2131,(R Z6829 u89 89),Z2131,Z2131⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R Z7444 u77 77),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩⟩,⟨⟨Z374,Z4102,Z374,Z374⟩,⟨(R u32 Z1424 32),Z5145,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2255 48),(R Z6982 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3250 127),(R Z7555 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u74 Z605 74),Z4258,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1599 96),Z5745,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2436 112),(R Z7103 u83 83),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3465,Z7734,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4506,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1834,(R (R (R Z6503 u37 37) u89 89) u101 101),Z1834,Z1834⟩,⟨(R Z2782 u114 114),(R Z7328 u83 83),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3674⟩⟩,⟨⟨⟨Z258,Z3919,Z258,Z258⟩,⟨(R u96 Z1241 96),Z4777,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2170,(R (R Z6860 u37 37) u101 101),Z2170,Z2170⟩,⟨Z3080,(R Z7473 u77 77),Z3080,Z3080⟩⟩,⟨⟨Z404,(R Z4152 u100 100),Z404,Z404⟩,⟨Z1463,Z5213,Z1463,Z1463⟩,⟨Z2311,Z7008,Z2311,Z2311⟩,⟨Z3318,(R Z7595 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z671,Z4326,Z671,Z671⟩,⟨(R u32 Z1633 32),Z6029,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2474 112),Z7138,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3510,Z7763,Z3510,Z3510⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z4556 u100 100),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R Z1971 u101 101),Z6732,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R Z2836 u115 115),Z7361,(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3716⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3994,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1330 u10 10),Z5007,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2204,(R (R Z6893 u37 37) u101 101),Z2204,Z2204⟩,⟨(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R Z7496 u82 82) u83 83),(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R (R Z3127 u53 53) u57 57) u63 63)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4191,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5263,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2359 48),(R Z7053 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3385,(R Z7617 u83 83),Z3385,Z3385⟩⟩,⟨⟨Z742,Z4390,Z742,Z742⟩,⟨(R u96 Z1655 96),Z6162,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2628,Z7162,Z2628,Z2628⟩,⟨Z3557,Z7790,Z3557,Z3557⟩⟩,⟨⟨(R u21 Z1099 21),Z4602,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z2024 u101 101),Z6769,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨Z2885,Z7378,Z2885,Z2885⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3847,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1161 21),Z4680,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2070 112),(R Z6804 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2979,(R (R Z7418 u77 77) u83 83),Z2979,Z2979⟩⟩,⟨⟨Z336,Z4064,Z336,Z336⟩,⟨Z1405,Z5104,Z1405,Z1405⟩,⟨Z2237,(R Z6950 u82 82),Z2237,Z2237⟩,⟨Z3182,(R Z7537 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z562 u67 67),Z4228,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1558 96),(R Z5464 u100 100),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2405 48),(R Z7086 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,(R (R (R Z7707 u37 37) u89 89) u101 101),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4462,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,(R (R (R Z6370 u37 37) u82 82) u101 101),Z1770,Z1770⟩,⟨Z2754,(R Z7315 u82 82),Z2754,Z2754⟩,⟨Z3639,Z7837,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3869,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1210 32),Z4740,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2136,(R Z6834 u89 89),Z2136,Z2136⟩,⟨(R u127 Z3032 127),(R Z7452 u77 77),(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨Z379,Z4122,Z379,Z379⟩,⟨(R u32 Z1431 32),Z5167,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),(R Z6991 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z621,(R Z4274 u100 100),Z621,Z621⟩,⟨(R u96 Z1603 96),Z5883,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2460 48),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3491,Z7740,Z3491,Z3491⟩⟩,⟨⟨Z991,Z4522,Z991,Z991⟩,⟨Z1936,Z6597,Z1936,Z1936⟩,⟨Z2787,(R Z7344 u89 89),Z2787,Z2787⟩,Z3683⟩⟩,⟨⟨⟨Z263,Z3951,Z263,Z263⟩,⟨(R u96 Z1247 96),Z4854,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2177 74),Z6868,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3087,(R Z7482 u77 77),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1476,Z5224,Z1476,Z1476⟩,⟨Z2327,(R (R Z7013 u37 37) u101 101),Z2327,Z2327⟩,⟨Z3322,(R Z7601 u83 83),Z3322,Z3322⟩⟩,⟨⟨(R Z697 u10 10),Z4340,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1639 32),(R (R Z6070 u37 37) u101 101),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2480 112),Z7144,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3517,(R (R Z7770 u37 37) u101 101),Z3517,Z3517⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4566 u100 100),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R Z1975 u101 101),(R Z6737 u89 89),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2862,Z7365,Z2862,Z2862⟩,Z3724⟩⟩,⟨⟨⟨Z300,(R Z4010 u100 100),Z300,Z300⟩,⟨(R (R Z1355 u82 82) u89 89),Z5060,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2212,Z6898,Z2212,Z2212⟩,⟨(R u127 Z3132 127),(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z519,Z4196,Z519,Z519⟩,⟨(R u32 Z1520 32),(R Z5271 u100 100),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),Z7059,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3393,(R Z7623 u83 83),Z3393,Z3393⟩⟩,⟨⟨Z749,Z4400,Z749,Z749⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6261 u37 37) u101 101),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2648,(R (R Z7293 u77 77) u82 82),Z2648,Z2648⟩,⟨Z3564,(R (R Z7800 u37 37) u101 101),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1104 21),Z4624,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z2028,Z6773,Z2028,Z2028⟩,⟨(R Z2891 u128 128),Z7392,(R Z2891 u128 128),(R Z2891 u128 128)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3855,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1173,Z4694,Z1173,Z1173⟩,⟨Z2083,(R Z6809 u83 83),Z2083,Z2083⟩,⟨Z2991,(R (R Z7422 u77 77) u83 83),Z2991,Z2991⟩⟩,⟨⟨(R Z347 u67 67),Z4074,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1410 u83 83) u89 89),Z5133,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2241,(R Z6955 u82 82),Z2241,Z2241⟩,⟨Z3191,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3191,Z3191⟩⟩,⟨⟨(R Z586 u10 10),Z4236,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1570,(R Z5666 u100 100),Z1570,Z1570⟩,⟨(R u112 Z2428 112),(R Z7091 u82 82),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,(R (R (R Z7711 u37 37) u89 89) u101 101),Z3452,Z3452⟩⟩,⟨⟨Z900,Z4478,Z900,Z900⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z6413 u83 83),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨Z2768,(R Z7319 u82 82),Z2768,Z2768⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3874,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1218 32),Z4763,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2158 u10 10),Z6842,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3049 u115 115),(R (R (R Z7462 u37 37) u77 77) u101 101),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z385,Z4130,Z385,Z385⟩,⟨(R u96 Z1445 96),Z5185,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),Z6997,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R u127 Z3259 127) u128 128),(R (R Z7584 u83 83) u89 89),(R (R u127 Z3259 127) u128 128),(R (R u127 Z3259 127) u128 128)⟩⟩,⟨⟨Z632,Z4290,Z632,Z632⟩,⟨(R u127 (R u96 Z1607 96) 127),Z5966,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2465 48),Z7128,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3498,(R (R Z7744 u37 37) u101 101),Z3498,Z3498⟩⟩,⟨⟨Z997,Z4535,Z997,Z997⟩,⟨Z1950,(R (R Z6613 u37 37) u101 101),Z1950,Z1950⟩,⟨(R u127 Z2815 127),(R Z7350 u89 89),(R u127 Z2815 127),(R u127 Z2815 127)⟩,Z3699⟩⟩,⟨⟨⟨Z277,Z3976,Z277,Z277⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4921,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2181 74),Z6872,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3094,(R Z7487 u77 77),Z3094,Z3094⟩⟩,⟨⟨(R u74 Z491 74),Z4170,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1482,(R Z5248 u100 100),Z1482,Z1482⟩,⟨(R (R Z2345 u77 77) u101 101),Z7017,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3326,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u77 77),Z4354,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1644 96),(R Z6111 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7148 u37 37) u101 101),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,⟨Z3524,(R (R Z7774 u37 37) u101 101),Z3524,Z3524⟩⟩,⟨⟨(R u21 Z1056 21),(R Z4579 u100 100),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2002,Z6742,Z2002,Z2002⟩,⟨Z2867,(R (R Z7370 u37 37) u101 101),Z2867,Z2867⟩,Z3756⟩⟩,⟨⟨⟨Z310,Z4026,Z310,Z310⟩,⟨Z1369,Z5065,Z1369,Z1369⟩,⟨Z2219,Z6927,Z2219,Z2219⟩,⟨Z3139,(R (R Z7521 u82 82) u89 89),Z3139,Z3139⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4204,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),Z5298,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2377 112),Z7066,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3399,(R Z7690 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R Z772 u77 77),Z4414,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6282,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2675 u100 100) u114 114) u115 115),(R Z7300 u77 77),(R (R (R Z2675 u100 100) u114 114) u115 115),(R (R (R Z2675 u100 100) u114 114) u115 115)⟩,⟨Z3591,(R (R Z7804 u37 37) u101 101),Z3591,Z3591⟩⟩,⟨⟨Z1137,Z4634,Z1137,Z1137⟩,⟨(R u48 Z2035 48),(R Z6784 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),(R (R (R Z7398 u77 77) u82 82) u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3826,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4652,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2958,(R (R Z7406 u77 77) u82 82),Z2958,Z2958⟩⟩,⟨⟨(R Z323 u3 3),Z4042,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1375,Z5070,Z1375,Z1375⟩,⟨Z2228,(R Z6939 u77 77),Z2228,Z2228⟩,⟨Z3163,(R Z7527 u82 82),Z3163,Z3163⟩⟩,⟨⟨Z544,(R Z4214 u100 100),Z544,Z544⟩,⟨(R u32 Z1535 32),(R Z5377 u100 100),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2388 112),(R Z7075 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3430,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4438,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1735 u50 50),(R Z6315 u77 77),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2708 113),(R Z7306 u77 77),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3617,(R (R Z7810 u37 37) u101 101),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,⟨(R Z1198 u85 85),Z4711,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2110,(R Z6815 u83 83),Z2110,Z2110⟩,⟨Z2999,(R (R Z7441 u77 77) u89 89),Z2999,Z2999⟩⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,⟨(R u32 Z1418 32),Z5142,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2249 48),(R Z6965 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3210 u128 128),(R Z7551 u82 82),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u74 Z594 74),Z4247,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1577 32),Z5738,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R (R Z7099 u37 37) u83 83) u101 101),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3460,(R Z7730 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z941,Z4494,Z941,Z941⟩,⟨Z1821,(R Z6446 u83 83),Z1821,Z1821⟩,⟨Z2776,(R Z7325 u83 83),Z2776,Z2776⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1235 96),Z4773,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2167,(R (R Z6857 u37 37) u101 101),Z2167,Z2167⟩,⟨Z3075,(R (R (R Z7467 u37 37) u77 77) u101 101),Z3075,Z3075⟩⟩,⟨⟨Z398,Z4147,Z398,Z398⟩,⟨(R u96 Z1456 96),Z5209,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2305,Z7003,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7591 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z641 u9 9),Z4314,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1630 32),Z6014,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2471 48),Z7135,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3506,Z7752,Z3506,Z3506⟩⟩,⟨⟨Z1015,Z4546,Z1015,Z1015⟩,⟨Z1968,Z6721,Z1968,Z1968⟩,⟨(R u127 Z2827 127),Z7355,(R u127 Z2827 127),(R u127 Z2827 127)⟩,Z3707⟩⟩,⟨⟨⟨Z289,Z3986,Z289,Z289⟩,⟨Z1316,Z4932,Z1316,Z1316⟩,⟨Z2193,(R Z6888 u83 83),Z2193,Z2193⟩,⟨(R Z3104 u128 128),(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4182,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1489,Z5260,Z1489,Z1489⟩,⟨(R u48 Z2350 48),Z7029,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3337,Z3337⟩⟩,⟨⟨Z738,Z4378,Z738,Z738⟩,⟨(R u96 Z1650 96),(R (R Z6137 u37 37) u101 101),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2519 113),Z7159,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,Z7784,Z3542,Z3542⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4594,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2021,(R Z6765 u82 82),Z2021,Z2021⟩,⟨Z2876,(R (R Z7375 u37 37) u101 101),Z2876,Z2876⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1151 21),Z4666,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2058 112),(R Z6799 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7414 u77 77) u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z330,Z4056,Z330,Z330⟩,⟨Z1383,Z5091,Z1383,Z1383⟩,⟨Z2232,(R (R Z6946 u82 82) u83 83),Z2232,Z2232⟩,⟨Z3179,(R Z7533 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z557,Z4222,Z557,Z557⟩,⟨(R u96 Z1549 96),Z5398,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,(R (R Z7082 u82 82) u83 83),Z2401,Z2401⟩,⟨Z3436,(R Z7704 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4450,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R Z6357 u82 82) u89 89),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨Z2748,(R (R (R Z7312 u37 37) u82 82) u101 101),Z2748,Z2748⟩,⟨Z3632,(R (R Z7814 u37 37) u101 101),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z184,Z3864,Z184,Z184⟩,⟨(R u32 Z1203 32),Z4734,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2133,(R Z6830 u89 89),Z2133,Z2133⟩,⟨(R u127 Z3026 127),(R (R (R Z7445 u37 37) u77 77) u101 101),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨Z375,Z4106,Z375,Z375⟩,⟨(R u32 Z1425 32),Z5146,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3251 127),(R Z7557 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u74 Z606 74),Z4262,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1600 96),(R Z5757 u100 100),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7104 u83 83),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3467,Z7735,Z3467,Z3467⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4508,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1843,(R Z6505 u89 89),Z1843,Z1843⟩,⟨(R Z2783 u114 114),(R Z7329 u83 83),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3675⟩⟩,⟨⟨⟨Z259,Z3923,Z259,Z259⟩,⟨(R u96 Z1242 96),Z4779,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2171 74),(R (R Z6861 u37 37) u101 101),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3081,(R Z7475 u77 77),Z3081,Z3081⟩⟩,⟨⟨Z405,Z4154,Z405,Z405⟩,⟨Z1466,Z5215,Z1466,Z1466⟩,⟨Z2314,(R (R Z7009 u37 37) u101 101),Z2314,Z2314⟩,⟨Z3319,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4330 u100 100),Z679,Z679⟩,⟨(R u32 Z1634 32),Z6037,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2476 112),Z7139,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3512,Z7764,Z3512,Z3512⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z4558 u100 100),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1972 u101 101),(R Z6733 u77 77),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨Z2840,(R (R Z7362 u37 37) u101 101),Z2840,Z2840⟩,Z3718⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3998,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1333 u10 10),Z5057,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2205,Z6895,Z2205,Z2205⟩,⟨(R (R Z3128 u57 57) u63 63),(R (R Z7497 u82 82) u83 83),(R (R Z3128 u57 57) u63 63),(R (R Z3128 u57 57) u63 63)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4192,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5264,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2360 48),(R Z7055 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3386,(R Z7618 u83 83),Z3386,Z3386⟩⟩,⟨⟨Z745,Z4392,Z745,Z745⟩,⟨(R (R u96 Z1658 96) u128 128),Z6166,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2645,Z7163,Z2645,Z2645⟩,⟨Z3559,(R (R Z7797 u37 37) u101 101),Z3559,Z3559⟩⟩,⟨⟨(R u21 Z1100 21),Z4606,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2025 u101 101),Z6770,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R Z2887 u128 128),Z7379,(R Z2887 u128 128),(R Z2887 u128 128)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1163 21),Z4682,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u112 Z2071 112),(R Z6805 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2984,(R (R Z7419 u77 77) u83 83),Z2984,Z2984⟩⟩,⟨⟨Z340,Z4066,Z340,Z340⟩,⟨(R (R Z1407 u83 83) u89 89),Z5110,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2238,(R (R (R Z6951 u37 37) u82 82) u101 101),Z2238,Z2238⟩,⟨Z3184,(R Z7538 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R Z563 u67 67),Z4230,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1559 96),Z5537,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7087 u37 37) u82 82) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3446,(R (R (R Z7708 u37 37) u89 89) u101 101),Z3446,Z3446⟩⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6377 u82 82),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7316 u82 82),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3641,Z7839,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3870,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u32 Z1212 32),Z4751,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2138,(R Z6835 u89 89),Z2138,Z2138⟩,⟨Z3035,(R (R (R Z7453 u37 37) u77 77) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z380,Z4123,Z380,Z380⟩,⟨(R u32 Z1432 32),Z5178,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2274 112),(R (R Z6993 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3255 127),(R (R Z7581 u83 83) u89 89),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z622,Z4278,Z622,Z622⟩,⟨(R u96 Z1604 96),Z5943,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2461 48),(R Z7122 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3493,(R (R Z7741 u37 37) u101 101),Z3493,Z3493⟩⟩,⟨⟨Z992,Z4526,Z992,Z992⟩,⟨Z1937,Z6599,Z1937,Z1937⟩,⟨Z2797,(R (R (R Z7345 u37 37) u89 89) u101 101),Z2797,Z2797⟩,Z3684⟩⟩,⟨⟨⟨Z265,Z3959,Z265,Z265⟩,⟨Z1250,Z4904,Z1250,Z1250⟩,⟨(R u74 Z2178 74),Z6869,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3088,(R Z7483 u77 77),Z3088,Z3088⟩⟩,⟨⟨(R u74 Z486 74),Z4164,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u21 Z1477 21),Z5230,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2333,(R (R Z7014 u37 37) u101 101),Z2333,Z2333⟩,⟨Z3323,(R Z7602 u83 83),Z3323,Z3323⟩⟩,⟨⟨(R u74 Z714 74),Z4342,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1640 32),Z6090,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2481 112),(R (R Z7145 u37 37) u101 101),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3519,(R (R Z7771 u37 37) u101 101),Z3519,Z3519⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4570 u100 100),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1977,Z6738,Z1977,Z1977⟩,⟨Z2864,Z7367,Z2864,Z2864⟩,Z3733⟩⟩,⟨⟨⟨Z302,Z4014,Z302,Z302⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,⟨Z2214,Z6899,Z2214,Z2214⟩,⟨(R u127 Z3133 127),(R (R Z7516 u82 82) u89 89),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z522,Z4198,Z522,Z522⟩,⟨(R u32 Z1521 32),(R Z5272 u100 100),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R (R Z7060 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3394,(R Z7628 u83 83),Z3394,Z3394⟩⟩,⟨⟨Z767,Z4402,Z767,Z767⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6270,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7294 u77 77) u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3566,(R (R Z7801 u37 37) u101 101),Z3566,Z3566⟩⟩,⟨⟨(R u21 Z1105 21),Z4626,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2029 u101 101),Z6776,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z2892 u128 128),Z7393,(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3856,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z4698,Z1184,Z1184⟩,⟨Z2084,(R (R (R Z6810 u37 37) u83 83) u101 101),Z2084,Z2084⟩,⟨(R Z2993 u114 114),(R (R Z7434 u77 77) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4078,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1411 u83 83),(R Z5138 u100 100),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2242,(R Z6957 u82 82),Z2242,Z2242⟩,⟨Z3193,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3193,Z3193⟩⟩,⟨⟨(R Z588 u10 10),Z4238,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1572,(R Z5712 u100 100),Z1572,Z1572⟩,⟨(R u112 Z2429 112),(R Z7093 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R Z7716 u89 89),Z3454,Z3454⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4482,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z6417 u37 37) u83 83) u101 101),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨Z2769,(R (R Z7321 u83 83) u89 89),Z2769,Z2769⟩,Z3649⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3875,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1219 32),Z4768,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2159 u10 10),Z6844,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3052,(R (R (R Z7463 u37 37) u77 77) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z386,Z4134,Z386,Z386⟩,⟨(R u96 Z1446 96),Z5193,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2287 112),Z6998,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R (R u127 Z3260 127) u128 128),(R (R Z7585 u83 83) u89 89),(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z633,Z4294,Z633,Z633⟩,⟨(R u127 (R u96 Z1608 96) 127),(R Z5977 u83 83),(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2466 48),(R (R Z7129 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3500,(R (R Z7745 u37 37) u101 101),Z3500,Z3500⟩⟩,⟨⟨Z999,Z4536,Z999,Z999⟩,⟨Z1962,Z6665,Z1962,Z1962⟩,⟨Z2816,(R Z7351 u89 89),Z2816,Z2816⟩,Z3701⟩⟩,⟨⟨⟨Z281,Z3978,Z281,Z281⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4922,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2182 74),Z6873,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3098,(R Z7488 u77 77),Z3098,Z3098⟩⟩,⟨⟨(R u74 Z497 74),Z4171,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u21 Z1483 21),Z5252,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7022,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3327,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3327,Z3327⟩⟩,⟨⟨Z724,Z4358,Z724,Z724⟩,⟨(R u96 Z1645 96),(R Z6113 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R Z7149 u37 37) u101 101),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3525,(R (R Z7775 u37 37) u101 101),Z3525,Z3525⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R Z4582 u100 100),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2009,Z6743,Z2009,Z2009⟩,⟨Z2869,(R (R Z7371 u37 37) u101 101),Z2869,Z2869⟩,Z3758⟩⟩,⟨⟨⟨Z315,Z4028,Z315,Z315⟩,⟨Z1371,Z5066,Z1371,Z1371⟩,⟨Z2223,(R (R Z6932 u77 77) u82 82),Z2223,Z2223⟩,⟨(R u127 Z3145 127),(R Z7522 u82 82),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4206,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5303,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R (R Z7068 u77 77) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3424,(R Z7691 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R Z773 u77 77),Z4422,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1723,Z6290,Z1723,Z1723⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7302 u77 77),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3613,(R (R Z7805 u37 37) u101 101),Z3613,Z3613⟩⟩,⟨⟨Z1141,Z4638,Z1141,Z1141⟩,⟨(R u48 Z2038 48),(R (R (R Z6785 u37 37) u77 77) u101 101),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2930 113),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u82 82),Z4654,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u48 Z2047 48),(R Z6796 u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2959,(R (R Z7408 u77 77) u82 82),Z2959,Z2959⟩⟩,⟨⟨(R Z326 u3 3),Z4050,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1376,Z5071,Z1376,Z1376⟩,⟨Z2229,(R Z6941 u77 77),Z2229,Z2229⟩,⟨Z3165,(R Z7530 u82 82),Z3165,Z3165⟩⟩,⟨⟨Z545,(R Z4216 u100 100),Z545,Z545⟩,⟨(R u96 Z1546 96),(R Z5379 u100 100),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),(R Z7076 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3432,(R Z7698 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4440,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1736 u50 50),(R (R (R Z6317 u37 37) u77 77) u101 101),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u113 Z2712 113),(R (R Z7307 u82 82) u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3618,(R (R Z7811 u37 37) u101 101),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨(R Z1199 u83 83),Z4714,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2112,(R Z6816 u83 83),Z2112,Z2112⟩,⟨Z3009,(R (R Z7442 u77 77) u89 89),Z3009,Z3009⟩⟩,⟨⟨Z354,Z4092,Z354,Z354⟩,⟨(R u32 Z1419 32),Z5143,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2253 48),(R Z6966 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3248 127),(R Z7552 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u74 Z595 74),Z4248,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1578 32),Z5743,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),(R Z7101 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3463,(R Z7731 u89 89),Z3463,Z3463⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4498,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1822,(R Z6497 u89 89),Z1822,Z1822⟩,⟨Z2780,(R Z7326 u83 83),Z2780,Z2780⟩,Z3660⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z3881,(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨(R u96 Z1236 96),(R Z4774 u100 100),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2168,(R (R Z6858 u37 37) u101 101),Z2168,Z2168⟩,⟨Z3077,(R Z7469 u77 77),Z3077,Z3077⟩⟩,⟨⟨Z400,Z4148,Z400,Z400⟩,⟨(R u96 Z1457 96),Z5211,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2307,Z7004,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7593 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z643 u9 9),Z4318,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1631 32),Z6018,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2472 112),Z7136,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3508,Z7758,Z3508,Z3508⟩⟩,⟨⟨Z1034,Z4548,Z1034,Z1034⟩,⟨Z1969,Z6725,Z1969,Z1969⟩,⟨(R u127 Z2828 127),Z7358,(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z3708⟩⟩,⟨⟨⟨Z293,Z3987,Z293,Z293⟩,⟨(R Z1328 u10 10),Z4945,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2202,(R Z6890 u89 89),Z2202,Z2202⟩,⟨Z3105,(R (R Z7494 u82 82) u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4184,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5261,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2351 48),Z7030,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R (R (R Z7611 u37 37) u83 83) u101 101),Z3339,Z3339⟩⟩,⟨⟨Z739,(R Z4382 u100 100),Z739,Z739⟩,⟨(R u96 Z1652 96),Z6150,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2520 113),Z7160,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3553,Z7785,Z3553,Z3553⟩⟩,⟨⟨Z1095,Z4598,Z1095,Z1095⟩,⟨Z2022,(R Z6766 u83 83),Z2022,Z2022⟩,⟨Z2878,(R (R Z7376 u37 37) u101 101),Z2878,Z2878⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1159 21),Z4674,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2064 112),(R Z6800 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R (R Z7415 u37 37) u77 77) u83 83) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z334,Z4058,Z334,Z334⟩,⟨Z1385,Z5097,Z1385,Z1385⟩,⟨Z2235,(R (R Z6948 u82 82) u89 89),Z2235,Z2235⟩,⟨Z3180,(R Z7534 u82 82),Z3180,Z3180⟩⟩,⟨⟨(R Z559 u67 67),Z4226,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1556 96),(R Z5421 u100 100),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4454,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6361 u82 82),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2749,(R Z7313 u82 82),Z2749,Z2749⟩,⟨Z3633,(R (R Z7815 u37 37) u101 101),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3866,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z4736,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2134,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2134,Z2134⟩,⟨Z3029,(R Z7446 u77 77),Z3029,Z3029⟩⟩,⟨⟨Z377,Z4110,Z377,Z377⟩,⟨(R u32 Z1426 32),(R Z5152 u100 100),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),(R Z6987 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3252 127),(R (R Z7578 u83 83) u89 89),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z616,Z4266,Z616,Z616⟩,⟨(R u96 Z1601 96),(R Z5759 u100 100),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2456 48),(R Z7118 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3488,Z7738,Z3488,Z3488⟩⟩,⟨⟨Z989,(R Z4514 u100 100),Z989,Z989⟩,⟨Z1844,(R Z6529 u89 89),Z1844,Z1844⟩,⟨(R Z2785 u114 114),(R Z7330 u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3677⟩⟩,⟨⟨⟨Z261,Z3927,Z261,Z261⟩,⟨(R u96 Z1244 96),Z4780,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2172 74),Z6863,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3082,(R Z7479 u77 77),Z3082,Z3082⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4158,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u21 Z1471 21),Z5217,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2317 u37 37),(R (R Z7010 u37 37) u101 101),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3320,(R Z7598 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R Z694 u10 10),Z4334,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1636 32),(R Z6046 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2477 112),Z7141,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3514,Z7765,Z3514,Z3514⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4560 u100 100),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1973 u101 101),(R Z6734 u82 82),(R Z1973 u101 101),(R Z1973 u101 101)⟩,⟨Z2841,Z7363,Z2841,Z2841⟩,Z3719⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4002,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u74 Z1349 74),Z5058,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2209,Z6896,Z2209,Z2209⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7499 u82 82) u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5265,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2361 48),(R Z7057 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3388,(R Z7619 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z747,Z4394,Z747,Z747⟩,⟨Z1659,(R Z6237 u82 82),Z1659,Z1659⟩,⟨Z2646,Z7166,Z2646,Z2646⟩,⟨Z3560,(R (R Z7798 u37 37) u101 101),Z3560,Z3560⟩⟩,⟨⟨(R u21 Z1101 21),Z4610,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2026 u101 101),(R (R Z6771 u37 37) u101 101),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R Z2888 u128 128),Z7381,(R Z2888 u128 128),(R Z2888 u128 128)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3852,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1164 21),Z4686,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2076 112),(R (R Z6807 u83 83) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,(R (R Z7420 u77 77) u83 83),Z2985,Z2985⟩⟩,⟨⟨Z341,Z4068,Z341,Z341⟩,⟨(R (R Z1408 u83 83) u89 89),Z5122,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2239,(R Z6953 u82 82),Z2239,Z2239⟩,⟨Z3189,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3189,Z3189⟩⟩,⟨⟨(R Z564 u67 67),Z4232,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1560 96),Z5603,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2408 48),(R Z7089 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3447,(R (R (R Z7709 u37 37) u89 89) u101 101),Z3447,Z3447⟩⟩,⟨⟨Z895,Z4471,Z895,Z895⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6390 u82 82),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2763,(R Z7317 u82 82),Z2763,Z2763⟩,⟨Z3642,Z7847,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3872,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u32 Z1215 32),Z4757,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2141,(R Z6837 u89 89),Z2141,Z2141⟩,⟨(R u127 Z3037 127),(R Z7455 u77 77),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z382,Z4124,Z382,Z382⟩,⟨(R u96 Z1440 96),Z5183,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2275 112),Z6995,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u127 Z3256 127),(R (R Z7582 u83 83) u89 89),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z627,Z4282,Z627,Z627⟩,⟨(R u127 (R u96 Z1605 96) 127),Z5951,(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2462 48),(R Z7123 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3495,(R (R Z7742 u37 37) u101 101),Z3495,Z3495⟩⟩,⟨⟨Z993,Z4530,Z993,Z993⟩,⟨Z1943,(R (R Z6602 u37 37) u101 101),Z1943,Z1943⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7346 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3688⟩⟩,⟨⟨⟨Z267,Z3963,Z267,Z267⟩,⟨Z1255,Z4910,Z1255,Z1255⟩,⟨Z2179,Z6870,Z2179,Z2179⟩,⟨Z3092,(R Z7484 u77 77),Z3092,Z3092⟩⟩,⟨⟨(R u74 Z488 74),Z4166,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u21 Z1480 21),Z5236,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z7015 u37 37) u101 101),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3324,(R Z7603 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u74 Z715 74),Z4346,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1642 32),Z6105,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R (R Z7146 u37 37) u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3521,(R (R Z7772 u37 37) u101 101),Z3521,Z3521⟩⟩,⟨⟨(R u21 Z1045 21),(R Z4574 u100 100),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z1996,Z6739,Z1996,Z1996⟩,⟨Z2865,Z7368,Z2865,Z2865⟩,Z3735⟩⟩,⟨⟨⟨Z308,Z4018,Z308,Z308⟩,⟨Z1362,(R Z5063 u100 100),Z1362,Z1362⟩,⟨Z2217,Z6922,Z2217,Z2217⟩,⟨(R u127 Z3134 127),(R (R Z7517 u82 82) u89 89),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z531,Z4202,Z531,Z531⟩,⟨(R u32 Z1522 32),Z5280,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),Z7061,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3395,(R Z7688 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z768,Z4406,Z768,Z768⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6274,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7296 u77 77) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3572,(R (R Z7802 u37 37) u101 101),Z3572,Z3572⟩⟩,⟨⟨Z1114,Z4628,Z1114,Z1114⟩,⟨Z2030,Z6777,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7394,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨Z141,Z3857,Z141,Z141⟩,⟨(R (R Z1195 u83 83) u85 85),Z4699,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6812 u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R Z2994 u114 114),(R (R Z7435 u77 77) u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4080,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5139,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u48 Z2243 48),(R Z6958 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3201,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3201,Z3201⟩⟩,⟨⟨Z590,Z4242,Z590,Z590⟩,⟨(R u32 Z1573 32),Z5720,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7096 u83 83) u89 89),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3455,(R Z7717 u89 89),Z3455,Z3455⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4486,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z6418 u37 37) u83 83) u101 101),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2770,(R Z7322 u83 83),Z2770,Z2770⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3876,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z4769,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2162 u10 10),Z6846,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3054,(R (R (R Z7464 u37 37) u77 77) u101 101),Z3054,Z3054⟩⟩,⟨⟨Z389,Z4138,Z389,Z389⟩,⟨(R u96 Z1450 96),Z5195,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2292 u100 100),Z6999,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R (R u127 Z3261 127) u128 128),(R (R Z7586 u83 83) u89 89),(R (R u127 Z3261 127) u128 128),(R (R u127 Z3261 127) u128 128)⟩⟩,⟨⟨Z634,Z4298,Z634,Z634⟩,⟨(R u32 Z1627 32),(R Z5979 u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2467 48),Z7131,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3501,(R (R Z7746 u37 37) u101 101),Z3501,Z3501⟩⟩,⟨⟨Z1005,Z4538,Z1005,Z1005⟩,⟨Z1963,(R Z6717 u82 82),Z1963,Z1963⟩,⟨(R u127 Z2821 127),(R Z7352 u89 89),(R u127 Z2821 127),(R u127 Z2821 127)⟩,Z3703⟩⟩,⟨⟨⟨Z282,Z3982,Z282,Z282⟩,⟨Z1307,Z4923,Z1307,Z1307⟩,⟨Z2183,Z6878,Z2183,Z2183⟩,⟨(R Z3099 u128 128),(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u74 Z498 74),Z4172,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1484 21),Z5253,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7024,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3328,(R (R (R Z7607 u37 37) u83 83) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z735,Z4362,Z735,Z735⟩,⟨(R u96 Z1646 96),(R Z6125 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2515 113),(R (R Z7150 u37 37) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3533,Z7776,Z3533,Z3533⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z4584 u100 100),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2010,Z6744,Z2010,Z2010⟩,⟨Z2870,(R (R Z7372 u37 37) u101 101),Z2870,Z2870⟩,Z3759⟩⟩,⟨⟨⟨Z320,Z4030,Z320,Z320⟩,⟨Z1372,Z5067,Z1372,Z1372⟩,⟨Z2224,(R (R Z6935 u77 77) u89 89),Z2224,Z2224⟩,⟨(R u127 Z3147 127),(R (R (R Z7523 u37 37) u82 82) u101 101),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨(R Z537 u3 3),Z4210,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1532 32),Z5304,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R (R Z7069 u77 77) u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3425,(R Z7692 u89 89),Z3425,Z3425⟩⟩,⟨⟨(R Z774 u77 77),Z4426,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1725,(R (R Z6293 u77 77) u82 82),Z1725,Z1725⟩,⟨(R (R (R Z2677 u100 100) u114 114) u115 115),(R Z7303 u77 77),(R (R (R Z2677 u100 100) u114 114) u115 115),(R (R (R Z2677 u100 100) u114 114) u115 115)⟩,⟨Z3614,(R (R Z7806 u37 37) u101 101),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4642,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2039 48),(R Z6787 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2933 113),(R (R Z7402 u77 77) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34480 ok34480)
