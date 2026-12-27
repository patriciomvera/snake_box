import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s45431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963859940119330832) (lf 90117) (lf 90117)) (node (lf 103365704188044) (lf 6863008536317934354460) (lf 103365704188044) (lf 103365704188044)) (node (lf 1695823) (lf 693629112761401352) (lf 1695823) (lf 1695823)) (node (lf 140204444672183) (lf 9076743924857162055706) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113261375897743) (lf 954852741804097566) (lf 113261375897743) (lf 113261375897743)) (node (lf 34638307581975) (lf 9150485872852442087464) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771141) (lf 6051171644292049518604) (lf 134704738771141) (lf 134704738771141)) (node (lf 2105597) (lf 13288128550) (lf 2105597) (lf 2105597))) (node (node (lf 14564139161) (lf 1144013272338382900) (lf 14564139161) (lf 14564139161)) (node (lf 12685058205) (lf 891801246435426318) (lf 12685058205) (lf 12685058205)) (node (lf 137453652033738) (lf 1125984578767634446) (lf 137453652033738) (lf 137453652033738)) (node (lf 3522857) (lf 1071984267817189444) (lf 3522857) (lf 3522857))) (node (node (lf 1319065) (lf 1117024659922944112) (lf 1319065) (lf 1319065)) (node (lf 954875284611965122) (lf 137452108128324) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1117024664621449416) (lf 1098960780235423766) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3375457))) (node (node (node (lf 92919001391241) (lf 819744752580083736) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719401) (lf 9298113862040845713436) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 74770146443272) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775456473) (lf 137449959637028) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 114910844559501) (lf 900827139132686376) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825639465) (lf 8043618184630142189620) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 1125984578633416716) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3514795) (lf 1949734) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 954865386523361338) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341855) (lf 738675003700289562) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 137448483241998) (lf 8523604059) (lf 8523604059)) (node (lf 3350935) (lf 1071972173323321414) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 6420178585559972954128) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 15973564449) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200477232) (lf 9076680872263355498518) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3506545))) (node (node (node (lf 42334217674763) (lf 774708756574732316) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879653521) (lf 8043564129339985739806) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 130851010920456) (lf 7583965201) (lf 7583965201)) (node (lf 1144052860663316666) (lf 13557334052) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1237015) (lf 927836092177694764) (lf 1237015) (lf 1237015)) (node (lf 9150418326558640242840) (lf 16778535041) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1108003719927611542) (lf 1071964472849498124) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3424537) (lf 13288128562) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020239958028) (lf 1135017068199903304) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 499761) (lf 945846092506480676) (lf 499761) (lf 499761)) (node (lf 729121) (lf 137452510625806) (lf 729121) (lf 729121)) (node (lf 3342663) (lf 15570911336) (lf 3342663) (lf 3342663))) (node (node (lf 97318121808009) (lf 6715371531134182948888) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035269) (lf 630578717978099720) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880275) (lf 1071984264730181654) (lf 16577880275) (lf 16577880275)) (lf 3539321))) (node (node (node (lf 918828892453732493) (lf 1144003926019784732) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443187381) (lf 9150422816960100646942) (lf 16443187381) (lf 16443187381)) (node (lf 185823505580115) (lf 1107996568135319560) (lf 185823505580115) (lf 185823505580115)) (node (lf 1720445434923499582) (lf 107756703334438) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 963870386419859607) (lf 981880387217866798) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548349) (lf 1157515273583230988) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 6051207674188580175886) (lf 14564368585) (lf 14564368585)) (node (lf 3473695) (lf 1108019656671526962) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614550765582) (lf 1144027565989544014) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 108862456250418) (lf 1515681) (lf 1515681)) (node (lf 15638241445) (lf 738672804811276310) (lf 15638241445) (lf 15638241445)) (node (lf 3293523) (lf 1108016364310675538) (lf 3293523) (lf 3293523))) (node (node (lf 483375) (lf 7822131141761518780444) (lf 483375) (lf 483375)) (node (lf 1679437) (lf 9002650693891923230728) (lf 1679437) (lf 1679437)) (node (lf 139104664330421) (lf 945840589646381082) (lf 139104664330421) (lf 139104664330421)) (lf 3539327)))) (node (node (node (node (lf 2483101701) (lf 1134996725959720976) (lf 2483101701) (lf 2483101701)) (node (lf 3288719375) (lf 7822257242551085383708) (lf 3288719375) (lf 3288719375)) (node (lf 12322848423588720590862) (lf 9076491713382424199176) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1144050661371822294) (lf 16778477594) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 82209907356971112272592904) (lf 981891931754414110) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 9372062974519473537064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098997070630109380) (lf 78074720927756) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3187075) (lf 137452241600550) (lf 3187075) (lf 3187075))) (node (node (lf 50029859676187) (lf 927841589735833654) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091037) (lf 10805690382) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 90169483231246) (lf 6241869909) (lf 6241869909)) (node (lf 3506479) (lf 16778821700) (lf 3506479) (lf 3506479))) (node (node (lf 29140078370853) (lf 1144050655733727352) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 17248600134) (lf 1630279) (lf 1630279)) (node (lf 1117024664621220008) (lf 891795194289471510) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3490145))) (node (node (node (lf 92369178460297) (lf 918823944382414872) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288702993) (lf 9298140883638609985564) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416623758) (lf 945830694041731080) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 136905641238713) (lf 1044925280483164196) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7674638256168252850316) (lf 963862690173468712) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639529) (lf 8043681238323460374586) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 8560027917512914272268) (lf 135804250415315) (lf 135804250415315)) (node (lf 3211535) (lf 135255903092774) (lf 3211535) (lf 3211535))) (node (node (lf 102265185861787) (lf 1080966176089964602) (lf 102265185861787) (lf 102265185861787)) (node (lf 17114325179) (lf 891797397272313882) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1107963581577969678) (lf 6376054815) (lf 6376054815)) (node (lf 3473729) (lf 9003056051943247773766) (lf 3473729) (lf 3473729))) (node (node (lf 161631833538599) (lf 8043492064049366286352) (lf 161631833538599) (lf 161631833538599)) (node (lf 57729259970569) (lf 130855977885778) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192074417) (lf 9002902903167637831702) (lf 132507192074417) (lf 132507192074417)) (lf 3162487))) (node (node (node (lf 42334217707533) (lf 837759151358033948) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 8043591150937750011934) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 8560172030501967134728) (lf 14027448465) (lf 14027448465)) (node (lf 1711438235534524508) (lf 137452510806052) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 47832447049751) (lf 1080958479508570156) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341811) (lf 738678858701897736) (lf 4228341811) (lf 4228341811)) (node (lf 8120901719) (lf 1044946173620453388) (lf 8120901719) (lf 8120901719)) (node (lf 3244315) (lf 115462277578802) (lf 3244315) (lf 3244315))) (node (node (lf 12684861581) (lf 963882481382768716) (lf 12684861581) (lf 12684861581)) (node (lf 401441) (lf 1107975679092113444) (lf 401441) (lf 401441)) (node (lf 2105561) (lf 9003056021156922195982) (lf 2105561) (lf 2105561)) (node (lf 3391821) (lf 1949898) (lf 3391821) (lf 3391821))) (node (node (lf 128104447385737) (lf 7896017195049270280216) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035209) (lf 5534662808028219293704) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727597867061) (lf 16778444822) (lf 68727597867061) (lf 68727597867061)) (lf 3391869))) (node (node (node (lf 43433863553039) (lf 878296495940796446) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 8043681222930297585694) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089988771796639938) (lf 127552476479496) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140204578889919) (lf 127550328553510) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10330573015638421454856) (lf 1144009973803499566) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 8389107771) (lf 882794047046451212) (lf 8389107771) (lf 8389107771)) (node (lf 14564270233) (lf 909809597630562318) (lf 14564270233) (lf 14564270233)) (node (lf 3195173) (lf 8560181070686570725444) (lf 3195173) (lf 3195173))) (node (node (lf 105014031999119) (lf 1117009266760155220) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630403) (lf 2105394) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 8560027923010472411158) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 134155988795496) (lf 3424597) (lf 3424597))) (node (node (lf 1417261) (lf 9150296715071022415900) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493409292) (lf 675614713446580232) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150688575524852891828) (lf 891797393312727066) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 734173610343907344)))) (node (node (node (node (lf 4630814725) (lf 734173610880778264) (lf 4630814725) (lf 4630814725)) (node (lf 131403519221903) (lf 9150422815860589019164) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 7305649318299359805448) (lf 131405666967755) (lf 131405666967755)) (node (lf 2039929) (lf 882795691481808932) (lf 2039929) (lf 2039929))) (node (node (lf 79724190736521) (lf 1144003926154002462) (lf 79724190736521) (lf 79724190736521)) (node (lf 135252682408119) (lf 9150395803058917769260) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254295) (lf 909809597496344588) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260675) (lf 134153975529510) (lf 3260675) (lf 3260675))) (node (node (lf 32437673615371) (lf 981884785264377910) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228341807) (lf 1107974028549603342) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 78068681326606) (lf 6241820749) (lf 6241820749)) (node (lf 3309875) (lf 945866985710436422) (lf 3309875) (lf 3309875))) (node (node (lf 1315079681179164676) (lf 6420151563962208682000) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 179226167328839) (lf 115462277963858) (lf 179226167328839) (lf 179226167328839)) (node (lf 140203773255855) (lf 10066739222) (lf 140203773255855) (lf 140203773255855)) (lf 3211625))) (node (node (node (lf 900812294652559497) (lf 981874339165716504) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703057) (lf 7895963155152276619294) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 1098953083654029320) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302006923448) (lf 7748524313849688014884) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14295474329) (lf 1134999476013858856) (lf 14295474329) (lf 14295474329)) (node (lf 12416639129) (lf 8855419042361449857082) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415255) (lf 1044912086343532556) (lf 135804250415255) (lf 135804250415255)) (node (lf 3440913) (lf 137455463219238) (lf 3440913) (lf 3440913))) (node (node (lf 119859250970779) (lf 918844286085726280) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819226783) (lf 130852689494042) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 7748524301755060109326) (lf 778333) (lf 778333)) (node (lf 3178821) (lf 135253218738246) (lf 3178821) (lf 3178821))) (node (node (lf 57727112241189) (lf 8043483061248158040088) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 17248977012) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153054011731804336) (lf 1044946174291542038) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3309943))) (node (node (node (lf 95118293082253) (lf 927831143905607708) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 8043600158137004769310) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 108860778528776) (lf 16174948553) (lf 16174948553)) (node (lf 14020102025498824769596) (lf 1071984265669705764) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1252047979033116695) (lf 810743601377476654) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11584834534455804051482) (lf 1044909887320236040) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973385241) (lf 9003056020057410568204) (lf 5973385241) (lf 5973385241)) (node (lf 3391773) (lf 14093533234) (lf 3391773) (lf 3391773))) (node (node (lf 34636696870935) (lf 1135019267223158860) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564849) (lf 115459526115366) (lf 1564849) (lf 1564849)) (node (lf 1990885) (lf 1108016359747272718) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 134156392153204) (lf 3359055) (lf 3359055))) (node (node (lf 1044936280432255140) (lf 6198817663272125448220) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8560226109437932765320) (lf 639585917232857096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104664576213) (lf 9076897045045469675542) (lf 139104664576213) (lf 139104664576213)) (lf 3506557))) (node (node (node (lf 96217938927759) (lf 819744752982736926) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508519) (lf 8043744273325080887326) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995625029) (lf 1126027459319103496) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153061709118619838) (lf 135247849472038) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10268893321) (lf 918833290969448500) (lf 10268893321) (lf 10268893321)) (node (lf 4094009373) (lf 1157540562351046668) (lf 4094009373) (lf 4094009373)) (node (lf 51133398278171) (lf 9076473702282449567758) (lf 51133398278171) (lf 51133398278171)) (node (lf 3211559) (lf 1044946177378549828) (lf 3211559) (lf 3211559))) (node (node (lf 855771900802154638) (lf 1080981569252753494) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 46734412161093) (lf 135250735710258) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098088) (lf 82466727837718) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3408215) (lf 2048238) (lf 3408215) (lf 3408215))) (node (node (lf 3020201997) (lf 8043537106642709839900) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 909809597227909128) (lf 114912724082829) (lf 114912724082829)) (node (lf 69827109511255) (lf 8560181047596826542106) (lf 69827109511255) (lf 69827109511255)) (lf 783715955024183312)))) (node (node (node (node (lf 40133852274697) (lf 878296495538143256) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853696299150) (lf 8043699236229295472668) (lf 130853696299150) (lf 130853696299150)) (node (lf 131405666967695) (lf 1071946880394756104) (lf 131405666967695) (lf 131405666967695)) (node (lf 113643749955257345633878072) (lf 11006165028) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 114908697059465) (lf 810740302842593320) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655861) (lf 9298113870836938735660) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 6051225687487578062860) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326211) (lf 15570108454) (lf 3326211) (lf 3326211))) (node (node (lf 10404224882845128286218) (lf 1144014371850010678) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4228309023) (lf 10805755926) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 9529769998) (lf 6241755165) (lf 6241755165)) (node (lf 3424565) (lf 1107996572296069190) (lf 3424565) (lf 3424565))) (node (node (lf 810742502202319010) (lf 6862891436130552741904) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117661570228418) (lf 1654817) (lf 117661570228418) (lf 117661570228418)) (node (lf 139654017433774) (lf 7305793441184017317910) (lf 139654017433774) (lf 139654017433774)) (lf 3408241))) (node (node (node (lf 1812062219) (lf 1144003925751349272) (lf 1812062219) (lf 1812062219)) (node (lf 16174686383) (lf 7527046288075924013086) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 891787497708077064) (lf 7583965261) (lf 7583965261)) (node (lf 139105067032763) (lf 9002902910864219226148) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14228357272) (lf 819749701120606252) (lf 14228357272) (lf 14228357272)) (node (lf 16711622837) (lf 8043735291414593568844) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068102) (lf 1107962482066341900) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211543) (lf 1107993268392067122) (lf 3211543) (lf 3211543))) (node (node (lf 10478020867438799962124) (lf 963880282359513160) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 516157) (lf 90170758414372) (lf 516157) (lf 516157)) (node (lf 778273) (lf 9076689875064563744782) (lf 778273) (lf 778273)) (node (lf 3162439) (lf 137454927003718) (lf 3162439) (lf 3162439))) (node (node (lf 57727649128457) (lf 6641539518842936737816) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614601) (lf 2105594) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577896691) (lf 137452510691350) (lf 16577896691) (lf 16577896691)) (lf 3424633))) (node (node (node (lf 94568470151309) (lf 981891931620196380) (lf 94568470151309) (lf 94568470151309)) (node (lf 64324987412517) (lf 7822257243650597011486) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1044946173352017928) (lf 1728595) (lf 1728595)) (node (lf 1153060609606975676) (lf 15973253156) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118209782210711) (lf 918829992434565166) (lf 118209782210711) (lf 118209782210711)) (node (lf 137451705696443) (lf 725162012774154252) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 135249326424076) (lf 14564384981) (lf 14564384981)) (node (lf 3522845) (lf 130857453813810) (lf 3522845) (lf 3522845))) (node (node (lf 86440483642843358226989070) (lf 981897979403911246) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548465) (lf 15973228582) (lf 1548465) (lf 1548465)) (node (lf 1597603) (lf 84672461881366) (lf 1597603) (lf 1597603)) (node (lf 3162451) (lf 127557442535506) (lf 3162451) (lf 3162451))) (node (node (lf 3959808045) (lf 6862900449926877265948) (lf 3959808045) (lf 3959808045)) (node (lf 120410416455883) (lf 7748272096877392019464) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104933028021) (lf 1071946881602715674) (lf 139104933028021) (lf 139104933028021)) (lf 3408255))) (node (node (node (lf 95668115996815) (lf 900827138461597726) (lf 95668115996815) (lf 95668115996815)) (node (lf 65425170161715) (lf 9371927861033094037534) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564368595) (lf 1108016359344619528) (lf 14564368595) (lf 14564368595)) (node (lf 1056893) (lf 1107993268392067110) (lf 1056893) (lf 1056893))) (node (node (lf 119307280507017) (lf 981883685752750132) (lf 119307280507017) (lf 119307280507017)) (node (lf 12685107373) (lf 738678859104550926) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 909811796653850638) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326247) (lf 137452511068228) (lf 3326247) (lf 3326247))) (node (node (lf 270361) (lf 1080983768276009050) (lf 270361) (lf 270361)) (node (lf 1459208065542299652) (lf 111063828799556) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 136905372803273) (lf 945838390623125526) (lf 136905372803273) (lf 136905372803273)) (lf 3359067)) (node (node (lf 846773498580074636) (lf 6862972507520915324956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 936861435992506508) (lf 1071939183813246984) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1684415537923154006) (lf 13557252122) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 900809545336029200))))) (node (node (node (node (node (lf 17314168836) (lf 981874338628845584) (lf 17314168836) (lf 17314168836)) (node (lf 846773498580074636) (lf 8043600157037493141532) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523106831) (lf 7231817306008113594376) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775308983) (lf 1126015365898977306) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1187857) (lf 954870333990141982) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 7822338313941447966760) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368581) (lf 639588115450806284) (lf 14564368581) (lf 14564368581)) (node (lf 2105593) (lf 130855171833894) (lf 2105593) (lf 2105593))) (node (node (lf 7969822190145161576584) (lf 837769597188259894) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091061) (lf 945844441963970574) (lf 16980091061) (lf 16980091061)) (node (lf 120410617757850) (lf 738668406764765198) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195179) (lf 9076843027138708570180) (lf 3195179) (lf 3195179))) (node (node (lf 1319057) (lf 1135039058432458864) (lf 1319057) (lf 1319057)) (node (lf 1026932878649893058) (lf 945864784204152902) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1117024664621449384) (lf 1107967979624382486) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3408225))) (node (node (node (lf 110511187435657) (lf 837759151089598488) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 9298122869240100470812) (lf 3288719377) (lf 3288719377)) (node (lf 1071971074416656582) (lf 882780298319020040) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 136905775456441) (lf 891802890870865956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 114910844559497) (lf 918826693899681832) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825639449) (lf 9297996781644673400884) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215151126) (lf 738667307253137420) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 16509747238) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 963872585778118714) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 88521021210650) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 1044913185855258638) (lf 6376087583) (lf 6376087583)) (node (lf 3375425) (lf 9076743949046417866822) (lf 3375425) (lf 3375425))) (node (node (lf 1324087980348211239) (lf 6862900443329807499280) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535120453641) (lf 1044950569250865185) (lf 44535120453641) (lf 44535120453641)) (node (lf 13577380161131920359472) (lf 1126007669049032726) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3539313))) (node (node (node (lf 42332338626565) (lf 783715955829489692) (lf 42332338626565) (lf 42332338626565)) (node (lf 16174686377) (lf 6715425577628246376478) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 1107960283043086344) (lf 14027448525) (lf 14027448525)) (node (lf 1135045111048782010) (lf 130855441039396) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 30238650343447) (lf 954857689941966892) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 725156514947497992) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 9076680866765797359628) (lf 1777753) (lf 1777753)) (node (lf 3473689) (lf 130855171833906) (lf 3473689) (lf 3473689))) (node (node (lf 10537361549) (lf 1144024267454660680) (lf 10537361549) (lf 10537361549)) (node (lf 499745) (lf 1044925280483049505) (lf 499745) (lf 499745)) (node (lf 663585) (lf 9076743918260092289038) (lf 663585) (lf 663585)) (node (lf 3424585) (lf 130857454616680) (lf 3424585) (lf 3424585))) (node (node (lf 128104984289445) (lf 7822176175558769311768) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455598217) (lf 8559919828922833928200) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846315731) (lf 9076843001849941131286) (lf 16846315731) (lf 16846315731)) (lf 3187075))) (node (node (node (lf 1171471) (lf 756694358199435294) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 9297996769550045495326) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596499) (lf 137452510576648) (lf 185823505596499) (lf 185823505596499)) (node (lf 1720445434923302974) (lf 108856349179942) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 117659959279767) (lf 1080959579020197934) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094124085) (lf 88520081686540) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 675618011981463566) (lf 16711885013) (lf 16711885013)) (node (lf 3490079) (lf 137455463219250) (lf 3490079) (lf 3490079))) (node (node (lf 87421577519247) (lf 963886879429279828) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 13557309490) (lf 1450145) (lf 1450145)) (node (lf 16443547845) (lf 738672805616582678) (lf 16443547845) (lf 16443547845)) (node (lf 3342675) (lf 1126034061355024466) (lf 3342675) (lf 3342675))) (node (node (lf 385035) (lf 7895918118056491204636) (lf 385035) (lf 385035)) (node (lf 44535388872717) (lf 9076437670186895654920) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298276040563618513108) (lf 130852218781722) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 734170311808974864)))) (node (node (node (node (lf 4630585349) (lf 1144003925214478352) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 7896044218846057807900) (lf 4228243495) (lf 4228243495)) (node (lf 1504253957957607438) (lf 738665108229881864) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1144050661371822262) (lf 1108016360552579098) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 82209907429036952849072140) (lf 1080953531370700830) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669463) (lf 7379481350381815316524) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1071934786035105804) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 127556905664550) (lf 3195139) (lf 3195139))) (node (node (lf 32437539397643) (lf 954863187500105782) (lf 32437539397643) (lf 32437539397643)) (node (lf 9298010295745849426076) (lf 130851413434382) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869901) (lf 1071946880797409294) (lf 6241869901) (lf 6241869901)) (node (lf 3162419) (lf 1099009164116394052) (lf 3162419) (lf 3162419))) (node (node (lf 24741763391493) (lf 1144052854756982908) (lf 24741763391493) (lf 24741763391493)) (node (lf 47834058006599) (lf 130855172579398) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203907735759) (lf 111060741144598) (lf 140203907735759) (lf 140203907735759)) (lf 3514795))) (node (node (node (lf 109961364504713) (lf 927831143637172248) (lf 109961364504713) (lf 109961364504713)) (node (lf 7583703085) (lf 9371927859933582409756) (lf 7583703085) (lf 7583703085)) (node (lf 1071970524325265550) (lf 1044909887320277000) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905641107641) (lf 1107975676205875236) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7674638256168252850312) (lf 981877088682983464) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639513) (lf 8043699252721969889338) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 90169349013516) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 16779165734) (lf 3244303) (lf 3244303))) (node (node (lf 119857371906203) (lf 1116994973108994106) (lf 119857371906203) (lf 119857371906203)) (node (lf 12819292335) (lf 945844442769276954) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 909834886398377998) (lf 8523604047) (lf 8523604047)) (node (lf 3506497) (lf 9076843028238220197958) (lf 3506497) (lf 3506497))) (node (node (lf 1384489) (lf 8043618164838932889616) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 1108000967859552338) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507191877809) (lf 9076689879462610255894) (lf 132507191877809) (lf 132507191877809)) (lf 3211639))) (node (node (node (lf 42333143932933) (lf 878304192388087836) (lf 42333143932933) (lf 42333143932933)) (node (lf 168228903354419) (lf 6863008537417445982238) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432137) (lf 107761266884616) (lf 14027432137) (lf 14027432137)) (node (lf 1711438235534524476) (lf 8560235096289913225252) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 1252030385236410391) (lf 1116987276527599660) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 34638576115739) (lf 74769341095944) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973401625) (lf 13557137420) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 1654834) (lf 3277083) (lf 3277083))) (node (node (lf 846764701413228684) (lf 981896879892283468) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96718788214909369626001440) (lf 3355754529) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 9076842997451894620174) (lf 1777825) (lf 1777825)) (node (lf 3440973) (lf 16376217716) (lf 3440973) (lf 3440973))) (node (node (lf 128104984289417) (lf 7896026202248525037592) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 5682236760618164142088) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528305913909) (lf 1099009161029386262) (lf 66528305913909) (lf 66528305913909)) (lf 3416479))) (node (node (node (lf 43433863667727) (lf 783715955963707422) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 8043699237328807100446) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895490) (lf 1071984263790657544) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140204578824383) (lf 409638) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10330573028833030774806) (lf 819754099167117364) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4094074925) (lf 891801246301208588) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 7748308128972945932302) (lf 16711884953) (lf 16711884953)) (node (lf 3260709) (lf 108864805060676) (lf 3260709) (lf 3260709))) (node (node (lf 720663361889681550) (lf 1135023665269669972) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1663171) (lf 15972319265) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 1071946881334280214) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473749) (lf 135255500439656) (lf 3473749) (lf 3473749))) (node (node (lf 3288703013) (lf 9297870667660967264284) (lf 3288703013) (lf 3288703013)) (node (lf 1495245659191222284) (lf 675614714251886600) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9298262528114529304756) (lf 1098962979258777626) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 878288798419763216)))) (node (node (node (node (lf 1122313) (lf 878288798956634136) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 9297996768450533867548) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 909817293809418248) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440393833) (lf 891802890870767652) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 97316511015053) (lf 774711505823563816) (lf 97316511015053) (lf 97316511015053)) (node (lf 135252279746710) (lf 9297969755648862617644) (lf 135252279746710) (lf 135252279746710)) (node (lf 52232641470535) (lf 7748308127873434304524) (lf 52232641470535) (lf 52232641470535)) (node (lf 3285391) (lf 135253487173670) (lf 3285391) (lf 3285391))) (node (node (lf 50029859659787) (lf 1080963977066709046) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341791) (lf 738672804677034006) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 891790796242862094) (lf 8389369941) (lf 8389369941)) (node (lf 3326259) (lf 1044946177512767558) (lf 3326259) (lf 3326259))) (node (node (lf 1315079681447600132) (lf 6862873421732043227152) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 118211393167559) (lf 127556905664545) (lf 118211393167559) (lf 118211393167559)) (node (lf 139654084813006) (lf 130851950444566) (lf 139654084813006) (lf 139654084813006)) (lf 3309929))) (node (node (node (lf 1006739467) (lf 1080953530968047640) (lf 1006739467) (lf 1006739467)) (node (lf 11879702701) (lf 8043537107742221467678) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1107960283042988040) (lf 7583965263) (lf 7583965263)) (node (lf 9445854496202495295672) (lf 8560181053094384680996) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14295670937) (lf 1144006675268616232) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 9150566947541339553850) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 9395552268) (lf 118211661586583) (lf 118211661586583)) (node (lf 3457297) (lf 891820483057057842) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 918844288233209928) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 90162503909409) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 8560181040999756775438) (lf 778329) (lf 778329)) (node (lf 3195205) (lf 16778838086) (lf 3195205) (lf 3195205))) (node (node (lf 57727112241161) (lf 6198817661073102192664) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 16510099574) (lf 119310502125765) (lf 119310502125765)) (node (lf 1153054011731607728) (lf 13557219350) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3342711))) (node (node (node (lf 112710479126669) (lf 954852741669879836) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579237) (lf 7379535385880762466334) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 1071965572092706824) (lf 14027399313) (lf 14027399313)) (node (lf 139105067245757) (lf 9003056033251550101540) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 100615985504407) (lf 819750800632234030) (lf 100615985504407) (lf 100615985504407)) (node (lf 138001394393243) (lf 1107960283781840904) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901705) (lf 9076842996352382992396) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 130855977238578) (lf 3440925) (lf 3440925))) (node (node (lf 52228882915351) (lf 1144026466477916236) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564833) (lf 127550328455201) (lf 1564833) (lf 1564833)) (node (lf 1876163) (lf 137454926544910) (lf 1876163) (lf 1876163)) (node (lf 3440975) (lf 135255903780982) (lf 3440975) (lf 3440975))) (node (node (lf 1044931881915941000) (lf 6346391615862070296604) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8560262138234951729288) (lf 7231763262812585050120) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104664576181) (lf 1126035156840136726) (lf 139104664576181) (lf 139104664576181)) (lf 3539325))) (node (node (node (lf 113810124972175) (lf 837759151492251678) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424767508503) (lf 8855419026968287068190) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 135249057988616) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153061709118554302) (lf 111063828299814) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12416393367) (lf 927840490224205876) (lf 12416393367) (lf 12416393367)) (node (lf 8389107757) (lf 10805673996) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905947) (lf 1125982379744346126) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 13557596228) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 1117010366271782998) (lf 1318945) (lf 1318945)) (node (lf 42336097181701) (lf 891820489163980868) (lf 42336097181701) (lf 42336097181701)) (node (lf 1621357445551554600) (lf 882787994900414486) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3424599) (lf 137455464202358) (lf 3424599) (lf 3424599))) (node (node (lf 33538124849165) (lf 6862963500321660567580) (lf 33538124849165) (lf 33538124849165)) (node (lf 112713566560397) (lf 7748308125674411048968) (lf 112713566560397) (lf 112713566560397)) (node (lf 69827109511223) (lf 9076689881661633511450) (lf 69827109511223) (lf 69827109511223)) (lf 810737552788455440)))) (node (node (node (node (lf 40134926016521) (lf 783715955561054232) (lf 40134926016521) (lf 40134926016521)) (node (lf 130854635823246) (lf 9298077833243826683932) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405532717255) (lf 9002749773083725561864) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775554793) (lf 130852889870372) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114910844559503) (lf 819747502097350696) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655849) (lf 9298276000423524368428) (lf 3825655849) (lf 3825655849)) (node (lf 65427317907527) (lf 84671790792716) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 130857453813798) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033204142090) (lf 900822190994817082) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341879) (lf 1107967979624341526) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 130851413475342) (lf 8389369885) (lf 8389369885)) (node (lf 3359031) (lf 137452511084614) (lf 3359031) (lf 3359031))) (node (node (lf 1026915284316102818) (lf 8043483056850111528976) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1646665) (lf 1654945) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 909834886935248918) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 122891) (lf 734173611149213724) (lf 122891) (lf 122891)) (node (lf 11879686313) (lf 7895981169550786134046) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 945830694041829384) (lf 5436448785) (lf 5436448785)) (node (lf 140204578660539) (lf 9076689887159191650340) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 116560313417880) (lf 837764099630121004) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416524441) (lf 9298113888429124780108) (lf 12416524441) (lf 12416524441)) (node (lf 972895731106496662) (lf 137448349122572) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3277079) (lf 111063962533938) (lf 3277079) (lf 3277079))) (node (node (lf 10478164982626875817996) (lf 981894680869027912) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516153) (lf 882795691481792545) (lf 516153) (lf 516153)) (node (lf 761945) (lf 945866981952339982) (lf 761945) (lf 761945)) (node (lf 3211591) (lf 1126035160061362246) (lf 3211591) (lf 3211591))) (node (node (lf 89464347826477860678582308) (lf 6862900447727854010392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107668906183) (lf 135255903092769) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846332147) (lf 8560235088593331830806) (lf 16846332147) (lf 16846332147)) (lf 3449251))) (node (node (node (lf 112160656195725) (lf 1080953531236483100) (lf 112160656195725) (lf 112160656195725)) (node (lf 11363716799950966136882) (lf 7896044219945569435678) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 50033618231379) (lf 13557104648) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754468946108) (lf 16778559524) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 100066162573463) (lf 927837191689322542) (lf 100066162573463) (lf 100066162573463)) (node (lf 1126004373065261210) (lf 675616918576742412) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384969) (lf 16778362892) (lf 14564384969) (lf 14564384969)) (node (lf 3359007) (lf 1108013059601662002) (lf 3359007) (lf 3359007))) (node (node (lf 86441664234464075638292494) (lf 1080977171206242382) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 135250735710246) (lf 1548449) (lf 1548449)) (node (lf 133056209371298) (lf 1071941383776059414) (lf 133056209371298) (lf 133056209371298)) (node (lf 3195219) (lf 1071984268756713554) (lf 3195219) (lf 3195219))) (node (node (lf 385069) (lf 7379409283991684235292) (lf 385069) (lf 385069)) (node (lf 113263389532354) (lf 8559928836122088685576) (lf 113263389532354) (lf 113263389532354)) (node (lf 136905641074869) (lf 9076536759274302636058) (lf 136905641074869) (lf 136905641074869)) (lf 3441023))) (node (node (node (lf 113260302041231) (lf 918823944785068062) (lf 113260302041231) (lf 113260302041231)) (node (lf 30239992635415) (lf 7896026211044618059816) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319301) (lf 137454926495752) (lf 134704470319301) (lf 134704470319301)) (node (lf 1056889) (lf 111063962533926) (lf 1056889) (lf 1056889))) (node (node (lf 119309428007063) (lf 1080962877555081268) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685107357) (lf 738668412871671822) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 8559982882616152113166) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408169) (lf 115461874925636) (lf 3408169) (lf 3408169))) (node (node (lf 270353) (lf 1117012565295038554) (lf 270353) (lf 270353)) (node (lf 1459212463588810756) (lf 945863684692525124) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136905372803241) (lf 1044917583901671446) (lf 136905372803241) (lf 136905372803241)) (lf 3391835)) (node (node (lf 103365905588388) (lf 8043564128240474112028) (lf 103365905588388) (lf 103365905588388)) (node (lf 114362968260748) (lf 9002686722688942260232) (lf 114362968260748) (lf 114362968260748)) (node (lf 1684412239320891446) (lf 130855440957466) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 918823943845543952))))) (node (node (node (node (node (lf 1589410) (lf 1080953530431176720) (lf 1589410) (lf 1589410)) (node (lf 1433647) (lf 7379535384781250838556) (lf 1433647) (lf 1433647)) (node (lf 52232104501263) (lf 7305604282303086018568) (lf 52232104501263) (lf 52232104501263)) (node (lf 140204310421719) (lf 9076843004048964386842) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9346855575561) (lf 963859941058854942) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 8043699242826365239336) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449557) (lf 639588116256112652) (lf 16443449557) (lf 16443449557)) (node (lf 2105585) (lf 1098987168514752550) (lf 2105585) (lf 2105585))) (node (node (lf 1269787) (lf 900819991971561526) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 1044923633766301710) (lf 12684992669) (lf 12684992669)) (node (lf 137453652033690) (lf 909817294212071438) (lf 137453652033690) (lf 137453652033690)) (node (lf 3309867) (lf 15973515332) (lf 3309867) (lf 3309867))) (node (node (lf 1351843) (lf 1144046257687216240) (lf 1351843) (lf 1351843)) (node (lf 1026937276696404162) (lf 1044943972181000225) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1080992018976014504) (lf 137449020112918) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 878304192119652376) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703087) (lf 8855419025868775440412) (lf 7583703087) (lf 7583703087)) (node (lf 936862535504150670) (lf 891787497707978760) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905775325369) (lf 111061680668708) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6493974569610265067656) (lf 927833893154439208) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639541) (lf 8043618185729653817398) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 7305649320498383061004) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3383707) (lf 2048038) (lf 3383707) (lf 3383707))) (node (node (lf 120409073885339) (lf 981886984287633466) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325103) (lf 882794047985975322) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 9529868302) (lf 6376054863) (lf 6376054863)) (node (lf 3408193) (lf 127556637229126) (lf 3408193) (lf 3408193))) (node (node (lf 161631296618535) (lf 7526983229984559317008) (lf 161631296618535) (lf 161631296618535)) (node (lf 57730333745223) (lf 14094180434) (lf 57730333745223) (lf 57730333745223)) (node (lf 13577380161131920359472) (lf 7748524306153106620438) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3178869))) (node (node (node (lf 24740957921293) (lf 810737553593761820) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 6862999530218191224862) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 137448080687112) (lf 14027448521) (lf 14027448521)) (node (lf 1144052310303523002) (lf 1098989370759610404) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 47830836387863) (lf 963864889196724268) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124083) (lf 725157614459142152) (lf 4094124083) (lf 4094124083)) (node (lf 5973401685) (lf 1126007668377944076) (lf 5973401685) (lf 5973401685)) (node (lf 3490073) (lf 1107994367903711282) (lf 3490073) (lf 3490073))) (node (node (lf 12684861595) (lf 927853684363739212) (lf 12684861595) (lf 12684861595)) (node (lf 466993) (lf 130852890877988) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 127552879132686) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457353) (lf 1099005865984163944) (lf 3457353) (lf 3457353))) (node (node (lf 101716168319113) (lf 7895963151853741735960) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906181) (lf 76974940848136) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007157) (lf 15973138454) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 25840603766799) (lf 878294296917508126) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443220149) (lf 9371783745845017919518) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 8560235080896750436360) (lf 120410953392339) (lf 120410953392339)) (node (lf 14093889002893308837950) (lf 13556400166) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1253401) (lf 1116988376039227438) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 76974471397388) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 675618012786769934) (lf 14564368537) (lf 14564368537)) (node (lf 3522847) (lf 909835989533900868) (lf 3522847) (lf 3522847))) (node (node (lf 105014032031895) (lf 981901277938794580) (lf 105014032031895) (lf 105014032031895)) (node (lf 9445588753034933305504) (lf 115459526115378) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443547813) (lf 7305649325995941199894) (lf 16443547813) (lf 16443547813)) (node (lf 3375445) (lf 1126035160866668626) (lf 3375445) (lf 3375445))) (node (node (lf 483339) (lf 8043492070646436053020) (lf 483339) (lf 483339)) (node (lf 51132458639373) (lf 1125977981295116296) (lf 51132458639373) (lf 51132458639373)) (node (lf 9298276040563618513076) (lf 1107970178647638042) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878285499884830736)))) (node (node (node (node (lf 2483134469) (lf 734172511369134104) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 8043618171436002656284) (lf 3154436111) (lf 3154436111)) (node (lf 12322848423588720590862) (lf 738665109035188232) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1117028513516011702) (lf 137454926643226) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 82209907429036952849072136) (lf 1116982328389730334) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 135802505322647) (lf 6862999537914772619308) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 9002650696090946486284) (lf 48934106587207) (lf 48934106587207)) (node (lf 3219847) (lf 1654822) (lf 3219847) (lf 3219847))) (node (node (lf 50029725442059) (lf 963870386754863158) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564735) (lf 130852689395726) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 9002749776382260445198) (lf 8389369947) (lf 8389369947)) (node (lf 3195187) (lf 1108016363371151428) (lf 3195187) (lf 3195187))) (node (node (lf 29139809902597) (lf 5829855753602429288464) (lf 29139809902597) (lf 29139809902597)) (node (lf 179225630408775) (lf 1107994370789785670) (lf 179225630408775) (lf 179225630408775)) (node (lf 140203907735727) (lf 945838390623223830) (lf 140203907735727) (lf 140203907735727)) (lf 3539297))) (node (node (node (lf 109962438246537) (lf 954852741401444376) (lf 109962438246537) (lf 109962438246537)) (node (lf 3288670225) (lf 6715371534432717832222) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 9127116808) (lf 1712209) (lf 1712209)) (node (lf 9445854497302812360920) (lf 8560172045895129923620) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7674638256168252833928) (lf 1080956280485314600) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639157) (lf 8043708259921224646714) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 1071946880663191564) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375377) (lf 1108019656671526950) (lf 3375377) (lf 3375377))) (node (node (lf 981886983952629915) (lf 1135009371618508858) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292319) (lf 1157540563290570778) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 8560172033800502018062) (lf 6375989279) (lf 6375989279)) (node (lf 3522881) (lf 15973531718) (lf 3522881) (lf 3522881))) (node (node (lf 26940786663461) (lf 5829873772398985314328) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485877768) (lf 1108013059601661985) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789224625) (lf 1126008768560676886) (lf 132506789224625) (lf 132506789224625)) (lf 3252619))) (node (node (node (lf 42334217674757) (lf 900809546141335580) (lf 42334217674757) (lf 42334217674757)) (node (lf 168229171789875) (lf 7379517371482252951582) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948557) (lf 1071964472581062664) (lf 16174948557) (lf 16174948557)) (node (lf 14020102025498824769596) (lf 9076743930354720194596) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1252047977422454807) (lf 1135001675037114412) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228341787) (lf 74775448043528) (lf 4228341787) (lf 4228341787)) (node (lf 5973385289) (lf 115458116829196) (lf 5973385289) (lf 5973385289)) (node (lf 3293467) (lf 15973564466) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 1080976071694614604) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 10804936742) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 15973072910) (lf 1712289) (lf 1712289)) (node (lf 3457357) (lf 16510435446) (lf 3457357) (lf 3457357))) (node (node (lf 128105521160329) (lf 8043618169236979400728) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 6051171642093026263048) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 68727329169461) (lf 1108016360284143638) (lf 68727329169461) (lf 68727329169461)) (lf 3441021))) (node (node (node (lf 9961593097067841052682) (lf 810737553727979550) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 31339772796967) (lf 8043708244528061857822) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954113218) (lf 9003056017858387312648) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140204310388927) (lf 15972319270) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84628054252200188107210760) (lf 837768497676632116) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074909) (lf 111061480079372) (lf 4094074909) (lf 4094074909)) (node (lf 9150562459341049888920) (lf 8559964868217642598414) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3309861) (lf 9076689904751377694788) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802187414) (lf 1144030864524427348) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1728707) (lf 15973228594) (lf 1728707) (lf 1728707)) (node (lf 62129453998121) (lf 9002749780780306956310) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539285) (lf 1099009166532313192) (lf 3539285) (lf 3539285))) (node (node (lf 3288702989) (lf 9371657643955939688476) (lf 3288702989) (lf 3288702989)) (node (lf 12249052440094493409292) (lf 7231799291609604079624) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9298276040562678857908) (lf 1107970178647736346) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 756694357259911184)))) (node (node (node (node (lf 13745036271621) (lf 756694357796782104) (lf 13745036271621) (lf 13745036271621)) (node (lf 104465417232526) (lf 9371783744745506291740) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405666967751) (lf 8560027915313891016712) (lf 131405666967751) (lf 131405666967751)) (node (lf 113643749955258445950812216) (lf 111061680570404) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 114908697059469) (lf 783718705078321192) (lf 114908697059469) (lf 114908697059469)) (node (lf 135252682399894) (lf 8043618180232095678508) (lf 135252682399894) (lf 135252682399894)) (node (lf 65426781003847) (lf 82472767504396) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293443) (lf 130855977238566) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 1116992774085738550) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 882794047717539862) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 111060204175374) (lf 6241820701) (lf 6241820701)) (node (lf 3375413) (lf 13557612614) (lf 3375413) (lf 3375413))) (node (node (lf 99517413531813) (lf 5829873768000938803216) (lf 99517413531813) (lf 99517413531813)) (node (lf 113263121064130) (lf 127556906131560) (lf 113263121064130) (lf 113263121064130)) (node (lf 139654084812974) (lf 1098960780235522070) (lf 139654084812974) (lf 139654084812974)) (lf 3285391))) (node (node (node (lf 1812045835) (lf 1116982327987077144) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 6420241643651337650206) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 137448080588808) (lf 5436465169) (lf 5436465169)) (node (lf 140204713140443) (lf 108862657576996) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14295670941) (lf 783720904101576748) (lf 14295670941) (lf 14295670941)) (node (lf 12416622761) (lf 9298140900131284402234) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 1107962482066243596) (lf 135804116164759) (lf 135804116164759)) (node (lf 3490065) (lf 1044942872669356082) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025421) (lf 927851485340483656) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325151) (lf 90170758316068) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 108861181181966) (lf 778321) (lf 778321)) (node (lf 3293509) (lf 1099009164250611782) (lf 3293509) (lf 3293509))) (node (node (lf 26940786647049) (lf 6346391613663047041048) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 17248993398) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445818464106941382832) (lf 1098989369820086294) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3375481))) (node (node (node (lf 112711552868493) (lf 963859940924637212) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834789) (lf 7527109338470707314718) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 1126008767621152776) (lf 16174948497) (lf 16174948497)) (node (lf 140754468946164) (lf 9076843009546522525732) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 118208171548823) (lf 837765199141748782) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001528610971) (lf 137449759113224) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 15973056524) (lf 5973286937) (lf 5973286937)) (node (lf 3473693) (lf 1108000964973576242) (lf 3473693) (lf 3473693))) (node (node (lf 34636696870927) (lf 954876381639639118) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 311329) (lf 2105535) (lf 2105535)) (node (lf 1876131) (lf 693636808537489430) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 1108019662308687988) (lf 3457359) (lf 3457359))) (node (node (lf 1044936279962452104) (lf 6420178592157042720796) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769480) (lf 7305550239107557474312) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104933028069) (lf 738675004639838234) (lf 139104933028069) (lf 139104933028069)) (lf 3359103))) (node (node (node (lf 113811198713999) (lf 878304192522305566) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638307680295) (lf 9150566932148176764958) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544308438262711230546) (lf 16778330120) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153061708850118846) (lf 1044942872669356070) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14563877015) (lf 954862087988478004) (lf 14563877015) (lf 14563877015)) (node (lf 8389107741) (lf 130852689379340) (lf 8389107741) (lf 8389107741)) (node (lf 12765570287955625000986) (lf 6051225688587089690638) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260711) (lf 130855441301572) (lf 3260711) (lf 3260711))) (node (node (lf 270367) (lf 1135024764781297750) (lf 270367) (lf 270367)) (node (lf 46734143692805) (lf 111063828299809) (lf 46734143692805) (lf 46734143692805)) (node (lf 1621361843598065704) (lf 891795194289373206) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3473751) (lf 1126035163148370036) (lf 3473751) (lf 3473751))) (node (node (lf 97318390243469) (lf 8043555121041219354652) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 8559964864919107715080) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528440148023) (lf 1126008768829112346) (lf 66528440148023) (lf 66528440148023)) (lf 819744752043212816)))) (node (node (node (node (lf 40134926082057) (lf 878297595049787416) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 8043708243428550230044) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 9076536749378697986056) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775554777) (lf 1098968476816818212) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 97316510998665) (lf 837761900606865448) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 8043618181331607306286) (lf 3825655833) (lf 3825655833)) (node (lf 65427317907479) (lf 1071941383104970764) (lf 65427317907479) (lf 65427317907479)) (node (lf 3449251) (lf 1108013059601661990) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426366930954) (lf 918836589504331834) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228243487) (lf 1107967980363235350) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 1098956382188912654) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 8560235114981610897478) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682362613922) (lf 6198817656675055681552) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 48933166964805) (lf 1654913) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657395039200673872) (lf 7748515298953851863062) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3457393))) (node (node (node (lf 221195) (lf 878288799225069596) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 8043555122140730982430) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 1044909887320375304) (lf 7583965257) (lf 7583965257)) (node (lf 1144052860663513306) (lf 1126008769500200996) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14228553880) (lf 900814494413422636) (lf 14228553880) (lf 14228553880)) (node (lf 16711622825) (lf 9298276023513268551766) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068054) (lf 909834886264160268) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3375385) (lf 945864778902454322) (lf 3375385) (lf 3375385))) (node (node (lf 10478164998020239958042) (lf 1080973872671359048) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516145) (lf 891802896977936420) (lf 516145) (lf 516145)) (node (lf 761889) (lf 13557153806) (lf 761889) (lf 761889)) (node (lf 3260743) (lf 14094516306) (lf 3260743) (lf 3260743))) (node (node (lf 89464347826477860678582280) (lf 7895918115857467949080) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502125705) (lf 6051162634893771505672) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662547) (lf 115458787917846) (lf 16443662547) (lf 16443662547)) (lf 3473785))) (node (node (node (lf 112161729937549) (lf 1116982328255512604) (lf 112161729937549) (lf 112161729937549)) (node (lf 11363716799950966136868) (lf 8043618172535514284062) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846528083) (lf 130855440809992) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140754468896956) (lf 1099009161968910372) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 117658348617879) (lf 954858789453594670) (lf 117658348617879) (lf 117658348617879)) (node (lf 137451571470490) (lf 725164211797442572) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711885015) (lf 9076897039547911536652) (lf 16711885015) (lf 16711885015)) (node (lf 3408159) (lf 2048050) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614550798358) (lf 1117005968225271886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 16778534950) (lf 2105533) (lf 2105533)) (node (lf 16443580645) (lf 9076491721079005593622) (lf 16443580645) (lf 16443580645)) (node (lf 3227987) (lf 135254024044626) (lf 3227987) (lf 3227987))) (node (node (lf 483373) (lf 7526983236581629083676) (lf 483373) (lf 483373)) (node (lf 119860459299010) (lf 78074452492296) (lf 119860459299010) (lf 119860459299010)) (node (lf 139104664461525) (lf 84665751093274) (lf 139104664461525) (lf 139104664461525)) (lf 3473791))) (node (node (node (lf 113261375783055) (lf 918841536971112478) (lf 113261375783055) (lf 113261375783055)) (node (lf 65424633258023) (lf 8043618178033072422952) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916741) (lf 1126034056388968456) (lf 14295916741) (lf 14295916741)) (node (lf 1056881) (lf 945864778902454310) (lf 1056881) (lf 1056881))) (node (node (lf 12416393353) (lf 1116991674574110772) (lf 12416393353) (lf 12416393353)) (node (lf 16980091067) (lf 88520215904270) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 1071941383239188494) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457321) (lf 9076743947946906239044) (lf 3457321) (lf 3457321))) (node (node (lf 1319071) (lf 1135026963804553306) (lf 1319071) (lf 1319071)) (node (lf 1459212463857246212) (lf 13153894433) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 132506789159081) (lf 10066640918) (lf 132506789159081) (lf 132506789159081)) (lf 3440987)) (node (node (lf 96768634421388) (lf 6862999529118679597084) (lf 96768634421388) (lf 96768634421388)) (node (lf 112713499443340) (lf 9076473698983914684424) (lf 112713499443340) (lf 112713499443340)) (node (lf 1684415537855774774) (lf 137452510724122) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 927831143100301328))))) (node (node (node (node (node (lf 872488965) (lf 1116982327450206224) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 7600896313666168111132) (lf 3288719399) (lf 3288719399)) (node (lf 1504253957957607494) (lf 8559982879317617229832) (lf 1504253957957607494) (lf 1504253957957607494)) (node (lf 140204310192311) (lf 134150754304026) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 82208726765350394861289480) (lf 981874339568369694) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730989123407855638) (lf 8043735271623384268840) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 7305550241306580729868) (lf 16443416773) (lf 16443416773)) (node (lf 3162371) (lf 1107994367903711270) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 918834390481076278) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 9529729038) (lf 16980091053) (lf 16980091053)) (node (lf 137453651968154) (lf 8560027918612425900046) (lf 137453651968154) (lf 137453651968154)) (node (lf 3457327) (lf 135253084520516) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 1135043456478969976) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 13288874054) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1117020815994978472) (lf 882787994900512790) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473761))) (node (node (node (lf 110512261243017) (lf 900809545872900120) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703017) (lf 9150566931048665137180) (lf 3288703017) (lf 3288703017)) (node (lf 1071971074416656526) (lf 111059801522184) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 136905641238745) (lf 945846087204618276) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 7674566190327676371080) (lf 954855490918711336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825541145) (lf 7896107283534492270646) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 909817294077853708) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 134156391448614) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 981891933633462330) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 891801247240732698) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 130851413573646) (lf 8523604055) (lf 8523604055)) (node (lf 3440961) (lf 1071984267951407174) (lf 3440961) (lf 3440961))) (node (node (lf 161631833489447) (lf 7895918111459421437968) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259986953) (lf 17248698450) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192074449) (lf 8560181045397803286550) (lf 132507192074449) (lf 132507192074449)) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 819744752848519196) (lf 42333143965709) (lf 42333143965709)) (node (lf 8855234388183685070992) (lf 7896017198347805163550) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 909834885995724808) (lf 16174948559) (lf 16174948559)) (node (lf 2072701) (lf 1107996570014367780) (lf 2072701) (lf 2072701))) (node (node (lf 47832447000599) (lf 981879287706239020) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064487963) (lf 738665108095639560) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401673) (lf 108861046964236) (lf 5973401673) (lf 5973401673)) (node (lf 3522841) (lf 137452241600562) (lf 3522841) (lf 3522841))) (node (node (lf 103914386186381) (lf 954875282128011340) (lf 103914386186381) (lf 103914386186381)) (node (lf 1056825) (lf 1107975676205760545) (lf 1056825) (lf 1056825)) (node (lf 1777873) (lf 1071984264193310734) (lf 1777873) (lf 1777873)) (node (lf 3539273) (lf 1108013065238921320) (lf 3539273) (lf 3539273))) (node (node (lf 128105521160357) (lf 6715425574329711493144) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 9076428662987640897544) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727597867093) (lf 135249997512726) (lf 68727597867093) (lf 68727597867093)) (lf 3375485))) (node (node (node (lf 43432789811215) (lf 774708756708950046) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 7896107270340352737310) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739748034) (lf 1071972169162571784) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204578889967) (lf 115454224252966) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10330428900450345598984) (lf 1135002774548742190) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 882782497342234636) (lf 4094124061) (lf 4094124061)) (node (lf 16711885001) (lf 7305586271203111387150) (lf 16711885001) (lf 16711885001)) (node (lf 3178789) (lf 7748524331441874059332) (lf 3178789) (lf 3178789))) (node (node (lf 105014032031887) (lf 1080980469741125716) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 127554154201138) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 7748371183765775745046) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 15973810280) (lf 3391829) (lf 3391829))) (node (node (lf 1342104577880981514) (lf 8855148809891132719132) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1495245659191222340) (lf 6051207670890045292552) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 9298276040563618382004) (lf 137449288548378) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 734172510832263184)))) (node (node (node (node (lf 4630618117) (lf 878287699444989976) (lf 4630618117) (lf 4630618117)) (node (lf 11142112670088899641358) (lf 8855274910680699322396) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858300615) (lf 7231862342004387381256) (lf 114912858300615) (lf 114912858300615)) (node (lf 1144050111280234678) (lf 90163309232164) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 82209907429036952849055752) (lf 1134996726899245086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 104465954168982) (lf 7822230229749414133804) (lf 104465954168982) (lf 104465954168982)) (node (lf 48934106488855) (lf 9076437672385918910476) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 15973564454) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 963877534855512118) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341815) (lf 130851414220814) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 9076536752677232869390) (lf 6241869853) (lf 6241869853)) (node (lf 3277107) (lf 1126035159927144516) (lf 3277107) (lf 3277107))) (node (node (lf 1315075283132653572) (lf 6346364587667236257808) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 179226167279687) (lf 115462277578785) (lf 179226167279687) (lf 179226167279687)) (node (lf 132507191861423) (lf 1044917583901769750) (lf 132507191861423) (lf 132507191861423)) (lf 3178857))) (node (node (node (lf 109962438312073) (lf 963859940656201752) (lf 109962438312073) (lf 109962438312073)) (node (lf 7583703081) (lf 6862945487022662680606) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 130851010822152) (lf 5436465229) (lf 5436465229)) (node (lf 9445854497302812229816) (lf 1071964474460110884) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12147990681) (lf 1116985077504344104) (lf 12147990681) (lf 12147990681)) (node (lf 12416639145) (lf 8043735281518988918842) (lf 12416639145) (lf 12416639145)) (node (lf 119311441649815) (lf 9076536751577721241612) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408145) (lf 137455328985126) (lf 3408145) (lf 3408145))) (node (node (lf 119859250954395) (lf 1144016570873266234) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325175) (lf 10805788698) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1071964472983715854) (lf 8523603999) (lf 8523603999)) (node (lf 3547567) (lf 134153707094086) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 6862891440528599253016) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485861384) (lf 2105582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1153054011731804368) (lf 945866982489210902) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3277175))) (node (node (node (lf 42334217805837) (lf 918823944650850332) (lf 42334217805837) (lf 42334217805837)) (node (lf 168229171806259) (lf 7527091324072197799966) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432081) (lf 8560181037701221892104) (lf 14027432081) (lf 14027432081)) (node (lf 1711438235534327868) (lf 127554355527716) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1252047979033067543) (lf 1144008874291871788) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3959840795) (lf 88519813251080) (lf 3959840795) (lf 3959840795)) (node (lf 8120901717) (lf 127552744914956) (lf 8120901717) (lf 8120901717)) (node (lf 3375389) (lf 135253487173682) (lf 3375389) (lf 3375389))) (node (node (lf 17044242358287) (lf 1117004868713644108) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564857) (lf 107762944606246) (lf 1564857) (lf 1564857)) (node (lf 140751985574048) (lf 1099009160492515342) (lf 140751985574048) (lf 140751985574048)) (node (lf 3490125) (lf 2048202) (lf 3490125) (lf 3490125))) (node (node (lf 828759099802157192) (lf 9372062965723380514840) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7969930299079227113608) (lf 639585916427550728) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1675407238955171892) (lf 137454926610454) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3473789))) (node (node (node (lf 9961593105863934074890) (lf 878300893987373086) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 31339772698647) (lf 8043735266125826129950) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 9076842994153359736840) (lf 1744981) (lf 1744981)) (node (lf 1153061709118619886) (lf 134148203626534) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10330573028833030774792) (lf 900818892459933748) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107765) (lf 945844441829752844) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 1071939184215900174) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 945866985576218692) (lf 3162407) (lf 3162407))) (node (node (lf 855771900802187406) (lf 981902377450422358) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1613893) (lf 135247849472033) (lf 1613893) (lf 1613893)) (node (lf 66527500509225) (lf 9076536757075279380502) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 1108016365787070568) (lf 3359063) (lf 3359063))) (node (node (lf 4094009381) (lf 6862945485923151052828) (lf 4094009381) (lf 4094009381)) (node (lf 114912724082885) (lf 7305586267904576503816) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 9076680874462378754074) (lf 2023543) (lf 2023543)) (lf 774708755769425936)))) (node (node (node (node (lf 22541666230281) (lf 774708756306296856) (lf 22541666230281) (lf 22541666230281)) (node (lf 130854635831471) (lf 7822338307344378200092) (lf 130854635831471) (lf 130854635831471)) (node (lf 114912858267791) (lf 90169080578056) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955258445145505848) (lf 1044925280483065892) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 97316511015049) (lf 878297596123529256) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515577) (lf 9150539918246993887276) (lf 1515577) (lf 1515577)) (node (lf 47834326425623) (lf 9076473701182937939980) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 1108000964973576230) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707979) (lf 1135007172595253302) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309039) (lf 1044917583901630486) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1044913185855160334) (lf 8389369933) (lf 8389369933)) (node (lf 3391797) (lf 130855441317958) (lf 3391797) (lf 3391797))) (node (node (lf 125905692598437) (lf 6715317483540607893520) (lf 125905692598437) (lf 125905692598437)) (node (lf 117661167575234) (lf 127556905869416) (lf 117661167575234) (lf 117661167575234)) (node (lf 131957436039342) (lf 1107967979624480790) (lf 131957436039342) (lf 131957436039342)) (lf 3375473))) (node (node (node (lf 106507) (lf 1134996726496591896) (lf 106507) (lf 106507)) (node (lf 11879702673) (lf 6862963501421172195358) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 882780298319118344) (lf 5436448841) (lf 5436448841)) (node (lf 140204713140411) (lf 1071965573971755044) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 12080873624) (lf 810742501865848876) (lf 12080873624) (lf 12080873624)) (node (lf 12416622745) (lf 9371927876426256826426) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 9395650572) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522833) (lf 130855037599794) (lf 3522833) (lf 3522833))) (node (node (lf 51129237069837) (lf 954873083104755784) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371806279240076607646) (lf 90163309215777) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056863) (lf 1071965572495360014) (lf 1056863) (lf 1056863)) (node (lf 3342661) (lf 1108016363505369158) (lf 3342661) (lf 3342661))) (node (node (lf 57727112224777) (lf 6420178589958019465240) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035271) (lf 2048161) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153054011328954544) (lf 1107996569074843670) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3408249))) (node (node (node (lf 112711552966797) (lf 981874339434151964) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325524299827) (lf 7600896314765679738910) (lf 64325524299827) (lf 64325524299827)) (node (lf 8855378520966094717072) (lf 945866981549686792) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153060609606975676) (lf 1126027461198151716) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118209782161559) (lf 900815593925050414) (lf 118209782161559) (lf 118209782161559)) (node (lf 104466222637210) (lf 725157614727577612) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 134149814779916) (lf 8120901657) (lf 8120901657)) (node (lf 3490077) (lf 15570108466) (lf 3490077) (lf 3490077))) (node (node (lf 52231030431771) (lf 963883580894396494) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 15972220961) (lf 1548473) (lf 1548473)) (node (lf 1990819) (lf 693636809342795798) (lf 1990819) (lf 1990819)) (node (lf 3539279) (lf 137455463907446) (lf 3539279) (lf 3539279))) (node (node (lf 1044936280432255112) (lf 6641539521041959993372) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 8560262142083443753096) (lf 909805199181332488) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104933028053) (lf 90170288537626) (lf 139104933028053) (lf 139104933028053)) (lf 3383707))) (node (node (node (lf 113811198828687) (lf 900809546275553310) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307680279) (lf 9298140884738121613342) (lf 34638307680279) (lf 34638307680279)) (node (lf 12544308438262711230532) (lf 1099009160089862152) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1056895) (lf 130855037599782) (lf 1056895) (lf 1056895))) (node (node (lf 101715094462601) (lf 963869287243235380) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107381) (lf 725164211931660302) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154291458074) (lf 693632410490978318) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3309863) (lf 1107996572161851460) (lf 3309863) (lf 3309863))) (node (node (lf 270365) (lf 1144031964036055126) (lf 270365) (lf 270365)) (node (lf 11953868503918762827780) (lf 111063829061700) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 128108474212521) (lf 111060741046294) (lf 128108474212521) (lf 128108474212521)) (lf 3539287)) (node (node (lf 103915460010125) (lf 9297933718055750565916) (lf 103915460010125) (lf 103915460010125)) (node (lf 114362968260804) (lf 82472499068936) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826975031351) (lf 1044946174559977498) (lf 69826975031351) (lf 69826975031351)) (lf 837759150552727568)))) (node (node (node (node (lf 9740205152083120300036) (lf 810737553325326360) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3288719405) (lf 8043735265026314502172) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 1125990075923202056) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905775554745) (lf 1107975676205776932) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 114908697043081) (lf 900812295390167080) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639543) (lf 7896026217641687826484) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 9076491715581447454732) (lf 65426780905495) (lf 65426780905495)) (node (lf 3482023) (lf 137454523580454) (lf 3482023) (lf 3482023))) (node (node (lf 10404369013426501148682) (lf 927843788759089210) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341871) (lf 137449759227926) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 1107963581577871374) (lf 6376087631) (lf 6376087631)) (node (lf 3391803) (lf 115462009143366) (lf 3391803) (lf 3391803))) (node (node (lf 1026919682631049378) (lf 6346391609265000529936) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 2105546) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200673840) (lf 8560172038198548529174) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3482023))) (node (node (node (lf 1155085) (lf 756694358065217564) (lf 1155085) (lf 1155085)) (node (lf 16174686381) (lf 6862972508620426952734) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 9127215112) (lf 5436416017) (lf 5436416017)) (node (lf 1144052860663513274) (lf 1044946175231066148) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 14228553884) (lf 918828892922937388) (lf 14228553884) (lf 14228553884)) (node (lf 16711622809) (lf 88520216551438) (lf 16711622809) (lf 16711622809)) (node (lf 1108004270018969750) (lf 107761535320076) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3408153) (lf 1044943972181000242) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280076) (lf 1117002669690388552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516129) (lf 111061681578020) (lf 516129) (lf 516129)) (node (lf 1056857) (lf 130855440859150) (lf 1056857) (lf 1056857)) (node (lf 3293511) (lf 130855978221650) (lf 3293511) (lf 3293511))) (node (node (lf 89464347826477860678565896) (lf 8043492068447412797464) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147913) (lf 630578717172793352) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846348531) (lf 9076743922658138800150) (lf 16846348531) (lf 16846348531)) (lf 3506553))) (node (node (node (lf 112161730035853) (lf 1134996726765027356) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622757) (lf 8855274911780210950174) (lf 12416622757) (lf 12416622757)) (node (lf 185823237144659) (lf 1098989368880562184) (lf 185823237144659) (lf 185823237144659)) (node (lf 2089087) (lf 1108016361223667748) (lf 2089087) (lf 2089087))) (node (node (lf 117659959230615) (lf 963865988708352046) (lf 117659959230615) (lf 117659959230615)) (node (lf 137451705688218) (lf 738678858970333196) (lf 137451705688218) (lf 137451705688218)) (node (lf 14564384921) (lf 5682272792713718054926) (lf 14564384921) (lf 14564384921)) (node (lf 3440927) (lf 135255903092786) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614550798350) (lf 1135020366734786638) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 107762944606258) (lf 1515697) (lf 1515697)) (node (lf 15638241477) (lf 1125984579304505366) (lf 15638241477) (lf 15638241477)) (node (lf 3277139) (lf 16778936402) (lf 3277139) (lf 3277139))) (node (node (lf 368651) (lf 7600770212876601507868) (lf 368651) (lf 368651)) (node (lf 119860593516738) (lf 1071934785766670344) (lf 119860593516738) (lf 119860593516738)) (node (lf 139104664461493) (lf 891797393312628762) (lf 139104664461493) (lf 139104664461493)) (lf 3506559))) (node (node (node (lf 927837191354318991) (lf 927831144039825438) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424633258007) (lf 7896107275837910876200) (lf 65424633258007) (lf 65424633258007)) (node (lf 16443416787) (lf 1126035155900612616) (lf 16443416787) (lf 16443416787)) (node (lf 2105599) (lf 1044943972181000230) (lf 2105599) (lf 2105599))) (node (node (lf 14563877001) (lf 1135006073083625524) (lf 14563877001) (lf 14563877001)) (node (lf 12685058221) (lf 882794047180668942) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 9076491716680959082510) (lf 138003407790235) (lf 138003407790235)) (node (lf 3506473) (lf 127556503011396) (lf 3506473) (lf 3506473))) (node (node (lf 1319069) (lf 1144034163059310682) (lf 1319069) (lf 1319069)) (node (lf 117111747322053) (lf 1107993268392067105) (lf 117111747322053) (lf 117111747322053)) (node (lf 136904835670185) (lf 130851950346262) (lf 136904835670185) (lf 136904835670185)) (lf 3318163)) (node (node (lf 103365905588364) (lf 8043591149838238384156) (lf 103365905588364) (lf 103365905588364)) (node (lf 114362968211596) (lf 1125982379341692936) (lf 114362968211596) (lf 114362968211596)) (node (lf 140204444672215) (lf 115459056353306) (lf 140204444672215) (lf 140204444672215)) (lf 954852740864573456))))))
set_option maxRecDepth 524288 in
private def p45431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5dc15380eea11f03bc1d686c7a11e1b1a860c0190452011482a45d18ba217742ad50bf847a02a285ec0fd01790f4e22a824501550f461e8854707a542ee184865aa03b110c80e46db82be1b6c3eb86ad0d9e022c1a0813ea173112c2a745a38cfa168a85bc18101aa05c285ac453015142ce11285a08cb3178432c50b18d020ae42ec862ea15f08f40ff50ad85ea193a29ec53d0a620314851815d215741bc35e505f8abe417a854c4db088a153a853c5790af600b21f6c371086e0fb2852c175085e01ac839c54520e605821d5c4cd06e20eaa851c4cb018a03aa0a0c17b008e14640a050a182ee0bc40228140a13f19e428985cd0ca13e260018f89023142762de836d08fe11aa84dc2ab09ae1ace2a286b301d542660108078a12f16fc31f50958df2069a849c2a9037d42461f9805a8d6f1adc847c72f0e8d42363d086b58f161ad2845c2310882022a844c5b91fcd41e617a81770a3641e2350c1770d412ade0c2800494f305e415584d701d641f430c46a18a360bd43504a658fa21b5e3c586d6945716e42ad4a158ac6156a4f6ca651456285408a89ec94cb29e45328109156d1b961bf83fe8d471a8c37250878ad60aa435d4a79821e041c53c4769876a00aa368c1770da11a7634e87688da303bc368813c8d431a8409e47698ed211d2326c2f50a3619348278614a10b05dc0a046fd8f3e1bf2393c34b01da1c9c360c7bb0d81420e393834aa07b40f41a5505582f24152840c6c10f761ac238dc7d70e3541e683c86a18dae1a843e8864ca013402409f507f85561854077907d8f7e1b163c586c48b4b08942d2507b81ae1bca83cc2f5028141462e49050a0ef1a840bc86c501dd41d62a2808b0d3e1e1a839d06f0f011ace36087bb0f091a7e34f86b2a0e31e5c837c7d70db541b603a85948f571f143d5506b88be3e5c125475f8ebe117a348c69100051cc6398837a8e331c6412d506981e2037a833c58103a12ed65c48ba7092a2ed2832c1850aca0672831c0b50bc51c5e2e482ef04b6186438b87cb0f6d41863e68378a0bf0f1c1c147cd8f9a064282ec6a30d6d416e12e8ff30d7d3eee2b28fbaa0b309d47e046d18da21f2c35f479d8d3e1e723a2c7bd0bdb1e7c3a245e78bda15442f350578e861eec3cd47018d461c0282ac08f0d621a7436080ee9f0b3e1439c5053846211042d2505185de1942827c7b70f931f2c3e4504d8b8e133c2898619209711d43b387b6a0933ed40d347cd8dda1cd63bf87348e331c643dd87cc8f531a8c36347318e621f0c3d44fad88c61d7e001875f0f2a1a42353c7c30d4d1be637c8fad071d411e13d86f0a08b12cc81d50438cfe153a4fbc23b032a073a4f9c9f305d20b944fb49f393e60bcc5095041899219ec14f83170bea40fe1a58617207b1ee4393503b86d20e6280fc44b203d40e68048140a00b15148028476a06f19dc2849000a06b05fc2a75033865640c611a82148fab1f543eb87c6a05f05fc17d832306c940b6195828e88cf119c281502b86be40a61a78214a04f15840ce50258b76156a811c23303fd408617b82d6a03f0dfc1e745b78d0a16da80ec3d908491c96392834aa03706540fd446788ce11a42e18506a0330f641fd501785ee0b621c2c36707093fee7fd834aa02b06140e7501389c202e2808c3690009403e2ca8428a01b16fc30449cf8cee19ec4e7500b8d461e32544c6770cf62a227ffc31b1ffd1ee634e87b8a013151436887cb0f05204e40888130009401e0bf8057029540163c187678f961d9a3c4c6a10f121512801c5270bee40062a287810d4b1a943ea8fc69c7738ec24b8e4c8e9f1e2c3a74fff853217dc7fec34b1f8e3fee3918ff98fae1f527fbc4e101793fd61ec85028d731f1435c4ff38f961c5a7f8c4e70c611eb608f875d0d931eb43644fef8abe0e127f6c48704d13fae2bf863295c32b8456f83649fd308ec17f819503f13f9e2ae855a9fcb16fc2ad4fe385fe09a27f0c2b5016d3f7e1a6835103f53f7611d81fa9fb70bfc11d83649fb3112c1bf83d69faf06147e84fd586460b5a7e7c0b71f9e02fa7e9c2bb1f9d3f461b580049f9f13943794fcd86ce0012081c18109d2040a379c18102051aae37987ad0d55199633b85270cc93f2e333860e8e3b1f5c38e4fc98cee14ac3324fc78cee19927e2c6790a360d2c0a087251f871f2c3684fc18cfa1aee2d1834b0f3a1e7c394469381961aec34986f5034d3efe2b2855a8edf1f5c3b74fbd8f2e1d463eb87509f77099c0cf4fb98f2a1aea7dbcfab07191cfe3bf873e8d1f1a3c0014fb59f1a1bba7c4cf890d913ece07884be9f631c1434bc0030d2b1a5c34a469b8d361be27d7c6f907223eb634d87408d1b1a3439d83908d531f1435446f18de206a27d5c73f0efe1bda7d4c6850cfe164a7d3c4951f4b0e447d1c4630d131cec3e2875a8d0f1cc4344868700053e8600881929f3f0dac1f983868eb33e143ac4f7d80063df40c94f9d849a3e5c23047618efe1d827cdc7950ebd3e66231824f1f2f1d843bf87109f2b06c40d346f18de21a34386824e9f273de43864f9184fa093a7c7c70b1f1b1f0c3734f8b84b20932387c7950e1d3e263d6868e9f0f1a3437881a29f0b1f0c3984f83859e093a7c0c09100f93dfe0018f7d8dce1f0c3434f7b8f8a1cea7bcc7c50de11176245845c9eef10f4117856d0b45) (q (ReplayFast.packedGroup 6 0x14027dacfb50349425e1ae8355212e436416b50d38b86434a8dac1ab23551a16342867f0836164a8d9c0390d2d1c5e1528716a3631f2439551afa0a6423482f51ad87b214028d5c011031d46a63cb91a79ff2198a8d2c695034d468e1618640a3431ac48cfc6c101dd41de83b834aa33b1d543ee519b9f0a0e328ccc5550009465e17a851b0fa2193a8cac5910ce9464e1598630a323052c18080bca31f0bec0a5518d866205ba8c5c5c309fa11aa8c4c73b0719461e1cd8584a30b0cac8c1c2b10521460611b80aca2ff18442fd517d8ec2118a8bdc2e922f319443e48724a24b09ac892517780d202328bac27d034d45ce1068d26a2e30c9c16b516f89fa44aa8b6c599088e16da8b5c28519c945a613f824e86db0db4002516789fa1912596c2ff04660d92578d13f0c7d2bbe5788aef06c92cae5968b2b06c945962068fbd0b45458e2dd91618bc2190a7ddc1851f75457e13e824a9f0f11342db47039f0e1c0a8aec23f0b65455e13e81a70356455a8adc1c9033945663d786f4a2af44940ce515581e200aa8a9c3a1180d454624a838ea29f111c1ca514d9ff6198a8a5c597048a01f28a4c45f0736122c1cb514789160e421e3c3c71fdd45163878690a28719148a0c63d05fa197289fc3030cb944f6159862ea27744cc02d5139882a44de1db8394a237446c37643b5876a0e5a14ac90d05270a541a78292a26b0b3c7c85133860a07ea23dc47b070944c613e8beaa25f16142c082bd0c5d44b67c690c0a257170c236512981260162893c2610bd11a1e3438378a24b09441255123888e16ca890c3090c85447e11981fa9fcf16ec7f3511d85561cb2860c1af2181446e0048696a2330a140d451178d72034288ac6e30695444e10681a8a2231d543c1510f89ba18ba886c4ef08c5442e38f8724a2130a44883c2b101b944161cd846f0709440e2fd856f034d44061cf838ea1ff024401650fd81e200ba602c3a9180943ee87790f0a1f31a2422f50f79f721a4287ac46f08bd43ce3ce85a2a1df0b4c87750f18b761914321866b0ca60d92877c2d506c91ede27580bc8f0f1edc3e486508e171e1c38550ed84a20932875c3a1071d43a624a84991ac9430e0db90c18012063a85fc3070cb93e3e102859b0b2d064e1258f8f032528561b385bb142942ce1b48fbea15b0be40ff50a588e6117a851c31d2149426e07880b8a11f1e243ef50878286017a83fc68b1ef60e3a828c45f0eb20df27dfc1850b763efa826c5a120731e743c15037804602aa816c5fd08c6197c27786448db705dc36d4feb89aa423a7edc22f210d3f160bb903894f30c5481b47d7887e4302326c6790c991f2e0bc909a8e2f19e438b47c58cf641fa3e1c2af20591eee0bb8fc48f4b19e4826479f89a2430a3cac67d21651e4633d8a78875710dc1d5478f82f2428a1f6c51107d91e2e33c90ac8eff19ec82845a58cfa1692397c2b51fb51c863418fea8c3319ec30c46178cf6185a09fc177027d04f60bb813c827305dc09c413b82ee04ea331c6770cc5198633b8660810f05ec043408982f6022230ac67b0c29192e33c864a811f05ec047408b82f6022a2cfc67d0b3d167633e859c81df05e407740e982f203a2075c17901d5039e0bc80e681db05e407646518cf21942324c6790c91193e33c864e8b4319f42d046d98e5e1b62371c78b0dc5000e39080028e271c8438946cd8efe1b323aac79f0ea91d363cf874c8e0f1e7c38347738f761dca3a1c7bb0e851dee3e5877a8e931f2c3a4471f8f961c7a3bcc7d70ef11b2e3ca86ca8f1b1f143c847878f861e923c2c7c30f1d15163c685448f071e1c2a247818f0a1512395c7830a891ca63c0854486971cac1a546998e520d2a001c69900051a2e345800282b705d40ad415d82ea05720afc17502bd05660ba8158811b05ec046416182ea058232cc6810cb13fc63418ff0a1771a0485d50b5830642fa84fc1832169409e0c29026a1170bbc84f505f82f6422a829c67d20a5407e270901e93ef0ad44fb4fef86ce3fba056c1830159029e0c180a6814b060c05240ab830602aa1c1c367070502a60c180a8829705fc0a543db86d60f6a0b8c17d02e105b60be816c8b6b1a142da45b38d0a16ca2d8c6850b6116be34285ae87030d9c1c0438786ce0e1a234c36d08d13dde33e8f76872f0da41cb439586d20e52235c36d08d511b61b6846c87bf0dac1ef43dd86d60f7232ec6810cb918ce34186328ceb19fc33a46318d0618c2317c6830c5d18b6341862c833706140cd419d830a06720ccc1850331067e0c2819e82d705f40b5416f82fa05ba339c67f0ce519c633f86708cdf19fc337465b8d02196a32bc6810cad1956340865487a7060c1e9500b86ce417a803c305200d1cb61a5854520161cb2873c143025d1b9e37386ee8e471c8c1a550e586961cbc39650e382c601ea870c09100b90e661b484210731086e0488078843308641a8821aa1bf3dec37450dd816a04a284bc6810cfe425a86dc4650bc54366340867f09fe16fc31e4abd8b9a2af286bc26b0916431a86ac6130bf51dd63aa879f0ee9434e340867f09f218f23d7c7950f5d434613586f09f6f3edc0d446e78f861b9c0c747339ef21cca867c1a90d2b000c34a86f6a19b058c07150cb87221cee001873b0f8a1a2a864c1630101431e7d781a8a18b019c0348a40a187) (ReplayFast.packedGroup 6 0x28761ad83632035266e0bf81831336110411882ab0cf605cc87287a30b41280e917865a90b305fc1ad865b0cba16ec42c88570c8a27ee1a9908925591d5e0be817f13ca0c4c0c1899b1362153432382e91406289c5db86411766159c3ab8229044608c44fa89fb144a16348ae47578c8e190426b82ab0cf205fc0c1899b02fa27940b9835321ca1f043ab87a30c2e17bc33a92b91f8228942c58a1d0a5a019c2054bb385562edc33c817f0306266c0b9854d06c616dc5128231088243947e087d30c8e192c3098bb3258716fc32152c182a603aa501c64714064afe3208bb69407191c2a5836106a6280c338862f0b76190a501c2e90cf205f40bf89e50626060c4cd89b102e615341b181810bde18042ff8a0301c2030c14e8b1f0cce16cc5128231059e0a1e391871b050d4af63c092bb8ee6128a530c18302fa268c1188a5e942305f40bf8a61021228428f8c17d02fe47c24d7c17d02fe06044d7810913754ae60c1817f1336414c21a8a250b1628724dfc1070a3629da4d8c17d02fe06044df81071361473633d82ab09ae473430b52b78a9a0d8c2bd85b6a56b0234959c69f0d314456061829d222a05828f8d1f114c548f66eb814f1a112d4e0f8818e95a34a7c91e411b8d92046a565cb5315a206c45654b53835e06dc5a94b4796de09645a352b1899e171c30a52af8246052a956cfe70ce14aae06c816ca553131c2928544a54f00bc05552a58572176c31952a38072000a240c48106b94a8601e8002a53f0e5c222903aa53b0f7422183dea5370ea40db90c30ae61e343745299888e16d21bcc00b06f14a5e0fe88bea52b0ecc1c2528d8886170c89591f908d5499e5cd818302fe4a341ec805b24ce4a340c1817d06c60d4c949c41f25211a36346875aa523085c03c528f8cce164a946c18302fa01ec01d8b08a51711640608497051e12ec442882f018624328e1c185030605fc1ad836323854a2624c8f98a50f122c06e5267806e499a942c26901754a0e24b827b1f314a060c1817d00f549fe0c1817d083a01ea93ec39b005549ee30d85e4a4f304f40ae906f0d9d49de07592758d82420a939c52f0642057a938c2f50ca149be09f86d5011549b63dc86b0a4d745141275269880201ea933c03b15ad499623780baa4c711bc12880ba84030efc1ca41fd83fa0d64100526186be0d5c15681ff0331497e017802909b6114c1ae525d848208d403e525b8662163433a50818556135c07690810119496626d84b8a4af019418e8160a4ab10ec2888780a4a70abc11a81d6a4a30aac30a524f89c213641cb41f78c1e182c256863283eb07d40fb82dea49b0cbc30386748cb30c0c32c524b883a0f6a924cebf229e16d2923cebf0b6a11540165245883e0f6a921c49708bd490622980aaa47f050c094523d87ae0e5a91dc33502dd48e622480aca46f097c0cc52358b923652919c63b0ce146561999194a4631904917c6450b761972916c32f0ce148ae27480b8a453164c913c599244b08e42db5223872a484481d522185620a3a90fd1b10ca13afe22885b49d6b3afc1d08eb4a43b12dc06f521b8886109a90cc60b0c1e1374319437987420de290bc2b5017947f68fe8574a42b13e4895521389b202f2908c4db0d01483e19680d902e1483611d82f905bd482e01f81f8a4131d8c22f5207892e3e92902c2d9025144b60d781a5225a1bba901c17f030202e2900c4470b1e08e42da51ff873e15cc1c691fd8e7e1e4a8fdc4510b5d47e626c835ca3ef199c30451f589f20f728f9c327024e05b28d2c27b234941b68368592a347180c89e517989ba18c287dc4d908ca12f2878c53b0a7e150418a91788b8312d42e084688e430af439041bb8e02439413a81baa1df0c3c14c8724a1a7146c85cc7c90c9d42a628d804f027e29943275097854a172430a50358456168209dc047027540be19786070ce13ea612280ac9773136c27480de976b16dc5d8c65b175f3f9c32e4ba7829202da5cfc4eb0c65174e2e9855a97130f142c34b698aaa160a596c3330b252af66c684731b0d0d561aa8b2c8e5f0d5487d468586aa43c2341c35521dd1a061aa90b88cff0d54854454f86aa40d22a4c3550e5d0d961aa902e86bb0d542a742df86aa0d9216ec2dd069a0b7a1aacbaf17723ea42008b9f21a6152484b868509721a0c1aa85bb0d0219fc5c48b69176a2ec41c88fa50e7a13bc8d1835c8d072ee45cf90d3174d0d7634186810e1e3e6c126845f0b962af21aacb9f17721a0433f835d06aa18f431f84ff05ad47c60848a128f4f173c23087610f4d47be7cb824c8f9b00443e6837aa3db06ac0ce51eb8a5e0c8480050518642198a555c47320a129ae50c8a6b020e2aaa51ec4fd025528de4e98a3d021e28da8f4c4650a05479e2ab863d024e18fa8f2c0910055478e3e891e18dae04f28efc13f20be1b5634f86d4a3bb0aac26b861723b7168c8ecc79d0f79475e0d981a4a3ab089422091d38b46423404651d185d21cb288dc27b0495430688d90c0956b2ad40838a288d6f1adc1d651cf80220de28e6c7b90f01472e387824aa393050c05f4fb180223ec22a9c5550aa600128e3c47f08d1471600c9054a38707ec02c51c18bde3f1a804c2f5008e40228dfc17705e2013c80451bd82ba1a8c2a251bb84fa431a8dcc01106f946de0d881a48eb31d6422f50d988ca))) (q (ReplayFast.packedGroup 6 0x60c0bf810b021226640be854d06c6005450785b313ca162c4fc807f00ca2c2200ac13502fe042c084884b109226bc2a5836102fa0d4c0c081510406005450882cd0dfa280407080c3163e199c1bf4015830605fc084899913f2019422082310cfa044c29189af02e6135c0d187890e52151438487a120de417410785a324ae02342b580c3034e005434a4203821604241a9820282a304d4085810906a60544101c6750bde080c50881a3021626bc26b82ab030605fc0848999088208c433e81350a4605cc1ad8363239a1cb43c4856b0f7e27bc30a85c50cba47c44f982ef203627f2101c17f0212212c42489af02fa060416686fd140203840618b1882a3060c0bf81091332110433e884b1092148c4d781730b22281c03381a302a2284416686fd1402282c06184cb20e5054626b8150834705fc425884906b614342848a13141205562e8865c82a3060c0bf8999088208c433e854b02e615343c487290a8a1e843a8905d0b46103404685670ad20e2400983d5140904d60c1817f021604244cc884b1092044c4d7817d067a0c840aa8151063a0c644f689f9140227941668a0f142211048408017002a1a5c37b81a313ea2d7433389fe821705f40bf810b14ba04d4558820306420c744f689e51539080e0bf810b141a05f452e8927124a15341b18135156216cc2db8137156a0bd428d8181139a080c55984d705560ddc0c189ab02e61d5c4f6852f0cc61f7c3f0878921ca10d41118aad0b1e2a723abc54d06c616cc0c189ab02fa29740b989e50b162a7455682230a5a10d439641578a5e41420a9c7870c3104de1ad8bb0826b060408589cd04062acc26b82ab06ee05fc5068183135605f452e817306b60d8c118844102ae2ad432e8153026e0bb4178813515422a5482a8017203629f20a9c925124e06044e68183135605f452e817f064205540a8831d063227b48408a9d154a27ec009801724a629f209bc153088208c4396834b026e1ad4362905f029e03aa0a9c23102a5055e11884d705560bd43ab815382ae054c93b479f8d8a03aa3abc2f50a36110411884d705561cb40a887ca84070ddc0858925124e06044e6817f141a060c4d5817d14ba152c1b0817306b6222410182a7053a0a8c53e8aa515424adc1668ab113da110429787570cba18bc3908ab50bde2aa428d84d523d51d5e0c089cd02fe28340be8a5d02e617142ed85d9155e2ad428a84d1243d0dde0858925124e05f452e817f06b615341b1867d0cf22b045588ab5175e16da101c10b135222241018181139a05fc5068183135605f452e817306b60d2c39286c50f921d5c53e80170f3e2abc1bb865d156a26c628d878a8eaf042c4d488890406060c4d592b70eae110455849a9924a249c0be8a5d02fe0c8418c89ed059a2a92444c17f021628340be8a5d06b60bb417a8aa1144e2ad23abc181139a05fc5068183135605f452e854b02e60d2c39286c50f921d5c554872106ee2abc28a84d125821cb23abc6c509aa15da1bbc5c50bae2ad428d86508407060c4d5822d046229f495b8ab08217060c0be817302fe26c43ab810705ce22244d48887021614cc29f853b09a2132c26a84d714de29c45348a7504061bf44f68377137e439411682311466216453949bf8a9605f415382a3146629242ed872086ef152c1b0817d0fc21f4c7e385ef0c5e17142eb83768dfb152c1b083530bfe0dfe31892ad0c5d080e0be8887111205fc187831514a20b344f6410b82fa1d5c0838887030626a444482e7136205cc0bf810b1466005c11682a706fe27b44df8a730cfa11044cd830f14a20b3453a856b20aa0a9c116801702fa05fc1ad8363007e011451b80ef04061b0c0c386fd2125266e153899a937f060c0be89a902e615341b185b30b162794536807f148210d48628311157e4ad21bfc9b1054e060c0be810713520b9c0b98677062a266a085c17d0eae041c4438183135222244d8817302fe0d6c1bf810b06760a7415582a314a229d452492b714e6110416689ed144a17bc3018a710a4e3f1c3ef8789137e289e2ec865c944b05f4083818313520b9c2a58361216218c489e89bf14ee159c2e286510f9e28763ce9052859b152c1b083530c0218c4956913c82170b3408549ff86c20d4c14849f586c60d4c10b49e58a9a0d8c2c685b282171d5c083837f030605f44d4817302fe0d6c2a683630216088c1188a4114e616cc42c858f0b1a29a453689ed246210fc295865b0cc626fc84743778ca229da085c757020e05f41bb8a491362060c4d4817306fe0b9c84186c1069615dc36b90e50eda1f4c085835b13ca19742e285e114de14544f8437782e61d5c083837f05ce420c36089b106ee03ba4f8c0ef028211dc00a868693cb1d5c083817d137e1e2c53b48598a9a0d8c2be85b68aef0064077437f82fa19f433d8a73256e29d21bbc17d0eae041c443888906b615341b183770cfa19e45398bb514ed0dde3ab817d020e26c40c189a9021600540018737003229a40098251110e2224173854b02e605fc2a6834b0dae0504535885914de0ddc1bf8b8107ae15dc2ad8fe70b86122242cc17f030249923abc17f06b606043ab8a290cba21642ec85d70175266e00b822d20ed21660bf8757145205f44f28313136215341b18a2710b216dc512899b05ca0b8c16389f513fe28744f8856b16cd) (q (ReplayFast.packedGroup 6 0xb32384c4d30ad2185a37ec3030cad1b9611982148dab0b8c14c8698851303b4144871b0d791aee15586168c830b9411490e48c0b03bc23b87670d7d0df61be92a10e6d177e36080ec8bbb12dc1cb45d3a34202322e8c4d705561c9a2bbc6c101d513ce3a683ea87ab08c422086ba8727110481c905286ff192c8d387c686ef107c1ef42cd84621682101c23108824132096c4d7223900560be817f025a005459741a38a9a0dac1b383f682ab1b5404741518a1a13da09bc55d0c361602086c55d0c36160a085c4952375038615584d7207d01fe8f0834a80631cac7e1813c802b152c1b0818302fa05cc0bf835b0302042c00a8115021e26b44ca803113ce19f4118844100fe03844f68151062a196c33189eb0fb21f747fc850d05d21f243ce87290ca2168c26b85c50ace18cc4f440e180fe05fc0858015022a060c0be810f132a00c44f384410cfa20f441d817306b6043407090530f4205543c440e18216005408a810f01c201fc0bf817d0062279c09b8667176d04de2b3810d02fe05f441e8181135a20ec2a5836106b60d4c338863113d20aac2b489db026e068c0aac50d0a1227ac0aa89e0834704340bf818302fa2654220867d030226b40b9919f0f0104de0bf818302fa2654220867d1076152c0b9835b0a9a004c1eb8a150cba27ac28682e9026b42e439540e186b6038432e92bf06b619741a98675258619ca086c17f02fa20f40c089ad1076132c26b89e30dfa27a2070c07f02fe042c00a8115030605f408789950062279c22082310cfa20f40c089ad107605cc2e280e113d6143417486510fa21e2426884cb09ae27844f189e90bb61bf44eb89ed054643c2070c17f0216005408a817d021e20f441d835b0cb616ec07085df0ab503860858015022a043c0bf817d107a060441d85d1017501fe0858015022a05fc0be810f107a060441d835b06a6147429089e313da01fc33a86730c0a156c321865d0bba177c05d407f82fe042c00a810f022a05f441e883b06b601fc17482e313d6275c32e85df0ba501fe00a810b022a043c0be817f0a4227b428f89df0b2227541888181135a20f441d851d13c61bf44f482ab0a66060c4ca803113ce1104118867d0a9605cc2a68fc10696159c2b486c513b60e4c1ea801301dd00c60858015021e04540be817f0a9a0d8c2d980310a42147c4f6858b13bd00c60858015022a043c086807f02fa05fc41e883b0a9a0d8c2d985b7026e27ac174850d0cf2060c4ca8181135a152c1b081730f1215143e887a90ca2171407089db003204d44f492b70c5e00c456a86670c8104d60be818102fe26b415580ee81c304340be817f030626540c089ad01c221644f489d10556005c077410d82fa06040bf89ad09aa135c4ed80e113d101fe00a817d02160454087817f107a20ec2a683630b6616dc09b89eb05d219e40c18995030226b40b98535086a10fc4ef89db021a163c07089ed13aa27a418a82230556453200ac10b030605f40b9817f06b615341b189af002a21d44ec89a310e6080c03f8a11055604d429a8441086a297c52b85b3021a163c5da89ed147e47c418f822305ea453209ac17d002a042c4d7817f13b201fc50884d70406143c0b9813513da14843c4835b1406465c8f841358406042c4d7807f1422135c0be817f002a27642878173034615143d4905d0f121efc15588730306268c43a854d06c60ddc52b82cd0b6e27942b38137147e18648f8822300d2171c2bb808b14b204d452942cd82fa0054101810b135e01fc50884d702fe2764287817303461e243d082cc86ef080c08589af00fe284426b817d02fe00544ec850f02e6068c3c487a1021a0b3652f8a610b41068e085807f142205f40bf801513b2143c4398875135e1474279851f14b6295c0868a5f03460b341bf8bb70cce0dda1bfc17d0726106c529856917290dde2a5835b0972170c321815508d50b3626b817d10e621d41ad83530cea19cc2f786050c86156c32e85c50bba49448258a58834700540be810b0a3e295c0868567002a05f452f810b02fe276428788730306268c43a813720a647c43cc87c90f1504362a683630b1616ca03fc20302fa00544398875021605fc08681a300fe14742908a5b0dfa27b2101c17d002a21cc43a817f06b615341b1867d0cee19e452f89ed14c616dc4fd865c834705f400a887302fe276443a810b135e152c1b084d10996135452c8a5b14a61bf44f680e114c204d40d186310c664a9430185d7148a292c8f882ef05460c6c3dd41a381c229840be8a5f021a060c4d185670afe28bc00b808f0d6a1e842d1413582fa060c4d1817f13b2153401f80470dca2952070c54d06c60382086c17d0306268c2a68363088210fc52f8a5301c315e42db407f821605f40bf801513b2143c0b987890e5615143e88fc30ece1ea4085817d02fe00544ec810d0a1e26bc1ad807f0b8a19743c591f080ff05f40c189a302fe27641ad927114c619742eb85d914b2291415182ed0aee27c200ac18302fe042c084899900fe283c220823102fa00544f68677026a148c4d7854b06c205cc1ad86630fba1f7c3ce85a30ace054432d91f10a1a1e2426b8a1101c218ca0a8c35b246103862e287d90f921f7c0b9817f0a1a19443c482ef09a227f42ed8a0880ff05fc00a810b0212212c424854d06c616dc09b92be802b) (ReplayFast.packedGroup 6 0x17f624b827f259a044408b81131ffe45a2088c4970222118a165c68d24861d6c3d586b9092e4a9413f82cb0bfa17ec067852b2556198a8f6c03d259939ee16792a49a273a1c167849904fe4a2495484ef1a2639ec1bb8e82954b2a9422f875b0ec63de438991ed22bd416e82d80eea3db094412491ec954b12545528f90a5df136430640cb82ea05e406552ed889a4ba2975c58725d3090c2d952e7892a117a8adc6110c153156133915b18a94b9639f876117120dd49215093801e424a971c5b90c36178a970cda925aa3a12944c27f25114b7e12080aaa5bb114c1eb41e583ca078c37851878356461a96dc01125a94b661578290a5af0cd433a52d5807a4b4e1679226a5a3342c16791baa59f00bc015824103a14b3624c827f0d223eb47dc870f01a204548b452ab85564aaa965c50300294b2626b87c4a58f11cc93552c585761bca961c47322914b063b784a494130d4c1ad82db85b6282295fc23d15814ae681e8614a56f09fc92852b584f609fc74b517d89de45f2954c039029e4aa4348411f8072053c08f8690a55b186c09b85870486448a955c0ef0f521f82954cfb901a14a9624c8aa522d14a5e2dc9270a51b15fc7f84e3f9c7e0efc609528b9f8e0584942c6a30fc149c630d85e8a4d74a848a452658c3618228f6d1ed034d468e30691a30c1149861948674a4ab17ac2f19253857245e2928cd5d04f637928bfd17f0bd1433e13d90cea46f12dc1cc5233866616443395231949206041ad817f06c2152c2449284a45f04cc08c522784f649aa3a2c6170e8a0eb2911c0111425487e2ae8f2ea413105c1ae51f794ca26c28f8c4ff07b902ee128813308b602ec07280cca3df0c1c31f51eb8ce6182a08fc6cb023d3e062108f808f631d843d851cf877a0e5a8e6c2150b2d472e19582148f5b1eb4230519fa4fe467a8a4c7630e6e45241bd49ffa37227fc23051bf859e40fa8ddc20d0de1468e1978672a3430eec2568396a33f492c20e9222a337140c3225197856618ca8acc32702d92aae24b8aaaa28f1d44205513d8e9a1e0a3a5c3af0e861d2a88ecfff049d446e0688115049d41f635d907d01d9445e0ee824ca22b0e7c5c4510d8f721aea87ccf410ac2390239dc73b171143c6006803703e23df2877c401228d43163338644a17306c44f046e783621b9c8db50a988e6490a849c03500051a265c486892485423e24b847321f22e223ddc2410f754146014909f005d413611f85b6a0971ea43e94a25837a1c043d146a9944a3e4c7d4406d8d5201b281fc20d208d40e627f83de9f5306c47d4501b859e4a0a7ffd1170e193fae0488058838b071491b4fdb88021a327e5c6670b293ea613d81a68eb31d648dc4fa38e821d8c51f4f9984fa42527cbc4b11359353e24b8fa317112ab61cf8c14831f2ab40c74cdf9c5206cc70741118eb63e6435c811101a12ed61cf919b0f152ece1d08a36976308dc16f4baf840a3e025cfc667244e4a3a346c4970d1a490a5cac33102d92e2624b838e8bab175431f4b8185be152c25d4b67828602e25aeca9506ba103c1ed4b53891628a258fc23f048a0172584c5a90b252b5628283de95830bfc0fd4abf84d22ad618080b8956705fc0c1805895630bdc1344aafa4860b3c8f74aada1be0e32554c55114b52a967cb845e8f9b0e843e6468787421a1a550c3c900592a7e1fb805e953b0c8c16f4a9587e20d7253ec3b9005529e61a7817094ef4a741ae4a75865e1662539c6670c7929c639b837a948f0cc42cc4a438716339a4e3ca9f148603144e349c9807a0b3c8a2824c937326e452380c3139129be67282cf19bd26e606480c7137129b602d830500b929ae198817094c706045314a699a4e09646a74a6382fe02da530c2370155018617c80608dd706448e586ea94bf0ccc3394a5d8d461f02522c65d1faa18fa385c4d91489173e38585ce94b7199c3054a59877612bc1cb4a5789c618b252ac285034e456486a4a53883640ea528c47908d1292e27783dc9493106c91183da948b137c05e4a4188220fc41ed4a3f8722100488683de946f466c1bd4a3389f247d494683de945f18444d64a29877e0e5a513c6b9019d289612c911a942700f416791451f1528460d8839f0f99283e3108608941b1c44277873507ba0f848dc4a0b8aa2450a504c5050029281e11b8058940b08e410a4a03883608024ffc4ef13fd280624b92a1241127fe1f083dc93fb0e2494541bb853606ea096c179025927ee0bc911493f319dc7ff460589a218121c9c67d072517460bc85d087ab05ec1ea420382f6080a070c17901c1266e0bd899a93eb05d48f549f18a3246fa4f7c1791fd527b633d8fda93d7148453c46d5861e1b52320c17b0c8127a60bc91cc93cf10c495449e582f649524f1c2e321dd1a1600a86848faf13543eb47cb8cf61f2a3e2c1790f891c6e118871a93c300345a949df855e49824edc185252d04ee28c813a93b30bcc85449d78abe2e22350c6790d411aee26b86ba859b110416649d18a3649c24e6c56303ab121c1c241d383aa0d7c0e949bf89ae49424d7c5bf1f9526b62df91f693570cb495549a9866a19c24d1c33502e11c86273872093330afc5cf492789ba468a444c4551f51216619492329097002c1d4837a8f771124054478b873e473a3abc35106be0a3a393c51107d51c6e220808b211a)))) (q (q (ReplayFast.packedGroup 6 0x6fe01e80bb092e04440898e170022000c7d140bb858e0da455b82c70176002c00881bf181646fc5e6919f182506fe05d8011058e003c16581bf1c2a09ec8df82cf0de2390c68282051f0106fe8cf81bf04f646fc9688af914910b2e65191bf1902467c65342c79e2a0dac05d8011058e2adc70942c78176003c008800b058e46fc69a42c786d62adc6528c111c6e0b3c20f8baf208d02ee05d8e3883ef0be416b40bb83ee4b54163803d259a0b2c68f8ea925460b3c3b180bb25550b2e01e927f14924b3475442c7a5aa344c0fbc1110596283496a82c7233e3a940fb8e1b0aca346495192c31d4d0b1e96a8a0d05960dac1638fe51fae3882163c185058d07de8cf855103ed02ee01c86910e1e3ee4237814f017507de20d8667251e166411c8215069e0cac19281f70baa2aa2165c2cb141a467c96a837d007a467c1678d1b029e4a8c08f86911f1227fc22d8fb9026611bc1df80cc86fb106c3338a490b320d4c1b18214859711643d392d5059e0b2c690811f09de3aac20d83de8597041420e42c7a5aa06fe59a8a491c35045e01e86970e223e0a088c56706fa044c0888117037e1584005856702260b1c0e48c3322d239ea0dfc00b0022387c8b482cb073a1a2208bc1110ace0df408985fd1d45044e08980d082230df42b381110016044c08b81bf0ac2309c0e482c7833a094416782c6837f159c08980111c29045e1be8111022e16e42ae82cf037e11bc9388251058f09349728710837f186c2dc855d0712030422c92430ec61c4c127824d04d6094430685e9090a12ea08bc36b0ace0df408881130016004408b8c0b030a15847f28c34822f0dac2b3837d0222044c08b81850ac207247f2819d04a22abc2398eae822f004400784971c3a328c23990a9059e1d6c3ae87630d721b24389824f049a045c0a6814f1a0602440df4117819a039408b41bf9fb601ea08bc00104a2092491780b68227002c008849704f64b9437b87110352069c127824b04420b1c15081bf0dfe1bec3628ff304ba42a4847875b073a289a088c37d0b1215742dc803d14020b3c34b846f0e2243b493840d1892e09ec0688111022e044c88e40d184f6125c3488fad01a2489a3d6c25101ca02f22c4c37d0b1234742398a008b1300f400187410ec6125c51f43bf81ca02e205dc11f1f1202ec126437d877e0304149837d1406004400585890f5a09fc1b4800b0022159c4878c631fce3efc16792a51c7e0dd4482490f84fe0da400881050182243c7f38fbf233e05ac91e8870921f041416e82cf04fe240c80847ad86d200443d68e471f7e3d5a3d6c01116121eb22c4c55d01820a4c22c84c11e62126413f890f121a40942c44a03877e280c8f692d51d262d6c5248ea89497053c4384a03877e4b5468947a7a5aa3a221bec3bf0f4e11cc501837d0022002c73d847314962d243b187131f0609ec7494b4988e6117c5a98c609497292c5848e1e949709ec167824f0e221d84955845f16a631e23d6cb491492397a1beca030f4e11cc1df837d1cf64b54749437d88e639ec23992d5007a0b3c1be83e12496347c0a78a4b0f59280e3d38473077e39ec79847a7877e3cbc62a87a71e96002c5848c1b1406397262ac0110f4f47b43d34b09830a40423d3d2d51d5916262ae8c551c790efe63e87a716123a042b390f91d020da40608e9100163ccc7ce84731c8a16241df90b3167e44e41ae43bf877e3172799c3691e6638527cec2cf06d209ec12787110ec2117c2458a291e66304a722ce451e6706147f24e919d0216fc9638d1d25424524237927125aa099c70a43bf84020efc9564e81802238e696a8e8c9a3b00f49698e90961331f478a87a78f4e27262aa8fd08b1316fc2a384ad077618843068609135a1d5c334828f0b660abc2c447a78f4e0dac0828fe5030a468468e89c91c7211bc7ce800f1e66199c20d8b091d013e7696a8e189c73061471c926b1492003c79ad1c315bd27262df801124d611bc93882511391347668e8e39030a11641b792309c73061471c800f1e672d145ae8cac9c734b5470d4d1d830a11641b780111a3a11cc91892d51d4d347600891491f3a4a8c96a837d07c234723d3c5bf020a030422c87a70c3638e433389ad0c161d5c74084d909753a062df861b0cce182c13589ad0916157493892e304a20c0c156824b1faa1a148be87109c730dac3d38fbf1c6e0044506d2d51d011e9e3d38561141a488c71a4a0da43e1e9e799866706d616fc0608fe5030a38e423980c11c721e9c709827b059e093c388876108c213bc8a147a784b2283416186450c7e13bc32387a69e673cd42b08f329f3b0b3c506c2591f3a28347c549ff8ec61cdc4ff4f3586d63f940c28f339e6a488c71b4c7d9ee231f47a74c638022002c7248c6304ce07248134c7d820a11641b58c7d21120614799841b15a93cce71e92db1d1131f6799841b040249ec2398c7ca4f71164082841d25561d8c167927aa557106c23084ef07bd49ee389824f04f6348461a800b254531f67578c7d00164b5271cce3900224b8220ec41d15a93a162dc927a9a3b3a149258d1ca22709f488951578d36455a552c4951549461e7bd8f79071a461c0d2504ba09603aa944c27b035207841274a2781de289a8b4c49704fe17f41ba92e51a9e2e24388873d22d203467dc811501a13ffe1cf803d0e75) (q (ReplayFast.packedGroup 6 0x1184951876294c70d6c1b0817f0302061c5318fed0171075e0eb8b4c9c8b0d6c1a984f9002a391416b4f3182c21b8c3ef81569d5f060c0be836306a64a4c03d4aa79d4a2a9c709c17d02fe06047094ea586b60d4c00a82d702fa05fc09546ab82fe060423e80b880df01bc35581a483af060c0be818101b60374014826b091607240eb47cd88e61f32748cf8b00124512745c4d71d0b0aac30a879f8f3e1efa740c487070d39ee2c78216960b2b141d38b049cbb15ac3c84ba582560b5a553cba502fe060405c8a6308de09440be818101b60374135848b20d5299e504817d02fe0d6c1a99204949b299c55380c51499299e06380c314cd2eae24b849f1755075e1b0818306c606040d581d724fa42525b8c27b16e12ed61ad8353176939160be817f06b60d4c51e92049c87073c2c24e3f841a1b9a709c0dd08ca02e25dac2d7259529ce2df8a7295b32b8c56c8add059e047a5aac20d0349068e5aa81a3156d2ec62a5817f0302298c05c826709112d561ad836303f52cee27782c300292cde16b80149643120c1ae47b789c61eda589c561204e48340cf4b078c6245e4573c4e308d1277e26f84e508d1065e12080ac832b06540cb85ea93270cb406f816a932314ac33b82311ff9263e06f816c90df1834338483d8c6e19c2412c6371351203e14c824904b51f962938fc70faa194235bc4d3003615bc35b808c8e03142c065c0cb0e55150e3aa840a875b0e2c1d643498716103219fc239239505ce2a18349067e14e48d485a281971dec27b409d819602740ba8177107620f400240cb8e0205dc0bc809d101a203c002409d81960cb404e830102e60ab416f87e5131a08f4709886f13211f9643780cb060205e40bd8e13065a05cc15682df162628dc4c7409d90de0274065832d15ce20943f28d0502c60a3a3f2c82510de05e40bd82fb0fca277c4378993019520964ef886f02f22c1c1ac82fb10492c1e0658ae713be21bc04e832d02f205cc58382df1026206411b8b13846a00a2573c9df10de0274065835f055e41445738b078242463a573c029132701c44c8c1791039263e4c8898f03b2264a4efc86f013a032c1968173060a28dc1af89df03f121be0658701865a1faa0dec1bd0e021f0204ec0cb065a02743f5c2b101a60a3a04ec17902f6027404887e4813b032c3f58e1300a202740bc8825a396207640988199032001440b81d91035206640c81d91039204e411882500091fae0bc817b0fcb1f943f1800486eb0c140fc40cb82ea05e440980cb0fd6050c43780b1015e03fc1ba844f0a9d26ee11d81f8936f0c8c147498d86562ec2441c44f07f121f611e81f890df05d443487eb10cb0c1402890ae8197032c43280910fd5219643282b1029603c41a6828e86eb07a40ba8021004606641c0837510de21e41b8887b10fa001243cc88311020012437c87710f20012432c17502f2204a1bacae703e22cea065c9b7131a1fac01080af033202c4078802302ea09ac43489bb06ce220c432887910de06245908b13167600f41ba80ca937705d44db898d0fd621a401080af033203c4158800510da218c3ab818906ca2c8459b82cf10e921a64338869000921d64398875000926de4db87eb82f605d43f587e9000926d65aa820d160d26360bc817b02ea26344da89b7860a01440a549b582f605d40bc898d136a2ed44dd81d9136e0cac71ec237042938e617d82d69c6f014485a4e1d80a6052a70ad04f0c312e8e1b88ef8970b19cc3044b4988aa2d2258bcb85162e125c5d14a37860a0b7c11d8a369c2704845dac2fb1fa928de11e8028819743dc06549c78562271a3cac2b120f50fae0d88011073e2ed48ff838d146e1d04288869b034a4624020843907d61d3c3d087949bb32acc1ae4d21863a057a54ec2ad15391eae3d58f791ef6125413e910322a1347689a803d2289344e2ae847f0b7a11a494b8aaf097d34160a580b6995b12547cc49c789be41ea4dcc9b9138d329e2af83c10b09329600481af1f6a0642651c3d90a0d32066f1814f1afd31f66b58e5f093e38da631c4c1097a136c1ca4c6182da01e25d7c2e3175d315622a85b4983717d46b74baf85421c8a5aec07302d52d4e07880dc969309140544b458b7a11aa59ac32b04720b7a584c4d914ed2be6224839493ff27fc1c24aaf8f6e17a2554c587147f16041219014944f0cb41484a0d890a17a2501d29d208528062f280b30bc527fe908838693f70abc0e749f98aaa0ad415c858693eb23bc479838b11ed243e18182688f5b47e41c247a78aaa44ba1f9c3f3070506fe7eb81bf092e3e8c34d8713251106fe0888011001e06fc71a836b14923cd400241bf8222004471b81bf0222003c008800b195a30645a28dd902862d7407f924f01711d7613390648e774a741ff46ffa156057a088c27b03ca044237dc3a1035e4252344c31913f517f629690a28bab149c4fc439382f60e4a101c67d04050f5633e83d48b1319dc4fa455186d63f9220ec67920f10efe2ae8e84859710cc2d242c7856e09a20f0c29311a5044e106803b219d033e06787ad0495044691381e1219d02ee0df80bb092e0444089839f222a353c972873d0e223ee488d827b1d1904460df80bb022203447ff8e8a822702ec08981bf02223a2a0dfcfd7017600f40df839f222a1cec39e874100221c3c34d92891c31) (ReplayFast.packedGroup 6 0x47dc09e4a77809e332a51cc327204128de0c2924f1472137426d84df095e12b446588bd102e0a4c45c8a3704e600ac1208a6783a2293e15a90bc9473155492792950aae0614462839709ce0ef427488cb03a6205c44980bd149e2ee430688b9147217d4063856b1b422ff494d8d6e949f0e5c274881709ce232c15583bd2076493c46184c30a8e06141568a3b0182037419682910bde293c3f7801701da1b143df92b1137e23342e2890e949f01cc0b78a4996ce029a51dc55705260a3c1978608947313a440b84e7119623142ab8bb90c1a22e42fa80c71b8528de0c281d3112615bc00e8a35985631bc13e8c3c9467159c0c2809d15962ccc0d98ac694130aa42b58616940708c404649ff88fa1cba4fed29f008527760b180dc93ab04ac17d82d8937b3d2c12c8e40934f31b460a8259187926962df90c49343110c1e08382933f0e0c221867e932b141c236476980e611245ae816f231a0d341a78351065a0c9c0559069089202ac3b48449015603c4060842506d6001455b837d017202f471b854f04d209cc26e85c503a226362b38819903224ce409879112552066499881903b21e44465493390361e4447247d78a920f743d6c05301711da607884af00860ee457c8a7c8e5f005423446cb9f5e0692355c44508a24a3a2adc9311266156a341ca410085005600a89fe8d0300544c6467f802a1eb22a6c0151641152e00a8b348a9300545844481802a280a22ec01514ed0df600a91f886c7005454e4361802a2c4a1aec015146d0d6e00a920886ab00545194353802a2a5216fc01514910b6e00a848083eb00540fa4273802a497a0ebc0152421068e00a920c830700541aa4181802a1cba0bfc0150d0505f600a86808233005433f40d1802a410a025c0150a91010e00a835c806b0b7c00ac01508ba2e6a00ac03500962cbc00a854b03ae034425f8b9b0232485457e803502fe060c8488043034605f40c08bab24d2432a0c0c0d1170d046600a854b03ae034425f8b9b006a05fc0c1909100860b6c1b0811915fa068c95187630d562e0c24c835282332bf40a7803502fe060c84881a3093e046483f92a904e605f40c189a7030226f41ad83630fae07fc51d436195fa0b6c01a801501a2068c5c686ab17562b149544353a1ea480a16dcafd006a05fc0c18b9b2122010c00a854b03ae034425f81a316022c4424f868b0d2241fc7bd8f9b07364854581845f08de2bf424f8183030200ac5334043807a010a068c35b06a62cdc01a854d01a2075c2a5801509f212f4529927f006a05fc0c1909106b60d8c0ff8af516622d644cf8b0c81a30d6c1a986cb05b5012e3558a08802b00d4355876903ae0d841a9828f03462bf4504804b002a2cc45d48b5901a22db2025c1d706c20d6c1b18353135e2e0493f837c802b1da400a927f17150056586803502fe060c3b49091132a0d6c1a982d7002a499c27781a306c607fc598899f169a2d44167804a933f0d8c1a9821715fa060c0be817f029e08344d089d5008a28d24cac35b06a60b5c00a84ef03462b5a3b4cbb50d971aac01a454d8d56140a0d1c03502fe060c57581a3030a3f445cd41a3830200d40c181a3001a0024561876906a60d841ad8363006a1aac5778afd156605f42a5818113fa3f4457641a3806a0d840c1835b06c60d4c0c08ae1000e2b243b481a31565106e2379242834700d43558b4115fa05f41b0854b03020d4c4fe8fd1167d047e1068694806b00d40d1854b0a9a37641ff4043806e2b7201ac03500862c145744043976e106c8f8835b06a6010c2778b3680872bf401a8bb7083647c459286cb15fe053c0eb836102fa0d4c5af811f169e0a3c13d8043149d047e01a86cb176e106c8f88b25059e047a365c03508362edc57e927f25020f748fa8b73080213bc9038b7a82332bf434886cb0231106e01a8b7682370964878403597362edc7228035001e00445828bb115bd00d657e835b06c62e6c4ca803f006a106c0a7811b03f22ec47228bb688372edc5cd91f1165d00d64ca8bb7173647c457e836106b60d8c1a9803515ee49fc1ee803723ea2c9c27789d3165500d65db8b9b030605f41b1835323ea00d45819245252100d65cd83db006a49fc20d8b0c806b2e6c57e8035092e2c049228b8a806b2e6c1ee84ef132a00d47d64995960a2bca08dc995133d04660a781191676046a4cac18302fa05fc4ca89dd008a26924cac18302fa05fc02780491329274e24b8fac933f060c0be817f1472274c023899e8237053c08d868e932f1004865404b82fe060400186970ec61c4423092630499010e0c1817f0096010c4cb4ad783ae2b6456b4b05830605fc02d4afd83ae2c6222ec17d02fe11740954aeba1222e6a571d0ab02b12b3e2df860c823f075c5928aff023e2c52562cb7116b52ace575800d16792a9e245907e8df31be40d446958d2a0692381c1f1035e1c0c0f341d783ae3a92533cac5071e43ac1cd8b051fde2bfa531c0110321075e55381d716c6117627d84ff14cd075e0eb818302fe2acc0d1805a83af2a9c5918e1316ca13bc0be818115c6075c5af90930ec64a1c23141d7954e2b8c5918e1316ca13bc0c1817d02fe06040eb8b610ed22b3c00392a10ec602e406e846f08b9075e5538ae314c62ce457e800703ae2b3a57ecaa716462d945da817f030202e4757846f15fa))) (q (ReplayFast.packedGroup 6 0x2da7ecc01b104d388e15f80e70d1220ac3f1843507ae20a415e88150572207c15988211f02187c314862b0aae15540c2818920f617ac7ec8395104e006c8128e22a0f70afc15c8fac87af0afc15e88150572207c15988210b8a0f5c7d6c5d701790f5e3f1822d02f6061414b835706be20dc33c82ef0a2e075440b81f9007e19443e787d30d3e4394045831700c640ac40d41d587c206140f481890092017465540e78d12187c3158185057a0acc1ab835f03aa039c44d87ed07ae07e4449817d114601246598cb704fa33621ebc2bd01ce1a240ea862b07ae05f445143d7830a0d5c1af83e11f59039e07381d50d1218a4315818505720d5c1af801707ae05f47d6c1fb00b90f5e3f9818503f21fbc0c481851c9e06cc70c40e783aa1a247c0861f0c5218ac0c282bd05720acc15f829706ae0d7c05e80b708fe121c2eb83d707a2112c94f8c6307b6030406d81fb01ce017435e8d05255e1de408290651f5941e657e88bea0d7244447c8249124941960c28e8d18b206c46094fad916205444554add830a3eb20eac55503aa2b72827c0190fd93ffe61b839f187130460d88c23073e3092556cc11155a303a7d6cfff18192b763448f810c3e18a431582bd05720acc15f829706ae0d7c02180bd08fe0e542e28185085a12e406f81fb15b93ad600b801d0ff12b761ca8add1f5a23bc4fa8eb49f5b0e540c28ed7120a22f449c87f90312031c00b8be69daf135400e80ef0d7e3fcc75a8faf03120bac12e4eb5803a06146088c25036227ba56ec39515b91a267c0861f0c5218ac0c282bd05720acc15f835706be0d3c05e80b708fe121c2eb92dd072a3b5c0218455089e12e406f81fb0d122b7644c889f1f6a3eb47cc4689872a06140fd8eb5209e1a2448289131f7e2b72827c39511de27d400e8c508d130e542ab904f0c860b5c84381210d11413e1ed83950a06421c0918689814a3e6c52680631f5a22f44a0887705d6089c33c86889daf02dc410881f102a0e5441390471dae0924056881302860b5a823ce231d663ffa76bc455106615b47b58ed704fa3a62821c4d109aa24da75ac2d91d6a23ac44c88ef003a3ff47ff8c35036209f46374eb5a042226c44f889d04923acc61b8c39073e30f2759ceb5074e0ea47594e23830a303471183a71c5140860c290211176240c48d8189003a3034812cc1d04fa302a810c18520423efc00e8249117a062466f50219ffa062445c82491fff30840d88c3c9ffb061460f447b8aaa11ea7f6c1071aad3f6e44a818911693efe44d801d12093ed644d80c711513ebe460838b11893eb60c28faf071622947d688c09f5f061445488c51f5b00740c48be6949b13047cd8f9914993e6e7cd890d018622127cec0db072a15541c18821104e20a4416882f105620441b8838b019236627cdc0c5018e21c27cccd991b4e0ea45f74a4d89820614526889f127235e46b281af17dd3e264268855071621427c0c62b057a0afc7c04f8380ea40aa7c0c02f00523cd622980429af335d46c184951af13cce40a81a110353abe45c8051108d3a9606d84c09c8b0b242978e4497630abc5d84e5b8486061426f82bb0086169c0e84e45859e31b6636815c9c6f19f411787229c2b14a429789769c27130c27284eb121624546ecc5cb054a18526ebc323230532ee24b8f6099430b7419289d4993328142c94c6da50a3f1a5cdc557173529462ab8a50983703d40214bb7872e12bc1ad4bb585622ec6197829097571364255918b02d92ea6486838b12092e6e27084db08d12e361488b8b855a02f25c3c395170710540214a7581ba038c5c082b101020a4453a8d50970303748c280e296f706146b781e903e2017464b4b77835e002434a4b73830a004c00c801711de22645b8c57f03a52db60c2857d03a52d9621d85170116193c3e486ae96c7156402d80b10286119a5b0c18503a6008415d80f903a2010c11d844300b92d7e1f883db16bb112402d4b5b930e25ac2e588fe96b32494084887496a31554225844d0b012d3e07f80b8947f06140e9855509d20aec51f4b4d81be06144b48963105a242c0638c1a968306141e88b3d1682303c608839f167d2d060c28b3d036638441d48b3f927e15ac49e4b3d915a22bc2b4889e967700ac0c28835104e20542b78c1500361f8a59cc23b20292cde4ae838b127d264e4c9816e966b0bf416c4b3393520cd425a816c9663162c3394b2b830a08ec5954b2f830a2cae17c81f8937b26f47654b278576017c02d823b00424052592c2a301dd13ce27987ce8eff0a943bf85c91c292c8e1838b21830a08fc0fd4b19830a0be4564805b047a07ea58ac05b03f9102e217840a962708cc10b4b1184b223b2586c02703a52c2645886a1107d2c1610681af1129299653289d096070e2c1d54b0199760b3c6504aeb830a2bac64c4aff859e32da57ec18519b607c472d4af980be332a57bca9d19ad2bd6083807e95e72bac6eb4aef925a24ac2e3892095db214c1b8884e95d707c464d4ae9808a011c45f4ae1916220244c18555128200b42c28adf80362b762b68c6895b320fc3f3885b0aaa0e6c00d856d005a161461587950342211a56bc185047e2b02564c18503f91a7628e845b098a1a743c04ac7847e07e2562c01301d92b0e28f842f0e012ade0c2805b257e017a559cccb153b06140f88e40952b) (q (ReplayFast.packedGroup 6 0x415648991af0fe931de2d38596986330c46104bfb81ce06141438bfb134e2b7461881b118be164c22683db182530c6618825918152fee073818518be18962d38592850f039c0c282bd05720acc15f8899050e18945fd862d18ee415483f908704e6317e60c8c5f188141565fd804298ef2fec31282bd01ce1554534804297f70a1c15c82bd1132039c15982bf09ba139c0178bfa94d3151c22284470b0a18b2312c287057a0afc40a8185052e0d5c1af862514d2010c2248445088e110c21680290fda227c456825d09aa08c482a4a698c4a0af415f8a6918ee3cd40174c7794d21894311828705720af444c80e705660afc5fd85ff008606144d3855508aa113c229859307060e5444f8aad1ffe317e12c8c7694d30af43128623050e0ae444c80e70aaa061415982bf06be0d3c01489a717f617fc5348043089a11441ed8383072a227c5568fff04b2317a827c7ed0052229440a889b01b6218c03d80c300ce2f225fdc815030a037c7da8be797ce2fac12c8bfa850f0af415f881502f20ae444c82b31136039c14b835706be0d3c6cf904b0c52229482785ef0c464224229844b08a21fb445188ad046219f453485ff11523ed4265908f113a092418782e3050d423e16b82d90c76041456188aa94d31fb445281850b26085c44a807d00d229a46855089902a18a445281791136155c2aa8395113e135400c87ed08aa113c45688a3070619f47598249113a0b5c16c8105158622ac31d812709fa183c06d84baa09f0af415f8815209618a46cf82b911320acc44d80e70aaa0d7c1a7862d210e085c8448585113e11548275089912a2294229844b0fda01f41ed80691d9a346c13e8d50a10f41fc2b3881502f2226c1ab834f2272169c2cb84bf115a1e9c81580db0cfa114c0b187ed05ae08c4829889d0f3a1b5283fc567114a10b440a889b030a0d3c06f88a91f6a14940da85f7116619d42d38597115a1e9c815845300c61fb482991470f2d412e6cf8042a04309f47c0cd89092a36326cfc2b90f6d0f5e1d083a71b3d06d66cb8d6f04b23742073c2bd057e18ac07381b5102a0f5c02186298892111430fc7ed0a6f006444f43d7857a0afc0da881501ce18ac021842d08920f5c22284d5113d0f5e0da82bd0fda0afc40a80e71f02061414b835706be111c22188ad0462415412ec8a30fda01744498049178906d60da865f01ce3e0430f86290c5617142ab8185057a0ae415982bf052e0d5c1af834f0a6e010c2168449088a111c22183d71d6a09748258e6901b602f405b85d708fe12e40fd835b00ba05bc95781210c7a408283bceb5030a1fd44828913045a13542b68c15031222e482ad20b20a9412e56e80c1204a12fc4828913071215b44f7425d8892111475a8add0aaa110c1c18447253e037c29c8e6904aa3e6c0b88077204a2434265825ca04b09fc13d8c329daf032466f4e69830a39a45fa4cdf830a337c51a8e6997ce06c45f44cdf830a1a244cd8d61159b06dc6bd499b835e337a29bc8eb103e010c2248445088e3ad4477899b11f506d60738f810c3e18a431582bd05720acc15f8297069e06d40218449088a111c1eb85371d6a23bc47d899b11d514de1a78297057e0acc15c82bd0c5618a430f8f8101ce06d42248445088e0f5c75a8537170e19d44a189851232266e2b68a348a6f18a47c0834f052e0afc15982b9057a18ac30f80e7036a112422283d71d6a2b742aa8443070614e412a8537128624646088a348a73061460e8c0b155a09f448243d781ce110c224842d057e0f5c41445378c3e039c8ca8555088a110c1c1844708923e0431485c505660a5c12e80e7088a187c31584cb09aa410c49c847f0971097675a80ef0d7e1b0c7f9879d04ba14dc4828f77122514de75a8a35182206c43fc88d7159a0c5c4cd41b58aaa061444d8815113222cc0bc80d1232a19d42248445082a111c22188950fda227c4568383062e088c26a8019155a19f451a8fff04aa41da073cf810c3e18a42e285570aaa0af415c82b3057e0a5c1a780e70a6214cc0da85371132229429585250a3e22cc45488ab0ce2216431a889d0bd622c417190fb0ca2030482545378c56039c02185390a6e14c430f85c50aae155415c82b3052e0d3c73488eb11e614ac292851f120223dc47c867110b218d447685eb11fe0c3c17484650ca212e43e9839521ca114c11687f29cd30d3c14b82bf05660ae415e85c50c52187c7c080e7036a18ac0218357204a3b5c2958e689daf2b744848249123e02dc16b812502422564291887e9cd318a47c082b3057a187c073862b00860d3c14b82bf057217140da902515ba14d4299818506ae0d7c28f8ed708a6112c73483db045a4154077803f0d8607e434f808d00c601a48158fdb18253b5e07385251dad41ee23285ea9daf18ac0738395069e0a5c15f82b305720af42e286290c3e3e040da8535030a0d5c1af80bd08fe12e40fd8ed7127140960c2801d002e1a24711852b0a3e39a42298fbf128624ec1248859123539a63fa880b1006092442c87f69c4724d422987fc99bf06cc13e8e548d13337c0d781b71cd106d629c85370a620614410881f102a20ac295851f107220c433888590c6a204c41b8249061e0b8c56e865119be1f4c0da90e481cf061415c82bf06ae0d7c34480e70fc620ac21a83d71052388c40b81f900ae) (ReplayFast.packedGroup 6 0x3f12942c10902794a06114851b02a949fe19281a2a423008c908436385ee0d8a804c679085e402293ec63520190f1e22180428403157c51483c7040213644d08042819f3ee438780cea4f7138c9775127869a0d6410a462b8b7618ac2429126a4e30d9c0028555249e0e12530c07514c1064e12c800d03e2064a814c2352052073a937c2ad05220d34134526b84820292934c667251e48a42d58f86a4cf1dcc3ed515381ce0a2c3064df187060e14221854c980b30141cf9152980b30146f84f8581e241221bcd0eb1f0a0de237dc27d0df5498e1e4802aa09300bc014845307992afe55f80bc94c706c413e904914c5497e09590a9025d492e1ac835f04d141861d081af20c1473e25791cea4870ea40db9060a48311fc8c5523da32202e2918c54908d548be26f80b8a447026403d521fa53e0342908c2372481483619a816ca1f3149c87c49c18a4e2702905c78f062614a406286bd20de0572904c0d302e1481e12182af0069481618480be82ab42840228154a2f719e4189917aa407041c09e51ff887e2ae21a4c43106911ace0bc85150d6547e603989a2837b15ac0de8a08944b3ddc00d856d144947de297806b2515459615d81ce8bf30b2c035831d0bf13ef62199164881b10cc1658fbd081904fe28d82f5027d47d618c852d02c147b600c829d09aa03b28e9c3330ce1287650e9272a38f136c02151c38646068a8d8d053211a280a8d0c2bd006946262de91c6887319dc21c9000a30b05dc28d91b1136140162668371200945f62bc8ff09fdf0c2470e43c5878a3fba8b4c2a50c3145262eb8632a28b0f6c2815131846215a47e0512f808e3f1288ec7df0cc5446e3108042a22b0d642d951038626057a50eca1d0dc143e62f88fc6a1ef175c31750f59f0e0f1c1ff4c3186ae30c255cc065143f088c0464a199572287c50b85091431287e2858511143d2ae628a85190a1e2ae2878c0c3053a03b26ecc4cf1bb1433e0ba843500ce42d2862c45b0a3a4af285ac52d20e542ce083852913e142be15f84eb0de50eae4f28743075542a6193817094f7034c0b64a31867a0ce49374a2da1c20c1402d406185f601824e2c4eb057e18ba4e0c5f71f8d26ce4d98a2d138a03244e04a2d8186031453d49b3946226cc0638a2ca14710e42d043498a4a0d22849c5ff221d20f6194883c940711045014e359c6a42460f88cc6a11f42ac8434d9f9b3e1afa845c4df008540662219018a10f03140765077887e0a8c8e2438187c20dc41c08cbe9b3f1f248454c3186b20c0c183819f039d2f9e17b83250069065e224819694d3002c0078bbc937317dc46f4277830a09dc7238c3113722fa213bc185104223ac7cd8be681cf09dc07382b389ce0a1e222804281cf0ae415980e711d60afc4108277050e155415e829706ae0d7c01787b7008610b422484470b0a41da073c277050e039c2aa82bd05720acc15f8d9f008610b42248445088e110c53487310b0a0e0c7ec90870fe623ec847856d11dd423e1168c2b17f60684468508795ba0614618827b017a39a424484b501bd3f6675a8fd90fc53db68128adc9db3421c0d88f6d04b23b62843cea704b239b2838c4e7008541ae3db80429c8f391c8988bfca09708bc11388c89e670f7c8358ecc9c8f40941428c429c4b24240d088da986f3ccc410427784ee412a5b9c2e305de24b2311c58d042d17e6838816084ef0a1c15c82bf04ee188c40f8b73003a1fcc22988ee84ef0afc15e8731050e155415c85f91c4a23bc13b8455089e23ec2c283db0ada316213bc2bf05720af439885f9103e389447784d511e60acc4758547085a0a1c073829706be0d3c3f98c37045a40ac10b806320fe02343168add0d5a1ac435a85ef1ff21b043d080ed1eee09dc47d8fc90b1a2402712c2bf05720af439885f9103e0acc4758547085a0a1c073835f069e114c22887f311f608b461b821717f6164c2b3862d0bfe037c47b80c71cd130de3f988f311a201f40d08069179d2fee815806323a51cc60148453005d188e1438185057a0acc15f8bfb0e6230dc22583db210e188c84481af1c8e09f4712508987b63a32843c453057e0acc15e828717f6151c073818506ae0d3c31686890d56092416c87f7002e204a61bc731057e0acc15e828717f6151c073818506ae0d3c83f862d0d12092461b507f8aaa169c2c24c37986e007475a891b08aa4a3c16c4c37904e204c00d82d90fc611549474731857e0acc15e828717f606141af834f042e1cc461b8ca69d23206c00b87f0994f3a6c0db8e1a986f0afc15e828706be0d3c10b82b317f61cc40738185186e114c225807d07b63b3468a824900763a9c7488e1a986f15542c28455089a3ad403e83db1056206c3f18c0d80d234525fdc8211f7e005c22987f48e633ccc0d0801d002e235c22987f08bf3039c0c28c5f057e0acc2fc818501ce30c415c80bd0a8e0a1c2ab87310c5a269c307866703623ff2398c54701ce0af415982bf069e188c31285a718ee19c43d38ca72056114c244807b22de263a2fcc18501ce0ae415f80bd08de151c14382bd069e18442458bfb0cbe17fc83f862d0cea310c60685a7031a1e9c65385f907361cc461b507f85720afc2a380e705660d5c1a785ff0c5a19d42b391390b4e31dc25f87a72056036c0b1845300c60b5c682803f20aa092449491af0fed))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2a576c667135a17bc10e8abb1f9626cc11a8a18957716ac9814a1990f625244a9891d114623c40ba85291509101e2f78203072e15541c385bb08d2171478284070cd218042f485e3055a49f431b828f01ba2d4c07a80af008628642168abb126e1fe449c893f127605ec33d869c957704c46028aed08e32d640878107110d101e1cb85d918a611c44b18881128e25b429492dd13661f742d784470eaa101c4aa447186e21334238887b12921fec4a981751575314e7ad839f1e4126ce1b889630ffe22044b3896d0a524b743ee876b8f3a0b322ecc931126e1fe443b8939128614440bd843b0a52131497f4203872e16ec23480e3040626bc307860d0cd21874021876b0bb2241443b8939019237123b5c0e701c6061497a8447005a42bc7ce45d9885a039c2aa8387030a115c3b685d903fa2c4c02d8079060a10ac01a91f1047600b46268c532536319a2ecc0e70aaa0e1c0c285bb00ba17643b5802b005a02bc0e885eb06b218d431b813102951dae0c2876a8edb061400981d3215e3f6431488148ed7074c55692e504b917660738185017242bc2ec802d043a07422ecc05d01ce061485780bf005a176413281d1142e08d403c842b23e20b5c3b587ef0ffe1fec3f3804f07011dae2f6876b108227cc421885f107601240328b648ed7055457488bb10ce041c64e45ed92a222fc940884e840715540c285c51366074c009802b05764bc497a81d10bd2087411d80af040617b44a388bf0ff6213c21f851502a917b621b85ed11861ffc429851902a917b621b83710a22133423b876d0ed641742f683af268e023c574804910814d1e4028569100d3b5e33e867b1301080e49b87f910ee213449c893d0a2a14a426282029367038c1cb8555030a00b44d992f10bd20adc05786f3156e130c0fe8fc5268e4c4c48288771dae24e2989c555070e4cbc5768519086e0dc446193130ffd4d1e071887b12923b5c483532f830a38b499781b7035e39d2997c185267e31227e2c89f1146229c43187ed115222bc41f8893086e14a433d8fc4936700b40718555070e4cbc44f88a3114e1fb44d9881506e200645f6532f81c64cba7cec02d01c63e7430f8f9b26594d1633181570a4e22129a1c333064a18fa9a0c66b0b314cfe6088aaca67b0c9c093816ea677019c8fa533980d246c468d8267035e342a206c38b081926760ba817b13394cde191829083070c940c15335866a0202999cbcf17b606c45e653318f924c32997cfd9265a3db47cd8820a65b3f64734531584624c52995c85b1f1221342b68f26a65301946a35327899a1622992c5090d394c8e0a6848b1f360324410485190c2210c8fb8850a643223c350883aa63f151c1fc528b8a5e4a2a98ec677263714bc80253198cf210dc28b872b262f1f24324530d82f6131c986531585360684512531380360552921c4e70799430e7168c1118553e2e24c82851219308e5fe8d6f1b8636840059242950f17dc5438664944714542898a22981f00746078c490362308a6adcd5f0cce356a3cfc6bb09ae1e7a2e7c2cf04b2173c7c54f8d8c0248b25c4c2b3072d2b3e1c38383088a153239cc2350656085a353c61b24ca2b3c334828e8323050c02c401f801206cc1d384971712425439c828104de1a9c7c68785003e430c0c885730452417c17592b2a3330d9c8cc8df0972b01ec5ca807ca6231f6c3b984a487cf14441f346658bee1992551ca8d15260b945514a8d85e60bbc1748a8ca61f087c8a6530d887e1caa69cc38b00ce34e2203c38b0862101a6cfc38b1f312c966cf8b248fab1f543274abb887e286a1f3c43707cd28862e686a09437149c97f4a179442285c28985151435285e5108a170a362aea510c5110a2e146451043e786e20f9a985c2d30c7d4c26038918ca60f05ec3c45303a606010a982c5d709114c0e3db85d9227d4c069728e2ca5ff19dc800506b830a41ac97ec30305714bee0ba9004a5f32404479886d23ee234297bcfdb0312219c46788c123ef0c748fb504f831238b230fc0e50c3e413a97ac24303a145de91485ae9c5b303c55683a9074238ca545c22704422a2a592c4d116493846110801722ed303e6078e2d03663842979c3710a2218125decbbd178606c45df514d8cee45324e1c4cd09aa270a52bc5d714ad4bc627582bf0c61401621b851120091d3628884cd0f061d341f646a58d4a1ab2977c39f17d94b969338ca7185d499e0d781b118d5199618d8664950f499c2514a858cee0c548d38bae95072a0c2858511150d2a0e542850915052dfe1b88b7ea5c700740774b7f8a4e19dc18d85f716fe4002801c67720054b8631c865a85730ae42ec8268a5bb0c847e34a6594ca04fa96dc2b307b52a062a384ba8c5b159c30981b10c5a074c54052d3873e227a968c60b259b0ca4339507b828602da0aac22902a916f62de863920f54b2e222845300f54b1e2dc861b0c1a12c402152c388260f6a2e1c5c313fd4afe07880da876b0ed44cf8394a5630e5c94f8bb9008529862248a60a55704dc954c45500851ae634586b901990cfe947833f0b314a962538042a547186c244529b873e4a566028c3d01762fd25eccbd917922f4405d8bcaa5270e7c8a8406d8a8e1092019c033010a01b434549e385c609244f1871f05a14a2611382eb06954a1e14e80c701d53f1628a804505e2) (q (ReplayFast.packedGroup 6 0x224441d886d062a149c1848fc7006a3fe40b98863047608d443381d910d505ce10e8677062a2ebc0bd8a3302e61fa4122888a8a6b06145b842b98aae183c80680e7051e037406081930c72061497e85ef026605dc15c85350cee2d64293898b16fa21d418a8fc71ff21c8405f4b7d8bde0c8496e81070fbe247c37191f702c22354031833f04311c8627580e70bae452405987210af221b4431888b045e2eba4c5c5ef01822d6429382b92076286443a82e7062a3f1c3ec8fc316a604f428c851510f6407c44045358bde064c31c85570c1e4034073828f01820ae406e84eb0a6a224229dc53b24f114d631c892f020e0c4c17385570c1e4034073828f018225dc294817d12a6146493c42b9857225dc448892f12c2250c2948313020e0e2c263815d094a1dcc36f42b985722d6429a891b131621da5acc8851246262e0838a188a6b131c29a887510fe0c541c593111f8d14d62638a1925ba041c3ed891f0ee60e2c2524193a01a039c2ab860f0bde18fc31e8323051e030406e84eb03260f1c4c587d502fa0ae45ac8535128225d4447895f098e0e2c98892dc96b320ec42a82b91f12213496e84c726211f560928e38857314c415c45359316155c806860f01ce18fc191828f01ba13ac0c983c70bde146c0be87d5057314d4293852b057224e23ead00d0aae18fc307832301ce0a3c06e84eb03260f1c0be851b05ea05dc4c58677018217bc57087d525b92b86442887f0e5221da4c5c5570c7a403430780e70c7e0c8c14780dd09d6064c1e380c10bde25dc448898b12c214a40ba867916b20b5c17d8ae08e53131c1c584310e512d6633c83c712c20494570c17d008621844a1842d0a36131c1c58729a5821ca2568c87b12a6286670a832118d913e650c88d8874b0614456893d1192413c47d4365889200b215cc95710fe258426385888327403407385570c7e18f4307832315da0a3c06e84eb018217bc0c982b906ca13e427e804305ae4a7c1ac82f7231218cc5a990151562085c1ce8079143210ac1d28d4c9563169c6294a19912a234445a81d50fe119263f8806711b50e961d2806500d221fa1d2c7e9101647dc711439d810611242298e2310ee250c8fb88d686cb40342ab863f0c1e0c8c073828f0c7a064c06e84eb073a0d942e29265074a0b5c1ac8c530b6e111c22a807b067d0e962aa8105024a010c355929f070619221b2c0e70aae18fc31e84eb0c660e941b28359193926ce0c28ab0874b039c3198555091226cc1c1439d8aaa403407385570c7e183c191828f01ba13ac1ce8383070e0e9431989b3878215321d2c5551d010e7680685570c7e183c19180e7051e030431e8aed03260ae406e84eb073a171493283a505ae04140928043253e19265a983d112821a8442643a585f6017c5a98ad107a222f4426804f19a90e7680685570c7e183c19180e7051e18f406e84eb09120d9417b82fb017d0d96073818504d2371215cc0e70aae15540c2855b10f622fc4a88e1505e62df42e28721156228620c9d00d0aae183c073863f06460a3c060863d0bde19240c985c524ca0e9415c887b1c2a2df215cc5c515da0ae416b8105024a017c55d839d15c2219c44789d910750ae62e2839b072e15541c1818506b20bec0e8805f15760e745708b532602218a0c9c64907360e5c2aa8383201a039c2ab863f0c7a183c191828f01ba13ac06085ef030a18cc0c9848909fa010c5a980b305ae0d6410b90150b0a111c97c8c5f1e0a0e847964193a01a155c30780e70c7e0c8c14780dd09d618cc324855507360e0c31e8aed04d617bc2348b590b0a3bfc1b2901500be285c01081931366253421e82b88327061475b8e2f1e16064c6604eff830a0d649258dc585ae049405f4b5996b216b40214b5982fe448c8a246498736403407385570c7e183c191828f01ba13ac6e28b590c9137161cd900d01ce155c31f860f06460a3c06e84eb074a18cc5accb59193b314c2d3804298cf1334263896298a73f2c9478215180b10640214b598aaa16a42c282351f950e9680680e70aae18fc3078323051e037406085ef24ca0e92576c1f7024a2c621d2c5c507360e5c2aa83830aae18fc5768e1516fa2d6477583a51dfd2df64a989510642055c3ec87df0f921b8c4e8815d109e041471c4b5995c2144428b8abb016225aa576c55507360e0c4478885112221ec263852716fa4c62324d00d0aae183c073863f06460a3c06e84eb0c6617141cd83970bde0614324803503a20d941b182e105f2017c50c8abb073a2b84433883b1c6a013c1cf8cce95c310dc0ba8e150b124c644c5439d87360e5c0c2839d098e38d44624abb8a2e146442f4a1990f6254c45188f1117e05d470a83210542089c8a64649a01a155c30780e70c7e0c8c14780dd09d618cc2e2863d06b20b5c0828125008610b42d58fcb163208dc11a86490ff6228c00d85ec8c930e6c57093210d4238543f388550a2e19e499886488bb3006c3f742b9928e21ec9938952840717bc20386670bb226b40738203072e15541c381850ca60ae45ac8abb1f9608d40168a190c722bb499789b3128e21ec3fd89531296133421f85090b112bb645188a7133a2a0c45488b3086e301250cc9ad15763f2c11a821d0cce17bc2aa838715da28649978437114e267445488b30a2230162668a1a96b3199c01a832b22da) (ReplayFast.packedGroup 6 0x17c487c87d90fb61f7c7e187670f721b046ec886d02e6037440882931f360aac07541738606061415b80af04d220ec2e2817705ce14543c4908508ee10b401f83e306de0ffc43d4141912218e443a8885010e061407381730bee05044384173830a4bf4436863910ea155c2378469110a021c0b980e310e209246cb8ed51f36125c4088ec503274bc451490ae82e718e443a818501ce021c0a0c29305222e041a6835110d607ec0ec8866810f155c0c285ef0c1e4034073819325fa021c0b988851122149c33b81411102131427a863910ea0c547e387df0f6e0f1c021887b085a112428893070fd113d626288910a4e155c322888705fa0c8c16b850908b60a3c08284f501824aec3be414182e622444428527010e064c80680e70aae183c2f781410c8a0bf419182d7051e04ac203c0b101b905062718677030a4bf44368639078e21d4021887b062a0b8c22384491f8e222c3f487d90fc208c40bd8fc321ca0504151883b016220420b9c0870326403407385570c1e17bc2ac817306560a3c06080dd09d61d1c20385a50566010c223820312fe25b42338105143125fe06e84eb01ce15548a4858516a608d480a45a58bde155c307900d01ce064c0b9832b051e03742758747080e030432282fd05ae04140958a190b491d1e2168042880f155c307900d01ce05cc195828f018205d40c985ef080e191417e82d70a96041450c897712fe261421cc4c50a1219f486244078aae11bc234900d0c1e039c0b9832b051e037427580c11c2a05d404381930bde18e41e38043088e080c281810514322b444bb892f130a144426283130cfa46f2101c411082608620b9c087201a064c07385570c1e15540b9834d0ca60a3c06e84eb13320acc02184470b0a03c461841739c2a064c80680e70aae183c2f781730c720c8c16b828f020a04ac06080dd143225fc474831d02ba1b743bd84f70a1216920b9c203201a064c0438afb0bde155c2aa864505660e5c2038043078e111c224838300f210ac90a84ff260a10e40b980870aae010c223842d078e403415980e70c1e17bc3a380c101ba0a3401a823b16c2052c5ab8977125e2614467895312da2184262867d21652d5e50c8b571242041c4294b5796061624587c4c51617319c49c4b038a2a144442744399c2a05d444e88b31152227c45388ad11460c4c263851108711d1e22480e7030a1d5c3b681d103f600b412e4407830a0e7697e87b68407021c0c9900d073a021c80685570c1e039c10180c1051e0acc18681ab03262bec2aa85850e8e151c22184490c6645242034747a0d64032101c0870e8e40340c98afb040601e4224906a95f70e747e54747810e2e2480645a5816225b2101d00d0326021c1ce81ab01ce155421585a508524b6c2a384490b0a00b431991490e8e0c8410147478aaa0e0c4a9894312da1c861b8932e8b4b38540ba8087030a40340c992fd0aae183c2f783d90c8a0c8c16b81050256286448088e9130a0a8418e867d02ba1b8c94488cf081b015c0fe439d888e4c0a0b9c61b0cb9021e0c2900d03264bf407385570c1e17bc043864507be0bf419182d7051e041406080dd09d6010c1ce8599010205cc97c81751c2a28644b088e91d9a0c74035815d20de1b8c20688b30542169459188cf25ee2bec94445a585422584474806b063a16640c28b5904aa342a206c599064600d410e81852386233c1758b0f16e2342a0b9c0810b320c8c14780c1006a0f7c0c28887110a224443f886d0a3a21ac0b98ecd063e218c8e192070482219c44587e905d605ec034899104a6342a1cec6810a9601ec947821882e721fc448842d043a06142cc808110d60c7c7e387dd0d3e1e740b987e900d2023468582b9835e346a0b9c245073a3ddc4454087830a40340c992fd0aae183c2f7863902e60c341a68351051a0cac2cc8081010e21d4442889110fe21b443585271f8e1f743ce82b910c608845428b0b041a2d5a15cc0e7030a07442b3857b0596222a043c59901ce061470a8087202a074400985670afe15ec15c92dd0fb61f743ef87430f3a1b8c20688db126a256c21e85a4881b103446f88d7098e10c41d6440d8e420b2c49442b99c2a25dc4b088e912862614035840c810f38540ba8599030a4bf415c8977125e258448088b311d20b8c150822100d62c3c5d790e5069641bc3a386b5220605840828107018a218441c814b215e02c401f801312da021c40580231fde250c5818952857305d40c2867725ba1f7c7fc86e30572214403587211a16346c69388ed113a09540d68b7184a61c8a428c8d1112a2df4117822711c62c8c45a472180d6440c1678d268573247c47988a511b608845d74173832618e40c2900d25fa039c2ab860f0bde0a3c06082b902e605d470a872116e219dc19092dd0fbe3fe4371816100c60cfc10c885125f20c2401a821d16fa47dc48f8baf11492df646a8baf11292dc6497890110c222cc18982e306120a845ac8b230a9628ca5acc96102ea4a3c4c28e3720de0584031806b043223a2390c173032640340738721125e21841848035047608d4519c8cf1317076447447219c2a155c30780e7051e03042f7818506424b743ee87df0f3a1b8c0b08063206621441848035240e2d4c10e824103a6159c2cf880500ce256a0b9c185201a064c97e80e70aae183c2f78875110a))) (q (ReplayFast.packedGroup 6 0x2154176817f043a4532247c5550986139427484eb072e0e1449c89731d8a3ae41cf86168437044c043817301c6365c0a0890d2646086c6f6916f1daa125c08b8ec48437021c0a0811302e6038c6cb84f51c2a246496e87db0f7224349918557020a053c694821b108e04244888639022e245c762851b092e123c2c48ed5085a153e4ef804284370bec057814b05ae23ac1a783251c26086c37944f5921a4c8c2ab8903022e3b1424b8ed522de11a46f6810708ef02c44234173810e044c7388141052603045c080dd05624cdc148830d02e600f44bf8107018206147158e711c2a11dc96e87df0dc605841068b7716a6310a23bc0dd170239c44748861041a3b7c53a8d2901ea10642a74173852603741588291061a4cdc0608e151bda28640ae8129125e1b74057871f12020b8c16841138282021c0b9811308ee1694161855708d2385414984f51232243499192dd0fbe1b8c36692730de2125c08b91bb1d0d1bc68dd8e968d9b3854149891925ba1f643e48321121a13d4991890b0586155c23481750ab20614082814f0d9a3a5c7268d430de23d8410282070b32191c20f88eb08ce02bc4888109108d1b3601e82c308b6093c48887110c721b3448b89b1023911de2ab817308d20504043855504d6038c23b8dc70186032413d882f10a202ec73c8387070a112c4e0c4e9008521460a08e15010e05cc13580e31b8e03244bb92dd0fb21dec13d896324a23a4c2e7c4ff12de142427b41138282021c089826b01c6173c9288dc70eb3032416789228b9f021c2ab8141022609ac0718645025213fc2e78923019236da2e7c2491b6e030c064882f015e23da089c113010e3d3208bc39709d227f2089c5570c8a05cc0a0808709fe044c08b82cf120624bc149832101822e044e041178aaa06146ed800d0022327c7cf8dee8227155c32284ff0282021c08b8de50b9e044c1068a191aba2e0447445cf8aae191427f808702e611a47008de509de050470a8cff233e37cc2e791030dc61f7c96e891905262e04040841f1c15173e4979283143105ce0a08e15010e155c0b985cf0c7e1d6448c890d25ba1f6c3ef87e11ff21ee437189031c8a4c8c05988eb05c60c8433b8175059e49cc0318ad1052e0aec81590e504122142568c0b311d613940c290f70162245409484c9054a376c514c2590c291d662ab85cf0c8a13bc31f817308de0504043829301822e0406e82b109ca0a4487b830d0eb2270675182cf12ff24bc46a820d25151d6670a8175030a28640ae897711d224bc4c486df20de19ec26487b90ee6128c23087630e26092c17182a50e46185410382591c3d173e04385cf0b4b169407145cf858605cc0a08e1502ea021c1498919121a19dc19092dd0fbe1f8437184f5264602cc47585cf24e646ec3ac477d816204aa3acc063030a387c6f2825304aa0b54872821d0412085446945cf82e6021c1498141121a4c8c05988eb030a173c70f82591d5a11fc2438e97017639e22e7c141029e021c1498919064238540ba803d0de2081410385ce8c8f094c12a914c8b9f0a4c12792270e1a3de40d38185054206348a68d0f05c20bb4175807911723abc43e44f59c2a0a4c48c92dd0fbe1b8c1908d83143205840828063041a0f8c46941738282021c13580e302e625dc0648dc682e711bc70a8557030a4b743ec87db1f861ee427a8d831ade28640b9826d1c8a18fc49186470b9e37442eb892b0992185227ac46f030a030c064827b105e387c05988f704b20954756847f090e02c495a8e7910aa02ec3ac8519027905ce1618e1525ba1f7c37187db0d821f8433b831902ea06146c18d6f143205841368105007a018c106817307c623440da825521ca121c0f58da11f62079a1f1c325224e0b5a0b9c2f701660b5c19288df0f1e206a0a0c087110a22440b9829310e20c6c4e087db0d82050440884cb250d05060438891028222040b9877d12fe22141498871063627043f085f70cee1394059886d09ea09ec1f189fd1d0d13d614988710532061458d8d831ade0954872820703d606b4435886710c60aec93f43e3910a0a4c43885f7030a09ec24b8e1f09ea096423f83e292ff221414988710bee365c7cd881109ca27f4762849709ea4854767477d910a22440438173052621c418d89c10fc217dc0a088810cee155c0c2863f10ea1df47cd8811016621b4171829904922dbc7388e2b21ca08740f581ad10ce218c59191650042222c11887e88efb21d414988711b2e0924167886d21ba35720b9c1411102224433b88850a4e021c2ab80c11702038c06e886b04d60ac4272831f266e18fc322887521ee13bc44685f1099243e43ed87e10f721dcc251817303b23b7c4338747964616520b9c18508c21d8c389824b054a0b8c30a8b4704b243941038e1e8283224444280870aae11bc234817302821914443845b09ea0a4c2d2d107266d13d644280e310e217dc76a84779d2e09ec6df41739122221404385570c7e223c0b980e7266e038c438831b0bee27043ec87db0f921b0423b85c50b9a26cc4364477a66e21c444784c508de155c2aa83e30bd6274441d80af250e20420b9c88f08de22142ab85550bc622342e385f102e60f8c6eb80e287c73b8475682931ba209ec438417381ba20441498f9b1ba1050644284c5112219dc29380870c7221d418a8141111a) (q (ReplayFast.packedGroup 6 0x1434176890d1f360c6414f882f06fe045c17782f511ee02bc42a41178cf205d432887c70fa641bc872815f043a018c104811686ff19e40ba82b7057623dc45482ef0ca21f1c3e9906f21ca057c110822700c6237c37288c485db18dc4ba8679065205d41498757051e0abc2f7866706c6085c14b82b1115223dc46f882f05de0c74110903d137d064e14987570c020d8c0a0c9730b9223da089c885010e0ca431d896f054218dc4ba8141022624342e281928543041408482d705f621520c9c3190a4614340c94113810e22140a0890d022618dc4ba863b0652365415088f713660bdc07382d712e604ac2e380b512c50a866ca863b0c6e25d412885c912e61edc2408d8a828318dc4ba85570aaa0a4c3ab86010cce0d8c4b988f70bca17246e54113863209ac31d896f0c6e0ca40c282a1022609b40a082ed11ee06d43338dcb04b235aa176c557030a26cc07382b7056a18344b9882f115235bc0d8879e8283148c4ba850d0b8a050447b82f705ae04140c9c15d262e1b720a0c5c512ea19e40ba85570aaa094417785e50ca2039c3e387d320de43940b0821d040e018c08bc035224e237a089cd830cce35fa043c0870226045c0c981410526243413f82a184fa35f20a0c141032625dc19081171c2a021c06080e301ba0ac499b82ed1245086e47485f111c9077649785f11255064e08b811302823854043819305261c6437881dd04360c842fb82a104a2191c2e2837f0c72175c488890b098a116c28491a70eca11d21bfc2930e321bc410d85f7054209443238e15122e17141bf469b8f92192a1bfc2ef06420dfa150c5f706421c6437880e71c2a061447589b325fa176c2e2891712160a843ec86628543144c98b421b85261c6437880e70aae246413e827f054224044d985db08d2086a150c1851ac209646c091890437096c6bc41dd8226021c0c982930e321bc408b8557030a18fc97e81dd123224bc124890083bb044c043819305261c64378855704b6061431f92fd022e050470a8175064217dc48188eb04360a840ee88b88c8f039c3db862e85430614183911e84370a4c0c288d303b222e45918595122608943238c7c8327045c08981411c2a021c2ab818501822e0407180dd05624cdc148863f061a0d341a881fb0326086c15092fd05da23b2150c21b02ea0bb446a88bb043e0bac0ab914d0fbe0a84371889d24ae405401087f685db0b3c176815c843728cc49741938e3e064c2f8898b125d064e49581d911c9045e08981411c2a05d404381850436045c24a81931702038c06e82b1266e0a441a8869b0e4a49bc4288b531cce061471381cf18761d1c0d788b290a3021c0a081130436045c0c980e3030a1c9493780dd05620a442ab933702ea38545c083510d3645bc90a846916a602c40e788511c1e37543a3892f020e2182428ce6502ea1d1c49788611166041c0d78c008e8f17c449588e5115e23f41038a848e4b044c10d8117092a4624768471f919e17c4465469b8aae18fc24a84eb21ee11a47684193892a127c2ab82931b1a1c6423486f109c6039c8c4862e822f086c0898141010e045c149869b0e321bc40c993231b211c662f885f512311bc64c485f712291a6e14985571b12162424c932312323af42f88469122a02cc9788d131389045e06e81171d81086e08980870aae086c34d8b8101c6037446f82b1266e18fc491811703b223143a38ec28d3725dc149890d0be6162412d89728b1336241428e6284b70e5c27389fc843705044bb8113010e061410d92150b12096c5c080e301ba237c15893370522248c1a6835103b207ec462425b92ee0c8433b8e1502ea0a4c48685f312e6039c318862f0b8a1a6c41786f30d9a258c12d88f7216202bc4ba8a2310aa274402187d1085a0f24585878884b717142ab8555030a094414c85eb017e194c378825b1fe61c9410e81fb118a08a41138801004222a2378c18505c60bac49188c50c7207f402b83dc8d9b17142eb85db016225d447b885505320bbc38c89d08d37030c6c845898aaa173c149890d0be625cc27184eb09ce258c4178939070a030c6c38abd073e36543138d8e843725dc0898141010e086c2c485cf81ea03722c4c293121a17cc4b984eb105e030c6c54295a2d6344210dc21b010e2e046c5808704362e04149890d02260a14732421b843625dc08981411c2a021c2c483211a22055c3ef86e302c2030414282948b13050446f806b00ca255c400848f8892010a10dc21b00c605044bb83211c2a00f493982ed8dc6447210dc21b05da265c04042ed8226021c5c08293121a39ac1428d8a8437044c043821b008509be15a89b284371554965893902e6100403d844f08aa0e0c4a4906d06e63ada0b9d2cb127215544ab8391088611243a08383129201e434d8373040a2e046c391191cc1044e0a08e15010e044c738817301c6365c7cd821b019209bc417897725ba1f6c3dc848f13fa3b14176803d029e34a427a85891d9d169622a85928b130fcc865840107b601ec227804287e7061471585550022003475c83f3197113d6965804285db021c0898141043605cc0718d97019238544bb92dd0fb21dec6f682ed12c6173c76742ed82e6044c04380e31b2e3e6c0a0821b019220bc70a897725ba1f7c371927300c639c410688df205609bc6f6828102ea02cc05888f70252) (ReplayFast.packedGroup 6 0x21c0c28397005e00ac12081d1056a1d1c6c484951b1a1d9652880428e8f09f44388821122a241447582590f2215a44898c550b1a162c4698081121201ac52146138026155c30680e10412038c0438555030a35bc6b18d6904fa21c44108915113614a426582ab210e184c35e8d6d20de1cac120802503a20e5c15a90e90bca359c31a912a8e5721c43fa925711a60ccc8ca823500f60852392c55702821834070820901c6021c0c281ab04e200a4017871f0e4a35bc6b18d6904fa24542b58913048a491c2c5858d11a602041068ce08e4b06ac071820904e200bc2ab860d0362370c39583bd17361c946d3472b84e206ac2ab8555243e41246d389ff0e4b12546dd471f8282038c0708043077a2e6c6bc42719cd21c7c1384209a6463e6c408414181c2021c0a0835f052e039c15782ad0562037414985ef0cce010c2aa82091fee161a104c5b504120a847fb802e8543061497282a08e3f06bc56646cd90d6031440d42a1830a09c42e780c5111a0a8444545cf830a20d441982a18ad63942138c1851cd235840d98d688413218c40a80c5102a22bc3cf8ff716790506043832f04120a3a070c0e1028208262e780428283021c07080e3065e037415882910cce0504442832f052217bc30089730412237c18e842d0cf605d40c282a1006a073c17088a905520dfc34c90e50d3e1f04162871f12e209c438486cd259624e238fcc551d7e200449c801b15710b162aa858708a22da2150c8df05420b1445486470d9a16b45b446cd830a188c1068ca68c47061431181b3036e340a323c09b00f118e61068e9a8c47061468381af1a2d0b1646f8885030a090411d81d3100201e44628b5100ca252402e804919110a861ac88df253e09ac4428555030a0a840d592070482074c40080790b0201941cd8bcf212a2f52150c8df253e22142aa8185115209c42d691fb088e113449c895701020e0c99f806b17b509c645489730aaa25c42c1856b18d50826216826b040a086439c8217046e08e403192cb00f622a410e880112e224e420082a90d6e134c00d90c7037905ce693820d1cd905065a980e0822f05cc10b41138432237a070c88502ea021c2ab81850226248c07081170cd2199c147890d0c1a0504061882f09d642bc90f8043085a082413d82490eb223dc16292fd016602bc321897508d2258c094885509de19e42898de11bbe04f47d28d4f1f8614b4633872a84130824736425b813201e2104c885018620bc104821711be068410688a92132349a104c0a302e6237c03c917282e7028c10c8235259600b20a0c087022e199c6c9811312460b3c0898923030a155c08b80e1010e19a4147860d121a092447b92fd12ea199c4428d7f04da05040948d5a828305d40c2830104d200d405a85c5043a258c289917a822f03840898923110a05d40438185052624340a08973022e18d44ba820902e6092447b82cf032604a427f8301015e09a44178143016a171414e89631b6e144c0fe827d22f623140f58d6082e7044c0a08973010e045c31a8209124625d4174867904b613bc149890d110a0c4c0ba81851b2e358c6b88d8904e20a8408388550c4605cc8378723043a07ac89988c48c47018c10688df0666465410a823712ae019c4004173807a365c149890d110a155c67291f521963e9c0b980d115ce3632150cd5709fe362a104c92312ea0ba4149890d110a155c2aa80c3105e27142e282090d9a258c2f58513015e194442a87d1020e4782104c88505262434061882f124609ec13f82490eb2379447b80af0251045e149890d124622144b78131022e188c1504141852624340708113124622140438209028218d44b78131022e188e08a92b682831844149890d1246155c2aa89750c4623dc2f282490b920502311c975110a0a4c48680c3105e184449185570aaa02cc1fa89630bc604a442a85c7020e4adc6f542098c2203840898923110a021c15086350c4608241fa81291fda2152104c9750c22155c2aa820911ed188e149890d1246221412488f707ea04a442a810703250fd62ab8555030a0c04831826885430a4c4868923110a25bc0988117022a064e6aa827d1ab90386442811312460c4c0ba80870aae15540c2834f06be0d5c14b80e712e6064c41780e111ee0ab415a890d1f361834454837f05420b9c17282e910aa23144ba81f900a22c8c014858319bd0dfe110822f11be188c4b842a189ae19ec93b40e1832620bc07389730cf60d7c1a788850226248c189808705c60a8414982af0bde199c454821711be088407085670ad615bc4b88ebf12710a861288193105e039c4b981131246021c2ab8555121a3e6c3068249022e18d44ba82098bca48d20c9c0e712e6044c49180870aae155415882b7121a183447b8249022e18d44ba85e50b9236540a0ce6f050a3b8208bc923110a25bc09881151bda355c1428ddc8227021c31b89750226045c0c98f9b105e082407382b70281082608980870c6e25d408b81931f3620bc2e28885065218ec4b782a10aae11b40c289b311ee17342e4896312e6138c2448999215e402c058812b008607dc1fa8af31189045e0898885010e0ca431d896f0542148c31b89750a1a08244b980e7051e24347cd8319105e0bb447b82ef0532045a176c2f7015e2e92104c113110a021c194863b12de0a84291863712ea)))) (q (q (ReplayFast.packedGroup 6 0x13144b445898a52149443f43398cf214ec2a287810f121a8c3dc87d10672223484b886c8673057419c831315de194229dc5130a2e251a248c4910a06128605881288923151c2ab85550166179424483ef159e0f6a203c0870c7618d4071832f01ba0ac414886010cce03041e2814101c2116490a85c109221284203883b10be14a442e84a30ede1ed484b80b31089128626480b110b91246060929f085a124417384a10a52041c189815d0dbe1dcc29d84a2894305dc216888d111e19ec264851b257a149443f8443088e1114224842b10f6222c43b87e900c615a402391ae892305dc439892b125a14a433d84c90a364af21e2c0870bde0f140718bb501b90f162f78141253e10b407080870aae0a4c1e2845922de485489584690c6a18ec2508209093e127424880b1132e16246f488711206041c423499784fe245c33c9185108d12862f784a11aee09f46c544a1852621c448184a11212465422488d30fea01e4309c06514dd12864388313094229bc035899a894321c429480632596058448286df098e0e2c3b984a0878b17bc1498141253e0384043818509321bac43883c50c2612544cb890913de01ec04a8e3513fb07f445c49ef99ce08344cdc06711a61fd41998e3c932f0a4c8ca844911a601e41068ce68c2712641498da50c2624141c58909232a11244698079041a33aa309c8712596114c222861319d50f164388141253e03842aa81851f16127c7188ebd0e3e3b9c1e283832596114c2228d310c271fd40338908878b0fbc788414181c2021c2ab8555030a050407183c50c260e5c02184eb13be1394306838509321f344288f8b093e38c4773871f1d7921462ab89df09321bac482855509ca0e1427588511b4a36741d080ff17e5214648585570aaa125422d8d99122211cc31a85e31b511f362ab84eb0c1a277c1cb84990aaa13941c281850f9a365c6d58dbf1b4236dc42880ff147e391c2c3899b13170e8444f4851920a242c1c5837108b6242448383d912211f362aa84e5070a155c4ef87cd1e463bb476281bf1e311f362aa84e5070a155c4ef8185092e393476a8efd0e3f004408844999af2126474384971d2d126624c849f1cf91bae13e82851f01184e4e083c48bbf35e48108db6878b021c30983c5072e0eec90f43c59316021c0a086130e3e159c070820901c615541e285870bbe1f3426486ea8f9b177c4c585550c260f142c0808702821c7c070820901c6265c3e68d7910a235d24cbc98b0aaa184c1e28581010e050438f80e10412038c6cb8d891f02214659b92150b16108a3e6c27d1b562cdc2c58dcc8dd706ac2fa829f1b2e360c6d5861704ea1ed4837879f1022209c294838b02c2214401d820d00dd177e0a088211316245415580e1099621c429483c5120a184c2aa85870b02090c0d580870e3e159c10480e3030a1bac48491950b16234c33a8429063a0d3c03181cf02c2004c2ef86de8dd70aac0c2838b086236246b2879104b21bac00489ee878b262c04381410c261c7c2b380e10412038c3db89970c6a18ec02184c309c20f141e587cd10422454485891712060aac17485130b8e054a3e6c5570aaa178c6bc8a191c8e27f45118969169a25ac2fa81af0b9236ac3e68da09447286455e847304fa36824fecd9504fa37424cbc0e10282082404386130e3e038c3db8d791316159c4fe848107ba13841e283cb07c2265c50c8a2908b620c4511897a945325a44168a238bea0a7c3cf49979af20614488890b017a116c1288d671b4a36744cb8bf293fb35e46db8f8104fa27f44884a199b7e09f46c649fd80861384485845b1b5d265e00890609317184c3ecc7d9008525fe10b8219046e01ea3ecc0e70fa706143c9c4e30e8f189c55f471f8aae446c306461381c205042ab81850c26039c38f872b8086187493d8abe8e3f039c10480e30aae15540c28ff1160e18c41cb84e31af20e1439281d304e21c7c44f8eb317d51c960c292ce8e3f06140e982711136205444f8e4704fa29341d08da08c2703840a0820901c6155c0c2860d0e4a184c0e9889b10c622bc40a8319099217d414f8bfd1b0635bc38f86bd01d51c7e294906f02c200ec1068b768c27155c0a0860d01c2082407186130e3e0e5c6bc92151aed184e00987250aae050430680e10412038c0c286130e8e365c6e1872b072e00bc0158dab048207441a78297056a1f4c26580ed0d8a1efc3ec8793122a28a447547d9911a28a443647d3904e0e2c1cf882b233236823c9c52904ea132c84386bd20de0584031820d0fb20854472472b8aae050430680e301c208243a38dc31b2e1c943098013010e1edc3e98dbf1b561234249872b1136218c457881504da1f64843472b892612341cd8013030a0094395826d0f26223440880ed0d8a1efc30a85c504b225fc436479384da124c246898b0aea20d44038793210e1cfc35e838d20de4cea4c5c26d04ea06143ec90870fc6214436f87b90c2a171412c881f12ff0ad492581d090a3058492b80671036465441547d984da09d435e86c520de1efc0b0815d0c2a08341678259034a3e4c126472b90e2208448a872b0556423a3a3c0130e4a155c0a0860d01c2082407180870e8e1edc3e98f8104fa21c44108915113614a426582ab210e0094855872a8fa70ef490f47b79736010a3a3c1410e4a184c070820901c6) (q (ReplayFast.packedGroup 6 0x13ca278c29305da0b142a381850de60d7c1ab82b7205613c406484f391a623ac27988b90312387c1068d0e89e706140fd44f1830a21c44358f6d03420d0e70f81b71d390ce6152813302824a7c2a380e1010e15540c292cb06760ccc1a189ad083208442c6829300f616041048099089e025437981d307060d5c0fd82ed09e2032443b887f0672219a278c1851212241445c83398716424471642ed9136032443142a582660f140a080870aaa061415292cb06760ccc1a189ad0832163403d85810132370c13881d316790a9609983c50282021c0c282a50666086410a89ad0b2208d411b8d6f1b0633c41628dc30362218c45280670fd90a961528133078a03840c282ed0526365c6b78d8319e2124401d88d311aa21ac4728319053e0924167852909922ddc4688d5d02ba04a436f80af0d8203b440d42ed854a04cc0a080e1010e155c33486670c1a0a3c157829705620b14398827110c6205444e889502e60b3c90542a582660f140a080870aae0ca415282ed06722394248860d051e0abc15882c5115e1cc413844919b0608346784339854a0504043863b253a04cc1e28338854b0504043863b253a0ca409983c506760a941a1c5570cea085c3ab860c867701e4224808085db0504043863b253a04cc1e282ed06730a9410c42ed81c20bb428e8141010e18ec94e8557065218dc09983c5253e10b419c833b0886112c2268b510b2e13cc33a850d0c1a0a3c15782b10e620a8440a8b3d13d10cee264867b0a3a254443d8db711b214340ba8667063a10ac839806b12890ce607084c90cf60bb40a080870c764a742ab832902660f1494f850b1b6e199c306842b051e0abc15882c50e6209c443188a50bfa2252176c0870c760ca431b83c5028210b4070888712f625f40ba85290cf61324176894b0a2e15143c086a30f72425c47c82f705ae0414095815d02b60fd418e831900c60ab481588d285db0384043863b110e14a44bd8141253a0ca409983c50886112c226834312fe0a964d68db682670f140a0929f085a038404385570182038c06e832f05620a443338601026611b419d864306720bb433c8491110e25ec47c81750a52132484b82a50b921efc326878910ae144c0588964892310b428e850d09221dcc26484c50bf213c496584530d9e0864403906f24ae23923b9c1750a1a147433c85450f02431436c87b909e2425c47a80b1108a0bd494244f18a1a25a447e82ef01624a1442e4491911a21b426482ef212e17243c3433ba53a0cbc2168555030a18dc09884f10922111c222844908563b5c2c085f900c601e439c8b13042e045c02e83590cba052c2e287730a3a143c19d887b10ee1fa443388630eff012400d8bbc8a1f143c285884e867705d43c090730f720cec189861512551dce44389251296231c8598856892313c4098929d085a25fc040877308aa1144591805d0922221c4ac893b1006252c463838b00ce0124643449181021624248888d10f621dc43f87e90cf6142c0bd8728892317e4248867b12562cdc08a8b288ee71624098929d085a1dcc229877f099225ec446892b022a37ea3bfced7010204c43bf888712b2200c0338d3e8eff0204248887f0fd221ac0348d3e8ee73b5c0408589026217e43b98343092221ec43b887f0a162e84394449182ea124448f8945022a0c4c28591bc892305d424888d511b204543804773810225ec44688e509222572278d29d085a110c225844d089e2d444bf84f10bf31324263893e89e33b5c0408589026217e44bd888d09e225722fcc0810b1204c41a185f910ee21fc44587e910d615a41c580691a6517e6278891f0ffa236c4ad8935022a01942b48cfa89e3124446a87f1022a019c67c449182ea0c74035907319f213c469d4343910e256449d897906862382203d32b107d0ce62a3842d0aae1554321897d130e0bb428e867b0992179419c8443089611344bf84f28673223c0ba855512a2142c862896b09122b3c4bf895f0bfa239a099c08701c60cbc06e82b10522180433380c1078a050421680e1030a18d431d840709221dcc2fc8339026604a428183db16be111c222844903fa3b5c3bf888f125a254485988cc8eff4614294888110f621dc3f48047070117e63b98547085a05f4221844d089e25fc2c48ed709e6265c0ba89550bf225a43bf895c932f22043f4851302f62b822fcc17512aa17e44b3877f12b5255649b88d7126a1fe4289831d219d17e60ba85690bf2237446d877f8a261ca22fcc175063a17e44aa87fd0a26019483944f3911e261c4a0895f1306239c1a1c5690bf10ce63b980e301ba0ac42168339111e25ac42f898712a205d4294851107ea19ec3c088ff0f72376219cc77301c60374158853b067214a42c4888d1076111c22283f5111621dc43685690efd0ce629d86790aaa038c06e82b101824a7c21681850672041428183db0406111c2228449082616041a18b5303a613cc43d894f11b2253448e88f102ea0c74152822523a113ce29d8679030a265c5b984f3007e193c0fe87d109f226d43c449978cf223f447a886d11de171c97d44f396e613cc32743438aae15542f180e301ba0ac40c283f524963f8c5a9884f109a45949898fc48673155c2aa85e3030a0ce41fa8fe30252017c5798840867314ec19c817506862234440886d212e171c3c347738992) (ReplayFast.packedGroup 6 0x177c0a28a2d120e12543fa8847008e324a3c0c973115225c440082710ad61ba600991b08d9f106403e84550b2d1b1e20c86c68267021c96b8335253e151c060816d1346106481c81330c62184c01a86c78422026c03e4613810e45bc0828335052206141ac82e105a60744164890d124625cc454829f061e19ec1bf84f1050a09fc1688b4b221513c6749849d830a09ec71581b11db50b26060818509320a0471d83c504f62454481889b0cf6132415482c9036206b430b8b1720790f1676284971da90a0606081851f16127c3758e311e3a06c444d41338832018c04380c102da45bc148929f0a8e159c2d38c7700e2084401a81410c5e17140c08653024606f424c81330dd6127c24e89130fea24241188fbc837b25c4400897520a621543cc87c913a105062d38555030a160c2c083c9039d04ce8b7929f01821264170817f0b4e159c0828547010e061431785c50302194c09180e108960f2402d90af03fa0c2c2ed8a17026619443e387cf0e3a1e740a0891320a61fd20a0c0c704f60a0416888228267245c063883681c3171417085670aaa06142c281cf002609940708117130646c4404411793a2146c8f140e1909221144238f8904923b12043c555010e03840a08547253e0f1409981bd01ce045c14986310c5e184c10490af00261a8c1e485850042072c2788333232a0ce2278c42d0aae15540c2833b09e219ac63b803508860b8432982650bd602c402d81fd0d8e1fa4447883b2502219a363c1750a5203244898905120e245c26381348c93234c064886a8c2736ac309833b19e2124443586c7088e115432446c79b0606146b785550d8e10042218445089226848c38b7b0b0a368437491b48d8f165c6e646138666465433a833920fe112c1ed8db68673061411a81cf2446085208bc1bd01ce04cc0a0929f01c2021c33486670c020ce436781170d8e184c3b9c235042d184e2248445088610b419d842b253a47c431a863b0c2621d46c882cf1ab1184e3b9861310ae1e0446a48578a5205d4537806511ae236447384c705d204d2309c9290c26238a3b9c52902ea1fec3fc88090fee131c1748805026b145c33e81348d8f25fc19d86c710fe236c4ad867d044a1dcc3fe878180ca33ba3b9c90911b60c5c0ba81850106090471181cf006a131c009802105c220ac878829d24e91b1e4bf833b085a0614677858908a609040e781d1006a004c010856705c21dcc03588d311ae206c26383ad0d8e43c23b9c87110d6222c4088317044a05e414e8fc08b13255443580690fd1096e22583da822f050494f8133037a021c33486670c020ce436780e1030a1dcc08b825b0b1200b4222844b07921e041ed82a510ae35dc4aa8ce1036233b24aac06b00ce1fc242bc7fd11b638940328ce28b1304cc0de814101c24a7c04386670c020ce433486cf0ee61cc408b825b01ce0f142a385570aaa0614229844f0892028c04f85850b1200d4319865304ca17142f581fd01620c2c203863b02ee215c152888713ea25541c58faf1c4a06246b049559276250408486a0910f06146ba8d650362369a42bc89f115a2294451867d15761ca23b9c555215e1dcc229844f089216141c182710f0f227c6cf88a48ee71dcc96584450f0206146bf8d6b035e2fe23c0c8630fda22940338cee8ee715542c2932d102a1fb444f861f0032110c5fa8bef07064bba367c447089a115422883db0d4642bc2fe861f1fb22fc230fc61f102917f607381850bf91a8e22a80e7030a0a8485392f48673021c0de86010cce19a4073813302824a7c0708185041242bc009811704b60ce4013802109e217f62bd92f489e313c443588770fd2222c2fe887f071601a469b45fd8446110c215887b253a18d431d888f10ea145c174864f0f9e1e7485144f1885a05d429480c911a6244c48287f50cfa131c03291ff0d5a1a7c3a8878306922424221842b120e4a7428b8635122d0ce612d8013085a0bb415082a50192234c4898339005a241422484c70ada24241d6905705950ce60c28453088a112c3fa83db00ca46c468a81b11a150a96438886b03420a94229844508961fa443f83db18190a96445855510ee16142b686391a2d0a8622a8451005906f60998141253e03840438557054a0ce40de86690cce183410c828f055e0ac416286cd0e6213c406288630542111c22a845110fe3f643f48877071601a45ea44f18e620b142aa88150542111c226845508a220ac1c18fd91676209c1c58c11189d06f619c82a502660f140a0929f0a8e03840438293041206f415d86f30026009c01084f1019224143fa85fd088e34e448445fd920a24542aa81850b02244c0e88569046a3a74279cd4b041a234a278c5f90aaa21c44468877053e13c42c0888b0ad217f474e44f1885a061422392f510fe159c1c58744837b0a4c16282ed09e2004c2798871111a0a7c26486a310d6068411081bd1d3a222c2b7845110ed1a8e14f8333043208542c6821d111615ac0de85fd84f63b6a279c013058a032448a84c909e617f44698333043208548ca858d046e242448987f50ad6019c8d845fd8552004c10282210bfa0b84326867506a2491c489856b037a08346a5464d8cd600d42d580a30b2e111401645fd84420c74154867b02ea10b434c90e50d3e1f0455c8a090fea115448944f3830a0d7c1ab82b72056))) (q (q (ReplayFast.packedGroup 6 0x132428e89b504ba42042218063239926d60bd80e71dae10b44da499b855e0ac4398817b253a039c76b8297085a266c45788ab102a132428e89a1136b18a400c8597114a227c815844b00c6102c45149a1830a304a4cdc99b106a132c00b905a933713242b59169132f4764829468582f6039c76b842d030a25cc4b88923118a08c4172868511ee1dbc48682af056222a4398882f0ad6062400b8c148edf08c40bd876b0da91a160738973052e0ab415a890d11520c3c140c56b1f81075607080e70aae155413085e4837b037c0de88af113620542fa80c71b6d06f624c82710502127448a876f122504ce06f88010fea1fb43f180c704e1038604392d7066a4a7c2ab8555052204cc2b385a712d60c2c2e280e1241a48ec4c784190d8e00d40a082e10ca6265c92284570afe09948c485eb0a0602c4342805b037a07dc38a81d50ff61a6e3f38a770fdd07560ea90530d361e620eac94d115a23240ea88fa932f15540c2844b0b0a03c40e7413f8fce299440440e1810e4b5c099830b0b8a0cd42d3896b0ace0a4494f8555020a45bc09f84430896165c2c28235006a05fc0c0821505c2194c091806302c606f424c80e10dd6150209fc08725ae04cc19a85a712d6061409f8781006a25f61828b148f0308cc11d8c77088a41fa09fd1f1020a021c96b813306160cd42d3896b00ba04fc091812103024b5c2d3830b0b8a0cd44b58291043a1b1c4d180df015e02c43c0880f8fea1fcc3fb82d185c60b423c0c42d02f608dc3c087a78092332a3c0c781118908de483894d123a08dc47847819192231c45f88c30cfa142c34e413f810e4b5c099830b0b8a0cd4407813e8683169c2aa85830b0208d42228c768617169c2a385550c5e1e9c2c18141088a08d42cb413f80be169c8b78105010e25ac2b3929f085a06140de8715027e07b442787e70f0221020f6ca6513a22ba43e790f3100904fe08285a70ace151c10e8341006a05fc0a0830b0c5e176c50b86510f9e1f443ce86d712fa04fc57481ed0fdd25f642d90530fcd25ae224837f00e2165a407c8250c6a04ba38ec5a70a8e15540c289c50f4e160c22290290b2d1c560c2880912a21e044664641809219022a0c847022e245a168c30f101e092438a871d05a114fe29f85410269259647f88f1116e276442249599212256c48f88f3046f19f409ac30f13c504ce043833505224b5c2a381850c6204cc91d89a3020a037c09a8447089a115422885ab25ea00d40bf8145025e016c31a81fd061602cc50b823712e6201c4ae894f10ba261c2fc817b050714948044237805a4a7c216867b0506134c11b895926261fea11bc8a9114a228c41f823711250a0e49c85f90505256600d93130bd90a0e49a8931109a22f411bc52513e104d60438335052204cc4d180df247645bc08285470c624b5c94f842d1dae04d41bf828312262604402829f0bea13240bd8237232a0854372895b046a232429288ad12b224f4225894d158627c44bc812310b52566264838b003615bc3a242378a8e18c44c0859711c6111449e8237115a068442bc56f1d3908de0c2823685070dfc2a38631052206141418915100e215c2cb88e5088611143f4893f262a22bc11d81d090af201c8ca82150dca08d445787e9089624fc59b802d0ada006c62747e99196201c0c2894f00ba1e060248e350c83336424a8ccc86ff112471e85968507151c3188291030a0a0c2b5856906fe17d4320823716791906222844b0b2e08543728235112601743f688a3009233621bfc18511362c3448242838a8e18c476b8291085a15540c282830fea05ec829879b0f3a1ee41bf8597088611141c18907120a190415482371135190626486190c2e1714244890b0a220dc43c1849b1dd10dfe2648185042a449c37282351172226c1548a090c32171413488eb0312392c24a8e328507132414f85f51a963a7430b820d0f7a1e7482985a30fe2087410a41359dae021c4d180df030a24344b98135115208de07881d2826b0a7c4b8842d0ad608bc2d181350b2e237c2228449034224e45128800826b1e643e487a3010e48ec19a82150dca08dc4628801026a248c1878640826b021c31b812112ea26c442a41338a8e18c40998087066a0a4496b929f085a061403184190d8e074401a82e10d9e496c0388781026a24344b988a912e2200414f837f0ad61dbc0bd8958826b3b5c21681850fd204d448a895d1302201c14d8525045e05ec42b828312b33f048d882790d110a0e0bd822f05362574216856d127e112c1ed85430d3209e41418e6490af215c2b6893f08960f6c749817b045e0a6c0c281b1036638ac501895584ea4aca42bc18510ad04d62168955026a24244ac895a92ab0aa43fa88050bea15ac1178bad1d3a416476d4135885a04d42258955120a24f44acc5f50edd2556116838b0d6d1dbe0c28954826b06141ed8135120e25644a6413582f61494264842d0816259431a850308b21dbc2fa8913026a245a3b7c4c9257a128c28b876f13061ed45044965830a24444bc89598bea25562b588579d3a395441dc1af23611fa676b842d113622bc45288ad0fda13242fa852502f61fa422588a3026a22c420586351155102e205850b22211fa644f8b3d07163caa3c0c0630a8e18c494f808722de058c81c87810fd2177c44d47e984e2221c016844b1b6e) (ReplayFast.packedGroup 6 0x4a7c0c2809b0132025480a81fd0e29193e94f8087066a038433389b100fa48ec0828087253e0cd40708667136201f44d180df01e2193a1d6c4c7075928a604782310446238a512c8bd0a4a4c324f7c18510823e2471a49b1842e0864589823522521c52327c55701c218340738283010e0cd494f8547030a01f491d864f006a08742d881d30476186c0c8924b0ede05ec4ac8a23151a27bc4d88840944706144ba88cd03aa25024f7c51b152916c607385550b0a20fc458863305ea16c2327c0e70aaa0d6417090150b0a20fc45886330b63171408b428381c2199c04383350aae111c226845508a2192c03e923b020a268c2d6899b006a05fc327860d0bfa051409786350b6222a43f688a3114a227c41f88b1098e05ec55d82828b63021c22a8447066a0384333864b00fa48ec2d689a3133600d40a2844d00b606140fe85b08c9f115422383350cce192c03e86012412193a4cdc55722a516c6226845500ba06ac0708667010e0cd432585ad088e01f491d916f020a15542288383253e151c21685b10ede0b140bd80e70c3600d40bf8489028a04bc31a8a17104a006c63385ed1336231446088cd050621024cdc451088e4a7c21681851c6a05547c448258aae155445e855b109a27644a045ad88aa111c03e844d0aaa11441c1929f0aae2c7c11f82430b5a1dbc15087150f3222f42ad8935104a235a3ccc18526011e0e2b78c688e2b06144548893114a075444f464f88aa11440159015058a16c2325c239042d0b3619a835f0516085c0dec07d134503860438335253e4b5c070835701ce25ac0de8447089a11442d3925b164226d403e805d054248ec3b7916f0c8225cc4a48939115223144f7856f00922f0a0dec087066a4b5c4b581bd01c20d7c2a38555059a018c91d89a3042a45bc2cb844314450b3607080e7059a2604325835706be193c46581ff007e1c6a327c0e101ce0b344c0864b010e0cd496b896b0a2e253c327844b16a2414c49f89b51eee2cf228bc0490e350b36325817b01c2039c76b8087066a4b5c4b5835706be10b40c282cd0f421e7435a879907c228940318419145a145c264916f225618d40fd805d02962aec3c1451781c2192c16687a10d6a1e645128063145a021c96b841907c21e740738ed7066a25ac0de835706be4a7c2168a290a2e00fc02e905f03d2266a28bc3e102f606140fc865d0e2a145c3c1c7830a4a23044ad804920bd28b61ab835f030a25c482f803f009207e44624a29830a132426b84cf12e220bc4b1905f007e011c02480b103f22102512c79907c2021c19a92d712d606f4070835f0a8e155491d89a3042a45bc2cb8a23888a0e0c24489e981e62e2c06f4799859a192c0708087066a4b5c4b5835706be0614327879903f622fa3ccc7a10d6a1e5c3a880e7085a110c2258b510b2e40ac0318799136a27a445449b5830a26d23ccc35706be0614116808b011a00fc00d81f91179193e3cc87c90f421ad43258087066a4b5c4b581bd01c20d5c94f842d0452193c221844b0b2e40ac031808b007e01144d849ef9272006c45449e9914a0d2444f49b1810e155c0c2865d1c6a3e240a592af132f0484321464f83d2017432e895105e626c4327884f0a1a4abc4a542cd8c96265c1668970932f192c043833525ae25ac070835706be06144cb89e903f6232445f9053089615a445e49e984520b34073842d030a2534221844b16a2165c4ad893d20560e2c03186b7115a26d615d89a18056074a4cbc64b01c2021c19a92d712d606f41ab835f085a0f844d081e9045201244cb805d0f9e1a7c04582cd1966018c106821511c52686166899b86ae0d7c0c281fb1191265e1f0818503d2012402e865d059a32ac4c181ef0a2e193a325c0e1010e0cd496b896b037a0d5c1af81850c9607ec3f7464b81ce201c4028357085a192c32e88088c970bcc81a87990f92192c4d885c90b8e1f9c3f980b50ffd25ae22a896a837b03841ab8087253e06f4223844d08a2496c590805d00fa48ec8b7876f0c8223144a4895711be209602480691911190632088bd118222d47d780691a6919062aa8557030a38d4320855b071625123b7c18510021fbc3fe87f903ab0e2c71a41bd8b8a0384073829706ae0d7c94f842d0aae06140ea863508da4a740fd81bd1002201440387ef099208ac342856b0fda0abc15d87f501be1f8c3b5c0c70bbd1a168ed8618837b03840ea8635010e20940738ed70b8a0a5c2aa81bd0ace160c15782bb056a26843428971124624343b788f68d0b132430c87bd0f7e1e74362905312264a1c41941bd830a03841ab835f03f64a742ab846d01ce021c96b8335253e1a143b582ad056e0ad406f87311346018c0de476b830a0d5c1af81fb0d0a05ec0738ed7052e021c4cd89a10992265c3b589131252232447d85f505c60c3c11492b88ed71a1414b80e7134213240bd8231136a17d430a876b0f7926d60738ed7030a244444d82bb03a6263c0158105088a112c4ac8ac3120d268676b8915130224ac3b788fc932f06144cb89131252232447d82490bea0624715499b830a0d5c1af81fb253a0abc1588731133622b446488fb1066062400b89a093370a4c06082b1055e06141ab835f03f6039c14b8231136a265c47e892b11960b8c0c4899a932f13242b589970c3126d639880e706be10b445788ab102a)) (q (ReplayFast.packedGroup 6 0x15541e18b510b02111442743c3880e06140fe85ed080e256408b80e10cce021c19a85570aaa0f0c221844b07de0e1434d923b00fa085c1ac8fd5090e190c23e850293633ebc45e469b822e021c19a80e10cce2564166828f0182101c2f7869b0f9318d431b812e878715541c18445078606140e987c8890f121c32e4997802e4202496cc9b0eda2bfc44e47c987b627cc17a8a430eda1fb22f6c40712b2038408b8667010e0cd494f81850bda111422583d1059a0a3c069873103a208ec05b83db030a094405c846f13e60bd46678cb3195632fc5088cc685eb1f1c17a88408d4f0f6c4f98a430d4d17b6203895901c2045c1418667010e0cd42f6916f242a44ac91d8a7b0c6a18ec0319189030a00ac0e9929f016e492c10b83fd125a228c3cc89308bdb045c04383350a8e06142f68489017e0ab414780d3157d17b607081170c02021c19a85570aaa17b42f286350c6e02dc0978a7a8bdb171420389590506038408b86011dae199c0438335253e10b40c282ad051e034c01581d3132e099401a82470172086403b85e113621dbc4f7848d1fb24a0428d89d10f9217b24cbc18503fa101e4ac80e1022e18041418667010e0cd494f8185007e016402d8b130886112c5a8807d059a48ec90481050056074c20389970b8a299483d80b90bc204fc4c1898712be239c458856b2671265e0c28fe320f525660708667089e1124427c3db1e91043e46488b9108222ec3f788b7118e19f4118830f02ee043c4f146518ca202fa3e3c84f008a1f1a427c7e70092213a4a8c7f504921fda42fc17b158510360c2840c8fa31ff40bd89588f9f244c49488fb04923b32328c5d70cb9045e07081170cce18d432847218aaa0e1c3fd87f90e421ffa328d29d1e91045e2ab80e10c1a039c3338087066a045c2d8923b131e19443e78e390c851f3e2ac87cf089e11241ed87288f9f15643e7805d02960d64058821708ce104c03e47cf8ab2110c03e821706b2052c1f887298162119a328c0870b6248ec0708667066a155c5898305006a08f40fb807d0826190c8038b63159116c62ab8123132d10762aa83e1030a0e0c2c2802d083a241446b81a11d3230b40db8e18883b0614997841d100a238c489801b0342430a20ec56d037b3c941d08c68822f155c070860d01ce0a0c33385ef010e4a7c2a38555030a06f40d585b1022e07f401f805b08a6112404a85852656268c31981770182171420e8975130625444af89410cfa2aec3944117810e038433382830aae18340de85b10356155402f8117088a11242c286510efe2ba43e3c2f50ff51dfe0d5802d0edb06146598cab035e2f12328c1ab005a017c0c287e71082213c3bf884c822f021c07086670506155c30681bd0b62017c1ed811708a627cc3288a770fcd19461ed89f315f20bd6574804f0fdd045e04380e10cce0a0c2ab860d037a16c40d58457022e026487e89a2822f021c2ab80e10c1a039c3338283037a16c494f805f091a27bc2a381ab0aaa161431985c5083a146c2e282f50ca21f3c3ce87c70ea206ac2aa85850706115c19a929f022e041491d8063013600d413283a50eda2314460834911791db60278f77126116c60d580e7253e151c2aa84430896113c2c286330b8a16c402c876f13de123433c851b13a21f443e486d7214217b64628a25118116c60d585550b0a0cd40c28b1303fa01f4995803f24760414532813f1306250448b931511cd06f62f6863b253a155c070860d01ce0a0c33385ef010e0cd494f8547037a110c225844f136201f491d89a3020a05fc060869b00b208ec2d8469ba53e06140fe89ef0ede05dc24686790a361a6c46288c1117a1ca629287288d370114665448d830a07f4511895e837b155c23680e7253e10b40c28b1900be2a140de87fb129a25244a8884f1296276c33e8ae90a3a38d4666848d230906f6073805f150a4a7494f869b037a10ac031864f1082217c114804905e62d92327cae919a915fe41f88b111262ba417a876c837b039c02f8a85253a115c0de864f107d06f607381850afe14d40e88027046a037c0de4a85a53e114c2248a2d0e2a268c06f802124d517b62ab80e10c1a199c04383350bda114c22592db00b627cc52187ed0ee61a9a521c18503fa290c53bc7a71081290e0c281fd0c9d27ce0c2805b03fa1fec427864f95d2332a2f6c5570c860a0c0708667253e021c32784430892016c521806300ee17b4496891d11b207644ed492d830a016c0fe86a7125a21044f9885f14eb01243b6492d830a07f45748a75119a24b457f8af294eb06140fe8ae915760bd43b688bb15fe29d23b6c22916c91a9e0c281fd0fe21fdc0ec87ee8bdb021c327929f01c2199c2ab86431486018c0c284490886016c0fe860d05060cd4216810502c61db435380130bda29dc40487e713b21fba53bcabb0026039c2a3842d030a29dc0e88633043a171404686af0f923f0c09d89f30ca2217a53bcabb0026159c0e5803505c229d40248155235e216a53ac8c9108229be57491de8bdb17b43fd46a7830a155c30680e703a6073c353924b1f9d29363f78019102d1db622484430aaa1614016876d04b9290e91d84ff0855193e2ab80e10c1a039c14185ef010e193c2278a2d1346037c0608a33115a22a445188a5113e20fc33e8525157605dc3944a33830a090401081ce945b) (ReplayFast.packedGroup 6 0x230445e88b50a4e08c47d780691f791c0604380e1022e1bc407385470aae0614380860f0c6218bc4e881fd13c61f1e66a82f58f8e0bd445f49e38aae1dcc0a5865305f618fa4e8c555030a017402d83050ee607ec1a8823b046605bc2c2844500f91c0608b80e701c2151c04385570aaa0614196828f01a61c044e8844500562ce42c2863303fa016c18287731faa05bc32291890826140a4e8c08701c2045c378832d0e022c4c0c2807d02de1dcc58a47e9a5fa02da3b9c557024604843224701822e039c043832d051e038437885590aae1c041ed877300fa058c10b83591faa18fc322865d0bae119a3b9c70107b6115c04380e1022e1bc43b983c91e851dce043832d02de038408b86f10432039c14780d30aae061429a8247006a05fc31f92fd0e330c2405b4701810e0cb407081170de24a7c380842b23e205ba380c087022e039c196828f01a611140158555052203842ab81850826058c20692650b0a073c1ac8a44881b1114015818503a61032378c0e70a8e155c2aa85950b2610642088331088a112410a86e502e208d42c2802d0c62183c069840d831e3f64832418f888a11240168a111029045e070929f010e155c2aa8609022e18a4141818f0b2a164c20c84110662110c2228449042a1b948c68581046a45bc7a38b3d059a1fa44b9418f81c2021c2ab8609022e18a4141840d031d173e4ae856b12b50fae03b8218831f4a7c2aa81851cbe3cdc75486f10b9e10042218445070616047868f6f00220e7c1f581b1031d1bc675481851cbe0cc410c8b13035a018c5b48f6f03621fb44568b3d1126112c28b88a28b9f01f42e74629865a460a2e7d29f1aa23cdc754820d11be236c1c588d704b7096c7a9428385061bc44b9440d881a0aec519440d889e11241ed84530aaa160420683c31e8510362aa85810aae182420641178aae0384304929f010e155408b8453089e11242c083830b26173c39885f9081b22cc45788a9167a10322fcc18525ca06145a08e508b9f061410d824103a6037c0e8809914f1045e2ab80e10c12021c0c281170436037c2e7802b079211142c981ad0bf205c41a7835103a1173e2aa818503a616042228593035a17e40b8834f06a2073a141c71912ee17cc486421b865a4b620d6c3310ee5045e2ab80e10c121cc408b84450896164c1ed81ad043622cc45485f11ea5086e0708731022e11140d68b690aae18240c2821b130a25c440288330be208b400b8283183a06c4619421b81c21cc408b8445035a164c5b485570c1208bc2b585cf0506086c7b74283802e0a0a2e7c80b100210362f88f6e835b164c5b48807106a22bc00b885e822f1cc40708117035a0f0e16689810ada24fa166c56b0ade24f20d6c0e10e62045c7ec8b690aae182463781ad043720bc41c85f1106906b60c28c15185606b494f8c4f0aae03843048c6f146a10b40438283130225cc4038915093e0cb414885cf17f6083410d428398de0384141880b0be22002141cc2b18de28d42168087050625c4486832d05260a440608bfb2102083446f4283a53e313c070842d010e1c6424f8495065a4204632806322de05ba08bcb690aae182445988af0fda22a440a8b3d113e17c400c8c6e81c3021c19a80e10bde199c14181170c020f0c166920d247629ec060899b0c522da4398840d08021c0403e821716260d640a5805d089626844578815167a1e7e155879e93433f6442fc1851832499c617470188021cc45b4929f085a15540c28453089e025404d838307b6052c1ba8301074a28b40ea822f0e02316a314c555030a1ce42fc84530482419a2fcc555030a01f42228581134110362068063085a1cc44f1885f00fa17e445787ed115a18a4118908090bf01dc4e845f980c610b403e84451d6a173c40388050ff24d1c11791dc8b9f0a9c116808d21021ac44b986c10bf203b2206c555030a20ac22284490b0200ac0e9881525ca2cea166c3c301c2045c30082830cce021c19a929f020a45bc09185b1061210340b1828f0eae0abc15682b116d2217c51182cd102a205c2e78189103d288e0c2814306e90b3615882af0e6218045b483090bde15544f182cd088611141c1865d0b8a28447ec8799259224fa508c44313e718a412e49e396d2020c2248e2312ba22943c1c01d0f05217e15882af0e6218045b482ad1dae17bc94f8547085a15540c28401059a114c2278095070607e41d280bd09121c542e2904b03aa05e42038701803a24fc34dc56b23b907560c2882f104e075440b440d8786021c2d8830902464a74082828301c2045c3008ed70cce17bc19a929f085a08644d19209085603044cd80350d3608f4206823b13a22564380882f106a1f8c41888290992217a380ced702f2278c4b9894f12f6132c292870093c70a9c26b879f01d615ac361880511c61a7c70849d192ba20ac4ad88a5055215ac3cf4959915e1fb440a88a31156135c42f469b8786050c1e180870b620c2419a80e11346266c01a81172412048409181050c020a0c33385ef253a4a7c21582191dae155432e85c50bda121c23e85670e62091c2298383167a2d040d881b7185d17b622589cd07f911f60c284870ace074c009809d080e20bc41a882b106211f44144407a59225cc4ae8407129d121e060881888fb1324561440792f6132c56143c381c2045c30082830cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b2243c087073a268c06f8101066a0a4430080e10cce28341c3847d0432171402185570aaa13842f1915d0c6e121a23ec185249616ca203c0e90f3e1afc4c390d310b90e1e506839d0202021c19a89a301be0a4433382190c0240e407080430aaa06141c3924b04d226cc1808abf0a9a13841fb8581156e1a9c39280ac870f021c1ce89a301be040419a82910c023b5c33382190bde40e481d810501c2010c2ab8555030a171452184ed0bc649f431b90e707f607f41c3847d090e160c1e88013013a101c41a88150ad620ca521c485008528361ce8101010e0cd44d180df0522180407080430aae15545068a4294f314248624a43810e02dc2d881450cb90e760708043010e1dcc1ce900d09d628b627180b8873b0e74043877301c2010c0808557030a289c2bf817121520c341a6863f148602e451685e104d128b651680869487130c27484e50f9a24e44b1885512ee255c0bb8515086214ac97f457f81ea037a1cec0870ee6038402181010aae17bc2bf81270c7e289c0218185073a0a0a512c5ef09d618a4141457f8bde04bc92f933701be13ac14141018afe038408080428a6f3f643f68537102927ce0c28eb30d12227a34ec50908821a724f4c20d11291ca62d880b68bbf107c81c457f86ae0d3c07080870aaa15fc39485df00860abc4c785b10c5619723dbc9151222241c33d8ac312111ca61ab80e1010e15543948a250cb9177e07080e70aaa0d7c4f985b70b0e1edc2d989ad0afe0d5c043855724b6162c021903b098613844eb89e9020a048c2d890390cba0fdc2f482ad01be177c521882f186e1262521d03b02f229e44b9896f12ae290c4a44a7982f21264712876b122a24444838a438cf62b0a2efc0df0bbd27a64f4920c93e715fc0c2835706be07ec073834f01c2021c2ab8a430cba1ca42d89171029605bc9068043131e190c528803f133627a4261924f09c2120c5d882ad0a0619d4922805313e61fb440a88931132227c11490768bbf205444d88a91f6a177a53bc9730ad625c2522c0e7052e20544528893115e22b459e84330456135c3424a438aaa0384512c62b008527ce0178b691fb231a45b48b4118222cfa38ac073254d15fe2bf8641855a02da2bfcfe1030a0d5c1af81fb069e03840438043131e15fc81c86410172138401780ad00be120c1fb4641810e0d3c4c7857f01c2010c7f09013030a0d5c1af81fb01c240e402c83fb05ea40ec3bf87148aff037c1a7808702e2018c07080431fc206141ab835f03f6039c2aa807300b200a431580b90cba13842a6858707fe04cc17a877f0afe228a08bc6eb0931038604380e1022e111c226845508a219044f9835701ce1ca4590865d00ba278c17a8fe113eb00ac94f8185058a1c547ec8bbc93e7045c22a84510c8200ac2d6844d088e038494f8087202a27cc4fa8b2300ba278c38a82f50ed927d64f981170b5a113422383db01c2155c52149f38c820384043855713e618fc31e832713661f5405b49f38cba44fc38c4641822e16b4226855508a20e0c22a844701c24a7c2a380870aae27cc51289f51646197402e834d06121dbc17a8a450b4e085c03e920902de183c8b7862f0912190414189391292258c1b88cc2948b113422a805d08a2111c94f8557030a4bd44cc82a10e2a1824314828319a62f1c0db8cae93eb28944f9811708a21154226844701c24a7c0438557030a18fc31e8701064e26cc3ea8aed23e6189402d82f501a62664663860f050627d465c8caf04b23372512c9f3022e16b4226844707b603842ab8a25148718fc31e817f2312140a512c9f3022e16b407080870ca628922d6c5ab047216b2512c44d088e0f6c01a83310b323d224f9c11708a21154226844701c24a7c0438557030a0d7c1ab80e705620aec0fd860905060b1402e87150e5219744f182f5195e32d40d88cd28e530d5c1a785570c7e18f409382d6858f061416347018aae18fc1938728822f03840438555030a045c073870108a627cc97e8a250b0a28cc12081cf0132264c516c773016d07560ea882a944b27cc0708087022e1bc4380844908a6039c94f85470aae061431886330c1e194c196828f01a600d4392823d014209044e8871493e7038404381170de21c04224845301ce155c2aa81850c7e18f499e8a2d013206ac2c289d1a5ca217c70d81b31ca11c0604380e1022e1bc407385470aae061438085670c62183c196828f01a628944e8863f0c7a1ca43ea8aed088a016c17a87250efe074c4f9881493a3021c0708547022e039c38085670aae18c4307832d051e034c0c289d0944b021c0708547022e039c38085670aae18c4307832d051e034c378818508861ca44e8d2fd229202f2394c5570c7e18f4093933d22e201f41ac82168e031c04225808701c2045c37880e70aaa27441f8872900b2284451185851e85288e2ab81a3047618fc1838034942306147ef47298896110c07080870ab2155c3b98a1100fa05bc4c983270e521912508c08701c21dcc08b86f101ce151c2ab85550662085c0d683590b0a45c4319918923352746380844b0886021c07081170de2039c94f85470aae15540c281fd13a20cc40d68585005a1c54318860f051e034c7ec8c6a93a3021c94f80e1022e1bc43808443089633540c281fd0ede01f44e8804513de1dcc0a5834d02dd274646788c51192) (q (ReplayFast.packedGroup 6 0x11f20daca270afd04b62339215036a155c043801f241a456432284ef02da0cb4307863f01c2010c0c285590bbe289409682828bbf382c7548f371b9a406c7b045599dbe364c7698f8b1cd9119e043801f241a155c8ac864501c2010c5288502836b155c043801f241a4564322816b01c2010c2ac924f233e119a096c4e30f0d007e096801f030a050c0fe412d825a038402181b50202007c24281851fc602da0dac0b9025b007c07080430202155c2aa818509d613a4272812d1fc6178c07a8b4f14221f240da828f0a830a0c27b412d81c22a34021401f81c2010c2a080f5025a021c2a0816301c2007c2ef842902ca010c08080df052228b44d645df825a03842ef80428a8304b407080430a82177e1cb924f2455150607080430bbe13a42a045df8bbe1506096801f22de041407080430202021c0c280b70172138c24281b504d226cc513834d05c20c0c097817109fe01cc03b8059152a40642a089d905ea25122efc12d003e041407080430202021c2ab8555030a13ac2728385036a289c05f8b4f147e161c27b8a25066a1f244d191f90cea178c02c85df04d24c7c309885113b113de2758555147e161c3e68973121a24e44548cdf0ade127474e41b58202155c8068669051e1832096c01f01c2010c08080870aae1dcc16d8335006a04b42758c1b051e05c430686750b1606d41c3c0ff147d04b60438773066a04040908123003e0414070804309861ca4270812d13460e1c06080df0712296451b82910bde199c1f5876b03b2248c49084f712491dae46f88e111ba13de28e8509094a13dc3bd8770825b0384021872909c2139c0438773066a040416d8035043a0484091801f22de155c0b1807300ee0a3c30686750bbe0e642c58a951dae2074096876b118a248c0ec88de825b243445c890311a6244c48887f512160b94188851d0a121104096494595a21262278c17b09e11ca60438773066a040416d80350b620484091801f01c2010c0c28397070e058c039828f00561ca42768787a5fa02f2394c3350aae15540c284e324f619d42c5858103a606d2278c1790fc50fee33e859f235e1e743f986d50fed0e1e08080e1010e10a44d189a5144e037a0dac07300ee091a00fc0e1008604040438185070e059c00f84eb09c606d41fd8035150a19d423ec61d157d0fee0708043003e138c275808701720b6e18485b0836b0384021801f09c613ac04387730171060611e823300f9007e043838702ce04040b1828f207245bc08280e10086130c0da801f03021dcc164803522520fec4a2897310aa25dc4ab88c50e522522164c5570ca64c2a0c0c01f036a17142ab8087070e059c0808163051e183481d80e10086130c2aa81850cea2a140bf803503020b8432981230bc6139427082c903a2073c2b3858123ca07544f7848d24b6146c54a82ab02a50b2607081b50aae1554043838702ce04040b1828f0c1a19d454280350ca6178c16d804309c2139481c903b005e161c30982710f0e22a200fc1b50aae021c1c381670202058c147860d0aaa007c33a8a85006a0c1c17f85e4803f155c043838702ce04040b1828f0c1a018c81d916f0aaa06141418a2309e23b5c2c98583162607f403e803f01223aa479b8dcd1cbe2eec7b08f6f003e31e20dac557010e0e1c0b3810102c60a3c3069039207645bc07080430986061423e82830592288c7f181b509e2164c79b8cbb1b9913c62ab8b23047e05fc31f41b58aae1834141818512e624344bb8957115223dc14f831b0a5606d47e387db09e21ee42b386168593021c1c381670202058c147847d05061dcc070804309860b244b9890d10aa25dc4ab88c50cf60a7c0bb831b0a560bc47e387db0fc21ee487286170456159c8bb89708593021c23e87730aae0e1c0b3810102c60a3c3069039207645bc08280e1008625141fb83fb22523fac02c817f006a405403882e113ae0b2455c4945a076155c30684990506130c02f8acd159e0bd4038894511962174027894e928b017c81d8499159e130c33d829f128a230442088b5117e233c2958177062e10bc28c9000928b40ec0c28e35128a3e24274876b101925160bb82f1009e251446c89530a560c5c9874acd922a242448c88471172241c394c67b0a5610bc4f8447d8aae021c1c381670202058c147860d207240ec8b7810501c219d423e85b1150a00d4170872905fe2b342cb807100b20fec17a89d909322b442a0891495a31bac567cc9704f632e24ecc85512ea23144ec8948959b1ca4043838702ce04042ab8163051e183433a8a85006a0bfc170817f08fa16c4082925b152a19ec566890d10aa25d449188df118a0a7c0bb851b061e087c03f4acda2de40ec043838702c6059c080828f0aae183433a8a8502fe1ca401a82ff24b62a5423e82e10b6240e408280e109322ae42a085f5157b09ec1e24541908e245c45c854113b2171c483890b0a9a0fda55ccab91206234c0ec88b89573155c3068a950bea36da54ac8e5125607644654729810e11f42d880e100861ca4546c4e5017d1ca6043847d0e512a16108914a88fb1f241cec3090cb90e1e0708043010e0e744d180f5010e0e744d183350202037c1488667070e121c2b3847c941b261c532885c890f03842d7447d81c204041ce808713460cd406f82910cce1804506838708fa010c2438a43890a) (ReplayFast.packedGroup 6 0x10c2ab8555076217fc19a90930c2618c401a91390ca6496423f85ea876306140fe801f09b6010c22584510232164c3808cd505ea1dcc184814a859b007c26d8043089604641d88451059a017409f80d507b617842acc18525fa039c00f91e70ab2424a166c185142207f45608181059a05ba1d8c3b1003e136c021844b0232061434e805d14222b040c0816e8d3b0ec400f813f01aa046426d804308960f6c22885e18bc2164c19a801f0aae48f43b891e922c644fc32145e1803e04fc06a811909b6010c22583db0aae06142f0807d02d206d4925923d0ee247a48b045e1803e04fc06a8119030a05bc91d834d069e1c04134814b0a9b178405c43b1803e04fc06a811909b6010c2258451030a05941d8801304e60f2453e82b50096074402e924b046a17149208597097217bc66a83b72592205c41480490fc50ede2cb869c8763007c26d804308a2046409f816302ca06141d8924b042a165c0828ed701aa112c56082cd227e16c48f382f5017219d425a84890d4e0f0409381d30a990ec609f816504a2007c06a80c109b6010c2258451030a17141308265248200d416681fd0d5249641d883b703a61d443bd87a70ed6201c3f68e5d10091e9e46588931cba23223bdc94f129a3974451476b830a012466c8cbf195632cc65b8a63199d1d460c281fd102e205441484090fc51aa60c281fd027e058c00f80d50182046426d804308960f6c22885ef0d56086412381d30ace1a743cf881710521e9c3f1469d830a07f4465894f100e0b4e0248cd4859b050c55b413f803e136c021844b08a210b408c81010aae06141668351043a0d641af816d02e204140318a8500fa06040d682d304d217149208a8118c60ee42f786f30ab23b5c3058651024618d417a813f090e2834045926d137d1946278805d0a821a743288409100e1f8c40187fd09ae2b0a328c8cb102e19443f7469d929e20a43fd8651802e4b222acc1850bb64bf42d880b885a7007c166811906a205c4542807d035a05b41af82d30ab2184c3b98fce8c2717fc33a4559803e136c021827307920ee44cc924109750b4e00f84db0086112c166811906a205c40c0805d150a01f40d6816d030a0b141698273077212ec8c5847f01620bd464a8cd7199e32ac65986a9196d0b4e00f84db0086114476b844b059a04641a8817103020174542807d035a05b4082835f06b2087408086f309e20b4c11b8fcf024616c42a0865d0b8a203c20488b7117604d445c440980921db2169c2cd06be0d440b681211f9d0b3600f84db0086112c22881190916155c2aa8185059a12fc25e83b9076e0ff403e8b95066206d408284fd0b26102441e82d3024205fc02d80e703f60bd42ac85e5192a336466b876d199e2954659455985ea039c76b805b030a074c15b854d8eda15064ac88a4890f20dc532880c8813007c25e918b09fa06140e981010aae190c0978a5705b600d4203c0b1016a0b021fec55702d6268c8549166859b007c26d8043023204042ab81850d5606d403e816b134605c43b991e70c160d3497e8650836b0cc410b4101803e26ac06c82930c0e1dcc196828f05621902070c44f00b20ff2043c4170729007e0c2808701c20404021801f09d6138c0da812d865a11f4148401f825a007c07080430202021c4d68a27080e06d407a80ff241a15020dac1b5025a007c04385571326037c1664407836a04b400f80e10086021c2ab84e91772264c166d20d22b20b3420f919a859b4834523816c836b03843b2412d81c2010c528808702020384021812d036a007c2ab8185059a0e5c81d924f077613a427389930c12467c039850309e2101c33d8abf0c261714243882f105a1f8c418869d1065101e2ab808702020384021812d036a0b341cb84e70c1213a4927861310690b36043810101c2010c09681b50bde030400f84c30aae156419a923b0bbe183453d854d0c2613842428407059a1dac49f42cd830a1e7c2b3872503a616bc1668b3c880f007c0438559066a155c08080e1008604b40da85df0c1a29ec3b8854d0c261214270923b0bde03042618185080e0aac3cf80eb0ace1b1439281d30f7e10244a0889f212e0b34477924b0b6910262b381850ad215bc45688b10b6a425c9258898880f018c4b9893f1256261c174840701d61af436187510d3e10241f5807311ca201c21f8019143d102649f895d166e10c42928408880f061415182a711fa22bc05a924b0e5207440098567080d1dc616b82fb05ee02da3b5c1850ece243c05b4767861202d401a814b11fa0874049803f20ee201a309c087066a007c2ab810101c2010c09681b50bbe183453d85ef0182130c2aa8185157e17142f186351d0a11d64bd89690a1225cc28e845b08e915360438335003e155c08080e1008604b40da85df0c1a29ec2f780c1098615540c2882f0a9a138455f882d0b8a178c31a88310a3a116c2848475894611d43b387708a9b0cd453d80430aaa13b42a684850c261ca439281cb0b02445401a4613904e20d42aa8185005e161c40a856f208e4cbc716876b103e09a44d980b524960b8410b85b50c251dae0c289a704b20e8479447298aaa061480a81d304861602309c8351036209c40688151066208c0bb843d062227b22efc33509d618044c74559810e04040708043025a06d42ab81850c1e4034069846789c6))) (q (ReplayFast.packedGroup 6 0xe540d684bb00fa0ff2044c01f0302137c021842d01aa04fc0808557030a039c85780130d4600b42ac82f125fa0ed40b5816d22b2018c5ca834d06a20cc43228443082610640e891e90ace02fc0a5803f20aa1704044880512a21a745b583fa811302248d786af127a259c4a685d78e920fb22e0c7f3235e23ea1dac185003e060406a813f09be156417892fd215e00b407385570aaa1dcc05f85d72292072c0bf864509fa12ec1da848885e3479c1784559866a200c29cc5ff097d0bc62ab920d22b218fa0c0c01f0aae06140c082f1060202d429c80e709ba156497e8043147218fc19a861324761b1c01a4539827e00ac0c282f10a82074c29b8181060204042ab8539069e0d4419a82690c16278c508805d1f0e0b3444d8b3d146914e609f802b05e215040c083010202007c2ab85390ee6182c51c814b02de18fc322803f00c617040218bab076e2c8c8bb8ff500b9170601f83b7089a2c8c02e4539827e00ac178854103020c04080801f0a722eac8c58043029605b40b7803f0b82018c33a86cf0b1a0eda29cc13f00560614178854103a614dc00f85390bb61edc401c043170e021c96b84b702e11f460c281d3003e12e433385f88f6f12e433389a08bb715541c280430bb606140e98101113e229c4e187d1089a111c1ed88a306e2311a2edc18503a62b7461e889f167a453c7ff45398aaa04fc1c2802b030a0bc42a081d30a6e155c2ed85e30c6a14e461f45418aaa27e455445398bb6130c2a3818105e20c0409f802b09e204040c281d3100600d4634880d0b5e199c2c58395150a0f7c29c816f07ee04143db8541185920361e187d1830a074c40a889b115e2cf415587d09007155431547d18a7e30aa2edc18105e20c0409f8101003e061489f82690b6227e42ed814a8a8309f40d88ad30a811d9e6418c8504fa323a2edc03f028605b40b784b100c619d41db858b0bb50ede01583b71fb20f0c51a905485e30bc405e46518b0226d22a4c33509ba184c2ff8b8709710bc60c082f10612152432e45ed92661e4441082d1103d152600f81810ece048c2a482f106fa13643b98121020a04fc01581850b8a175c0a181fd248227342f6876b088e0e5425d84b90182058c2f78667043219444c681d28ca30e540c281fd005615542c386510a9a1e6433d893e8ed715542c0840d08ad1d9e0c082f10612007c2ab8487029602f41be8767066a19148f483f1142201723b3c2f103020c2432e801f05e2060405e837d027e05bc043816d01821364243802b0202155c2aa81850b8a11fc2eb84b90bde182c333876703a606b4956807c8ecf02f401585550582161c2a68fd915ba1d9c41088230492207a3b3d2c9127e13543b3454d902a3a2c45742f1830204fc015801f0aae15540c285b1017a136402182f10bca039c243863f066a48ec30985ff0d8e18c40e7907e890f0c9c3b842f1803e136402185b10aae155411b863d0c860cd43b8423789b21f420c0c0b7046e016402d81810a9a42fa0c0cad7007e007c0c282f1020a15648f3833501721364021844303022b044d186e5249603042cb85c525ae121c50685ef1d150bc600f8557147218fc91d818106fa02e20c0c185088606045604237827e007c2ab8555046e02dc51c82f1247a1364021876b0c861f4623291e909120fbc1c1476b816e0bc489f43b18c9601f2178c0b70a9a007c11b80b7147204fc01582f10aae155431f8643066a48ec1d8876b0bc60df48f4877b888e11341ed476b89ba184c021858d0d9d0ec62aa8585076217fc92947018aaa061407384dd0e011d4607387019c8618ca2edc58d00f90bc60c282b50e52073c92585db247908de11b8559016d08de09f802b020208dc1788fe10e511aa60c28c0b03e22efa29fc27b04fa41f2178c02b09e20614457889b113e20543f6883f0cf60aac00c843f05e207f444942f185e208a4022808f177e25545e04237827e00ac2aa818503563f642c382370a7e1aa42b7884d0ff201140fe88bc8d530614403885d008a07f446545e1922a15bc482453f827e00ac2aa81ab0b0e3f6411b8101030a30540f889fd027e00ac2aa81ab0b0e3f640808557146a182c333885e876f00ac0c285550b02074c44d889f102a1fb459e88ad0032414c6158c3d0f4209ec36291ec876300ac0c285550b02074c0fe83b1113e205444987ed167a20fc00c804517850ec62aa858100563f64166c3c318d108de0c28bbc827f08dc00f82cd027e035405b42378d5217842ab82370296463c8904237803e04fc06a82cd0bc21aa426d804308a20ec476b84f1018204642258101030a04140b2816305b604842d881fd0cba171484e880f076e4a3c2cb84b9042a08d41dc821d0a821d4411b84090f4d0ede76b84f107b608641db8f330f9e1a7411b87d11586135c410881f0a7e208a354c5e1059a007c09f80d50232136c021844b07b602dc09191e923211a9e26b851f08151a7611282310fe1178600f84db0086112c02e805b060a04640c28a1103f606040a1816e8763007c08c84db0086112c22881850762016c02e8305142207ec0c0823302de165c309877287630b3400f813f01aa046426d804308a20ec41ac85e10b261c0432e89e3016d17861d8835101ce007c08c84db008611442ff90930c2618c42cb86c72272463492092588763039c166801f09b6) (q (ReplayFast.packedGroup 6 0x19341489179097e0fd406d80b10b661c84243841d10f6019446c45b390c61fb444a88b11146226403285b185de2d922acc1d7003d152622184290a0712b402144b78cfe0fe2243c3c30135101e2c4887f0ffa019446d43fd80860df41fdc4df157d0fb643987f700ca23521dacbd117c20b3c58842f1830a33dc5e581af19e90b6e43187ed112a228c4568899113a20fc03282e3020e146402391de8573061447985cf1db23942130c2b917bd04060c289d0814315542c28633012d026e3118bda812f15542c2802d030a025c1e192e51ca1025e2aa858500f2218c3f68895167a4ca2044c54701e20ee425d404f830a09840fe80a10112007c04b8261027e113c22983950a8e2d2404d855505b6041427e81230976035408087c90a9220942c0804e8203022404b801f0136028413082db027e151c229839509fa12ec25c80d5024604042ab818523ce1fa430542db827e113c1ed816b23d2035491e42618142025c04d933d0112040400f85570aaa0614130804308a6113c22a809f07060f6c16d805f024605ac984923b23d2035431f878705910b6e04b82db142205ba16dc08900a2007c13080a10112010c2298395013613f425d80d5089e2adc05b42618136007c26c84df04c20b4609180b884c3007c26d84df09ba151c050809701121554984816f247616641a7835101561c942d98580814302243b4801f0112025c224813f0232155433f8043013613fc091842700da12bc8fc82f114d616545918a9e8137022400f80a10892010c26c84df0172007c04480970142112409f804301361dcc02991f907ba12bc036413f8086137c20340a18136041404b8089003e155c2aa80a10b62479c321925f066a035409f804308a6113c22a896b072a184c58c858100be2094027c04f04e63f84392413f812e026c050801f0b62497c06a83b481430f7c04d8089003e15541f687c90142113c029804306fa220c26d83848143025c1f680890c6e026c05090e71691028604d83ed0f920b6c04b89a30182022419a8e3d003e42dc31b83df0aaa165c96b86130bde12c40218453070602841fe865d0b8a04fc120854d0786206209fc5c5012e007c85b809b020a0224080813f014a098400987cf05a24b242f68569104d0b4648a892b05a223f2050c01f07da0cd404480971c7a165c309855513464b5c258804308a6160425a84b701361f2416d90b7030a028404f8051027e074c1fd43ed8136025c04481010aae155432283271c7a0fb40218453089e11541c184870142027c0bf80e70591121e0448097064e38f400f90b705fa1dcc080865d090e05fc0528fe104e5121e2aa8455089e114c1c1818501460b2497e8fac880f02a4053824104e50fb604d8773012e007c2ab8645064e42dc1dac4d90171026e04b855702de48ec1938644812f007c080808900e601c404d8097076a137c26d91e50126101c31b8635007e0cd426d84df09ba13642618185017202f40a490e700a601442a08035241a074c14b80c10962121c40e80eb07da1afc49f89690bae253a1f6c67b02f203ac35f86c50e92140c00e856f07da28d44834503920a246c45e8a8b061e0b941a543ed87da00742b78a351215121e457889f114a205445188ab150610dc28f87ca880f0ed400f809b012e0cd45d584df09b202240398557017216c42438053228a190a1dac01f013613642ab84dd0aaa0ed42f184df030a101c1ab8abe880f007c04d84d9076a137c05c85b102950ff60c2830710f90ed61da808900e6025c31a83df066a0ff41818035150a3d221fec01f0e16026a1dac089003e026c2a384df09b20d7c056921704e5025e00f809b09b6155426f84dd09b20ed413980970b02293c392409781120ed404b809b00e601c42cc85470b650ed6044807300e2166400f809b09b615542a3867f09be137426c8101059209142da83b18a8202f2164c5570c1616641ca8555030a16041da409b811201c40398101003e155c2aa81850086114c22784550136025404c80870d9e0e0c1ed83b107fa039c38089e3059200d419381690c7e42bc3f442c9803e155c2aa8653059218fc31e82f70b7a140a1fec5570aaa06142c0860b076b074c2fc88b3113622bc59e85f31edd0ec60448073003e010c22783db08a615541c180710d9e021c04c8095013611542ab8185066a184c96b858103a60ec406a84b502c6140c1da80b71472190c181803510fa0fee32e85c50fa229121dac0890086114c2aa844f0706155c0a58301017a0c242f2848887630614044801f0086114c2aa8455066a184c2c081d3020212ec906918b09fa04fc203818506ae21f40828453089e1f24412804f8aaa1154227818508a616040e98383030206f441f88a3009e224a0dec5550b020f0c0de932e830306142aa858103a61db459e8cce827f00d40bf82db025d0226080801f0aae061409f818101aa137c0218089076a0fec04384bb097e182c3338335241a04148c580b307620ff403e84430ab20aec0e880b1248208ec02d87c905ea25942edccab196e096466b45598166041400f84df005a1bcc058835f06ae016c3e481ff09f20bd44128ad90efe193c3f643fd836a06b41af802d0de50ec622383b087f7022400f818109be0354080855707fa268c30584bc876b022400f818109be010c06a813f0aaa160416284470b4e) (ReplayFast.packedGroup 6 0x27c02b840708aa0f4c12285d7008616d426c84dd09be161c11bc1cd157d06f6035891e80af013c0408d2500ae013c0408051046d027e02b804f0102014404f81bd046f33f416788bb03b623520dec04f0102349a04fc057009e007c2aa84070bae08dc04f80e709ba424c31983370b0a090401a409f809e007c0288057080e175c11b81bd048215542c0818503a20ad40e980210ab2027c682455986fa02f20dec5550b020e540eb84070102155c0c282a50f02193c163924b01b600bc9538a810b6227fc46b81bd112908de00f8057009e101c2eb85570aaa06141a6835906ae08dc181863f0c2616040e88558846f0d5c00f8057009e101c2eb81d700a2155c2aa864f0f0e137484980430c7e191411b92048f0f0d5c1ac8555030a16040e882a50f0318e40c288d51fb60924714477380be020420382f519111936040805f1692101c17a876680af013c040801f0aae193402b835507be18ec3518043089e1afe2038d4c8d47137426f860b01b6318a02bc64d00ae013c040801f0aaa34fc203844f008612dc26c84df0f59193e46888f300d621b2326c057009e0204326865d009e020402b83db0c9a0b5c1a789b306520d442aa838300a2007c2ab863d23d202fc0a580bd00ba137c0218455013e1c04164464d80a20d341ac835705fa0bdc17d805f19aa0bd40548b49014a02fc2aa801f0aae08dc31e8771212600841628559854a3d9a02bc051009e19341ac82fb0ab2015a326c2d7069e0d4419489b30c9a156400f855707b647a432e863c8c9b013c0408051017e02f40a5855900ba114c81b40578102017c84f840705ea322a028c01f00ae01442ebc4db1e69162613e827f1afd075e438890900d6234a02ac4dd00850146564805700aa027c028801f008613645a7405580aa015c53081d71592015c04a8051076e007a0ebc1d70431015656480570aaa08f4027801f091616241e980ab00aa022c2c284490b2e16f62d88101112916c608088a500d6218a2c4cac900ae0144027801f06760ede021808989b248ba02ac0550aaa0e0c11e81e9030a0f4c0558449072a165c044408b8aaa06140e98b3901ce1602044cbdf1a16346c6978d37035e46ac86f90ea80af013c045820500f2007c02b84db09be00ac2aa854709ba02242c38537076e0f0c82682a4878708345ed43b7803e015c26f84db0056022429b855509ba161c61582a5003e015c26d855509ba137c01580890b0e151c82643ab869e2afa045c01f00ae136c26f802b0aaa151c33f84dd09b2130c564803f009e061404583ab03a62ce44fb8581069e2c8c32588e70fe2235c46e881b11a2006459243ab805607a42ab8555030a161c29b83c3182a312400883ab04662c4c10c85b506560ccc031860b076d0f0e2aa8587021a08cc2da82a587862cf2045c01f00ae136c26f802b09ba013c04482a50b12022c08683c30b1e01ec0eb4589803e015c26f84db0056022429b855509ba161c2a3867f09862b2401f81e9009e061460a8c4900220eac2c4807b083e31622c4c233030a449c0fd43ab830a15542c385370056305403c87f111ae206c44a8bdb045a00ec83b8f7c854b007c02b84db0aaa137426f802b0112161c027840100f6075c44a8589021a026a0ebc5570dca4d0c3358b230b25043646b88e50ade2252045c8a5112a163c59e408989b613742aa818503a62ce42c083571641015e0c2805716460c1c044808b223e06142ca80d10f0207ea07ec86b11c61fc447488d711b22374297867d099a0eaa045c01f00ae2c8c2aa8089011604640c283071fba1612045c0890ace015c1838b23009e061403d8219080e342c68d8d27142207ec85f835f047604341488d5104fa1fd4489883b1135022602b8307030a3f7450885b10116007c080802d03ae16c404585bd0202010c564805b1626015c5918307005a00a42eb801f011202c421683db00b600a4009804f00f200fc8c582d7015e03f40788035051e087415287cf02ea19f42f68a290d5a1a7c7fc81571232240436a892e8bdb1fcc4a88ecc811300b404480288baf007c2ab86350086112c02d8089016211aa2dec01f023200b408045b18116015c5918ac9009e007c2ab8a1105721b942cb85951f96046431a80d1005a2e1c22e84430972016c23580b10a6e419215ccc0500f507de0ab8661111a17cc438408b80ae0c1c5918ac9007e06143f6911f115a1104118804f10c62254032808b0d5a3fe483781f70c6e18d444e88ab0a46045469041f782ae22ca02bcac9030a010c02b844d163e44ea02bc043159200fc027801f0aae155450882b900ae1564221807b0dca165c2d880e70c2618fc51181f7005a161408281010c6622c441f85c514c916c62218597030a2d4404b823b136a074215ccac91422010c216803f009e007c0c2805b060a07ec10e835f047608cc2de82ef0c260fd415c42ef8aae18f43ea863e857316cc03c85570aaa2da42f282b90bae0bbc2d8894f11e215ac2f642ef9dae222c4c0880511f6260c0ba831d0552022c17792b28b63155c2aa85e50b6223f42b58d448b6317b42b588070b62261a2f6c1851a46341c12c8d488baf234447387f10b62236215cc5570aaa17942c48b69012e046415c45bd809e0614564805b060a07ec119807904760d7c10e8a11008600fc00f87810b2e16547e58119082a)))) (q (q (ReplayFast.packedGroup 6 0x16ce327907f170e0e94070805f0c8a0ae417a83e30efe1a742d94645854a3b5c327907f085a11241bf859700c60814322827984f20a6c15489148c8b226c44f8863115e22ac45284d302ea0c6428790b484f30e940c2904b0b461e8c33a8fc10c8a1c2c51a89f304ea09e474e470b9172062447546459c5206ec3224675830a2b2c5a1464f805a0a8404c837e8583007c04f84df058200d402180210cd60bbc19286478b2a18b622385988583024c04f80f30581181e22a844d0b1a1dca177c5570c250b06010801f09be2e1c0c080e7097e06f62ab8a5a813f024c027801f030a036c04f8abf09b20606010801f0aae2e1c02184bf20fe199c90c415b86120bba04fc0e70581024e010801f030a024c1a7866b065616542cc844707f9024e00f809f138e024c05e409f805e43f49104093803e1364493802100a2013c3ca80b7013e12241aa8465037a0a4414983570182010c1ce80930b2e056c815844f00f5024e028801f124e1e541ce8021012615542c3804f030a115429b82b9188e40ac2038bdb179a2f3c5f08bd517c60e7c316415b80a2007c493839d085a008404985550b0e09ac027848b0aae1dac1528597074a19741bf82050c86018c04a82d7020a056c4498a9d0301056e0c2904b0b461e5c83786450c0e23cc436852d02b5181e0c289a70c0e1a22322ce2d1c661be470b4607831209643d38816873b112422184470ed506f6010839d14e5027e00f80210126155c2aa89ff013e181c1ce82ee813f12e400f4093970e12b425782928043024c1ab865d01260d3c00f80210562493404f4093803e00849268057037a0d441ac875701ae197404941bd8042155c0de80350646184e32e863e884f151c540828d09710eae2978160837b008402b801f069a0a3c06b871900420d3400f828f01ae027e02b809385de02da02bc01f0aae061492582ad24de0d8c1348607060618fa010c051003e06140108119013e015c02e84490086136426f8093017a2afc92582b5254d024e00f802100a2027c02b805d0892010c26f805f01260c045d3409380ae007c010811900a2027c02e84490086137c8f280930236013c06d84dd00be15541c18557037a00d41d58541056a050c94c8771054a207457886750bde12b4254861304e2109c43b80c31209184e44d8863115e030c3cf4427830a0074607929518c90eae0108051013e015c02e801f089208de3858042837b015c00f802100a2027c02e84490086137c26c81850755046e03a8218821321b445b884511f20424575405780ae007c010809f00a20edc22487c680af027c00f80210232013c0c281bd00ae065c0e980fd00f2046c394901521260d441ac865d05dd046e00f81190aaa0d5c073814b0b0247c4223842681fb061411a81cf069e085a02bc1bd0aae046c0e58057003e06f40108119030a1554028809f046e112401582bb088e046c2c090930a8e004c027807901e202c432283890c2603f2322c01f08560d5425d4613889201e40c28cd51a9a10340f885cf841a386a206c86700ca1fba08dc1bd003e008408c818500a2027c11b844900560aec02781d106b208d40a5864723e2335469f811b07f322d43f8804911b1046e0b98185041a3a9c08d8e1a846f046402184d909be00ac120823714cd06f600f8021023206f40ebc02d04e6112484541bd803e008408c855503ae06f426e86330086111c2c241bd830a007c01081d707f2046402781bd081a448c04b440d8aae015e02b8216837b007c01081190aaa161c0c281d707f2027c1c18051009e0d441ac814b23e206f410c865d05de46541fd8087081a02c4286877f0e421e6449880491179143644f8893114e1fb4451804907010fee02184ad08450fe622483fc85ab13641fd41d7813e007c0108119009e0d3c1af835701ce085c0a591f1247206f603c8427088e025a04fc01f004204640278555030a110c33f804309b2137426f81bd013e46441fc83d902620b5455f80bd06be0ad44fc82170b6a09cc0568096813f06f400f80210886010c26f84d9030a014c55f804f069e0d7c948809e837b007c0108443076d027e00f8557243615241ec8675228500860278557004225fc02bc34d0cba4d0a010c04f0102015c81c80211a7d008e0c28d0a8043015c81c8ecd009e075c20380570102061401082c3049204a4327924b06020b1c1348143056a41440524021809e075c203805701020144010886b11b6235418c81bd013e008c14b82991366193a0dec051116a0874113822b02fe225447183d3039a315204fc8b505e60bac473913f0c9d008e027886b0a5a05d400f914d11d2498431b863b0bfe175c47388e111ca235c33c850d0862134c3964021809e075c02b903900a20c5c04f802110ce087c011886303423a3a011c051009e219c203824102fe0a5c07382bb056a2234408864f0cf605e426b82eb0e46420c7fc87b903ee224493086370bde425c4474021809e075c2038057010201442aa818500d62304011895b037a05fc07385cf004202ac0e984530b010086073895d004a00840e6893501b620ac2b480c31b81173e2aa88a50b0606842e78e9a837b101c0c282412496229432781a10312386a011c04f0aaa11541e982450b6a05fc07381cd0b0e229401181a101b620ac0618d7e813f06f44394057809e020400f8555030a) (q (ReplayFast.packedGroup 6 0xe7c8d840eb80b20084028801f01d6041c1aa8043021e1dec471410f808622d408788db078e112446c87f100ba0b4a087c59b0086061420083db0896113c1ca84b9097604dc8aa81d2820f01647a440eb80b20084027801f0aaa061410c823501fa085c1a781d100864b2c0438099005601ec9568fb280b3013c00f818500b203ac02181810892111c2ca8235205640a40e881190042007c5c3802b026e3eca075c059009e010c2c98599030a0604312902b25e90166027801f0cd6199c5d8804300b208d48ca821506724b2c04382bb01b612fa02cc043030a01642cb8c7708a211544da92f480b3013c00f80430cce2ec433581850232162c2248443082a12e425f80db00b203c48b2405980a20174010835900b2024e920814a80b30d6410e804f1762036c028805d008610b401085c5030a0bd451e82d708fe4274078863503a6159c02c8867108222ec466810703d901665758aff123624841c0891c80af05d40bc881080430164049810f00ae008402780eb02a6062a087c34d02b503ae32e801f09be136404980570aae18fc13780bc8127015c010804f003e19ac333809306be0aec15a80ea8127007c010866700ae061416a8092813f027c5ad85c711f9024e0c280430616024c2d581d3046a043c2cb422b81ce443a075c0eb0ab1054e021818102a6191a0c0c4190b4a0ae20a9c3252061016602b818104de007c04480b700b2015c010804f003e19ac3338153008501660288057057628cc02c8021003e0224113855504560a04232837d1cb61224355928f20320e0a140c557228108ae0278021003e022402b82bb14660ae411385572282061487d837d01e21c740e94227817202fc15b89b28303007c0c080890317015c010804f003e061402182ef069a0d641ab80eb156207420c0c04f00ae008400f866b0cce0edc0a9c1850a8e03ac1af85ab046a0c2c2cb81d3021f046420a8fb30e4903ae2a392d901260aec06d82db170e12fa049c1850616074202bc02100a2013c00f8557030a024c925805701d609a44d9834d05c20c0418186430c7e199c849810f09be02cc02181810182062c4408863111a21c444784cf0a26171c14d831302a615ac445418b885a04a40c58313044e22bc44e883f1162229c08385c71c0d089e18c817505820a6c179822720960a04464422782ea089c34c872306961e7483786d7045615ac2d1422b90b608ac49443138b161634226864c85e705d4160885d119625a44958987044e144c57a42c18cf219ec4c3422b820e05740ac853100c6076490182151085062e0ba88b9122a226c48188471216089c33d82a90626145457a4181803e0614027809300ae03ac2ab8269060626cc32180210c7e199c08784df069a492c16d8180821f036c87d8abe81d7024c0c2805724960084028804f003e0d3c14b80e7056e06f406d8273021e0b6c4fc82c101d622e444d85e110423efc1388c3d185630540c5811081d705d4028831905e2227c44988af102a134c33d80c301d61b14115834b05e60b944588637113908ae115821f115a163444a42f1830a09c47b680c30d1220d4413827f04f6215a160c2b701b6218c160887085b7046426d85d7008601ec22891cc85830adc40889f910ee09c400e8f6c821f024c00f82b704e6013c02b80db0042039c0de8297021e14cc1608863111a224443888110be614ac18d866110fe1f6c08c86c125c621da160c2b70a5a14bc4b088b3123220e408c80c313f2337a087c093003e00841a781852496043c03182150b2a166408c844713f216da087c09300ae0a5c07382b705820d5c1a78557021e041416b8af08583024c15b804f00ae0a5c028886710c622444388811044e0c6c0bc914d05e644fc447410f821e057c93983191231043e36f86e30d821f7c0ab8989123220e406184d701d5024e00f809309b60464028804f0086175c225845107b6043c13cc1851379091e0c285da821f21b445b87f311f623cc47880670a2d027e2e68b5a8127007c0c2809f06be024c1fe4109916a0bac4684093813e0d7c1a8809300420144027801f0916155c2aa842d0a8e41fc32785ab0d8e2e1c31982a506fe06f412384b9040a27fc084810f04f223ac47787f3003628d213cc18505d6269c2ec88bc821f2264175889282130e9413c889b1132227c43188af0fda267414c83192261027e049802100a2013c00f848b0aae155404f84df170e0b041a682e106ae060402180c1085a41fc4cc81bd0972193c4ff85b305e20a9408484490b26165c102810f0c6a09e444d8899113e22bc458889d0492134c38b4279854a3b5c13c410f889e15542ab89ff08d602c43224109854a193c83f801f09be2e1c028804f0aae061415c82150b2e110c02e83b508d604c405882f505b6043c084818919510ed6028805d009e007c232850d09f2121c390841d00ca21ea178c5b3013e0b041ab801f09be00841a680430c9e2e1c049907f133206f425c818101820144027818508aa113422382b9042a1664203860708ca13f431a84f90a760bc431183b5179914ee44d889f10c622bc45288b10fda0c5c269867b0a76433a303c55708d602c43b945b38aaa155c010801f013e137c5c382c10126010c83f8999037a12e41ab834d13fe0d540c080c105c20144027848b05fa05fc17d80bf08ca18f42d9858b0c0d) (ReplayFast.packedGroup 6 0x194c02784df00ae17a402884db0a8e19fc26185c501d60ad43948089002600ac39282410ace160489180350b160c3412e82d703ee0c8c17888bf10f6253c4a9891d043e055c33d830285e30bc44a1898905e625b2178c67705e221dc45e893f1236055c10f830385560b947fd42f185e2223444082f385564bca178c6770a5e055c80287db12d21ee4155861885af015c4088827105a273c41c931b1051097602983fe83ef06f407786bd0d8a3fe43df81f70c3226220dec29d05562452075c04f003e016426f805709b6137426180210b8a01442aa81850b0e09cc07584ad095e28dc149821f037a3b5c152825d0202218c457881511360c74155861901861f046b482d383de4392166c29310220bc4410425d837a016400f84ad095e137c13984dd0aaa155c01084d90bc6014426d84c30b8a013c2ca8637103a0b34152889f115e097445642cd852615542c382cd003a3efc140c2f110ed06f602c801f095a12bc149805109ba155426d8587146e137c13985470cfe16bc2db82df048a0fdc29b805d0d5231a472385e1113503ae00f805909ba155426d85870136137c2a3804f01d60a042db824500f201b41aa82d3037a3a92169c35f06a2007c02c84dd0eae3e5c1484281803e016426e85550aae008426c85e90bc6137c02785951f9619ac31a8b450982036c156829081d7007c02c84dd0aaa136c2c384df0042014426185470b8a16bc15280eb1126227c4578815115a087c12ec2ab087a1a12075c0590a8e007c26e84db0aaa161c2d784df04e619fc2fc409b8042155c00f805909ba155426c85e909b6137c027809b01d6018c12e82810b0e09cc1e982d30b2e16c2169c5550b0e239440d88d70f062252140c25d003e013c02c802109ba15542ab84d90bd2178c329809b09b6151c0c282b50482074401a858126824ba212ec01f00b2151c027802109ba15542ab84d90bd2178c329809b01d6018c26d867f09be08648158e3d0d0219ac35180db06aa06147208ecb1de63a3438f8db281d7007c0278059004213742aa855709b217a42f186530136136c2a384df01d616042c389f904864ba401a866b0b32152c10986a306aa34f2075c25101d609cc15a872481d706140e980eb0102081491282a518d23a646528e4e81d706140e983d3054a351204dc4db09be13740c2807b005615040e985370136101c5ee409b830a136c26e854103a6151c049d225010f0a94634405980a2013c043809b00b2024c1ed804308aa017455980e190ce230403387ee81270c0c02cc0430136016400f830b251e0384049873107723eca049c05101360c2c04380630b2619ac1bf80e108960174947804f01d6449c02c801f04ba44e4049925884bb038404d830b251e021c031804f01d640ac2c9866b0522008400f85570aaa3fc416984bd01b6097404d830b01c2112c04380630b2619ac1bf804f01d6449c0288059050204a431d812a85030bd402e828085a7026c18580e10896014404380630b2619ac1bf805d009e03ac89380590127024c17a8a3d05030b5c496409381260082070c09b06164a3c0438063009e03ac81585930cd60a441bf802100a2016400f85570aaa0e542c28457097212fc1a5835508f6036c070825d815e02c42f4409b810e018c140805900a2007c245811900861124221805d005a026c10c82d28137155422184470b0a11240168401082a026c44988bd0fde2b7c464409b8aaa1614016805d030a38d404d85550b0a00b402e889f0fda09743658085074e32c204dc1851c6a15541c1809b126210243fc409b830a4cbc71683a1073e07c45e1408785020164028801f0aaa0614043811900861124223844300ba00b42c283830136105420c82d585de0b6a04dc555088e1614224802d05aa086444a88e311ae15b404d42d58aaa110c1c184470b0a1124016841306b60b54449879911790b56016805d030a38d417988ad113e1fb4451825d074e01248d74087810e0b54185c28100b2013c2aa8043109e112c227802d0b0a01ec080821911290bce54e876c85ab021c140805900a2013c02184550542113403d821905a9021e04382f30607113402142f3810e0f8402c8021009e007c2458555251e164c021866b0896113c1ca864f0b0a0ae425c834b08f60a945ed8d3306f234b2043c059009e007c2aa82f305720c0c94785930086175c043858509720c2c1a583b50c6a0c4a1dac021003e155c2aa90db0c850d2e073917886274274010430b804218ec84e4303809e0bcc95482b885e70164179804286030c9450242f380a2013c0c2842d05e64a3c2c985970cd640ac8938e3d052201741778867118222e429685430ece0c6437082f502be04140a542ef85de3422179c5550542114422a85a7072a0e0c02e82c185820b6c177c1f119110b6e0c28893117a026c311933e85ab0174169c895116a236420487f08503013c102828105a6020416a8597008611341ed8d3c85ab013c10282d301020a046a642d385020814027804306763534027833b082234f2160c1851a110a06102805900a2013c00f810f008603ac08c8449088e110c83f805d0b2a3f2c0278051081a00b410280210aae155410681d90d520fb429b863725e22802075c59708aa101a02cc0eb040a0164027804303db0cec0c5c10f1a99056e0c285ce821f083475041078742))) (q (ReplayFast.packedGroup 6 0x1bcc25a876f1f1201144d841e980ce165c3bd40678292007c16e8185123e115c1ed83df00ce235416981eb07e207a436d41eb803e155c2a7850483d307a481d83db030a0fc4227844b03d61dba169c18521160fc422781fd0fee22ec0f5c06905dd019e22b83df07b6007c16e891f0292061410c9127223e22ec033859303d611348454067803e0b748c688750aae061419985051c7a277c3fb835300ce0bba0f5c01f05ba248c8c6887502ea0614893911f117619ac2ab892f0ee619dc19089030c1e038c06485f70cca360c6b787e103d609b41694457803e0b743b38875123e052422b84df0a96010c32688d500d634fc26f80430aaa06142cb8e5b18ee1134228889d0542188c1c1839512364cfc5ed464d90ea247c00f8219205616348e98333125217fc71e833912560b143cb87f68a97052400f82dd123e1d9c43a852d125e1dc419082190b26198c3ef86e30ea20304815801f05ba0de403387f724220f4c51990fc88af007c16e876710ea1d4407184570ee61dc222bc787003e0b7448f892320763c6c1c5891b02921d9c3a880e3056221d42aa86011256193410c91272422472c2a590330fee115c4948797913a019c311856b236119360a4801f05ba247c491903b1e360e2c48d84e91d1a23543cb864d0b2d1e1e0a487670ea2038c158801f05ba21d45c08291065e1dc23b3c16b003e0b740a4923b125e155c06a80d31246183c48185f71ead052600f82dd02921d9c3c1878b0b321e1c46a8eab0f2f083469f478b8432008464c47878ece1e0c2cc877a8f07007c91d878181ba40bc06d477b8cd6007c1678e0c8ee70864893902b0a96164a3b8c01f05ba247c46a859900d634fa1dcc3b912051dae33582cf003e357a366c6cd11bd1d9e0a4875382d61d4600f82dd0e6e053e43a87511a82053c6dc4751803e3a343358d5f207e340239bc66b003e0b3c6fe4149803e0f7c0a485048e5b0a0c6e94727803e373a2d7cf9b04f608244e5417d803e354a0a4c3df07b605240be8043089e00ac1a9818503fa0e5491e846508fe264c0ea80dd0b5e34141a6835906ae449c14781cf080e3e6c2edc537179116be227802b030a07f41ca844d0aaa02d492589ef0ea206140fe844f072a1dbc015844d16a2074c4fa8537054a01144d88c4e82930f6c00f81850a8e2e6c342816b14a2022423c923d017a12a426e81491c3a00ac32d854107ea176c0e985af2056025a390cba912111c7622787648e2f3874044470b87b64b0c20881728e072b9c02146db83fa22ea36bc5f31ce11b4e2aa85810b0e163c07e811b005512762aa849c8d6f236446e837111ad1ace222841c8d53236c46f838b11ad198600f86608d47138c30e84eb157d1a262ab923108d91a1e00f8506802b155400a46858aae277c25586799326037233acf7f217119ae00f8edc8cc33b741678e088ae3456c2b8465d8c12465c30742338466085c1a681fa8c9b114402146478826010a322c45500f9190e4be81fa8c7f2f5c1068c268c7b1d0c3a9463b9bea0b3c76342ff85fe07fa31bc073005518d611d90ac8c5706140e94625803e3f9a303d02f1352036a284c50901951816257804286274a7c18983968ae7475c7c785728bf319c410a85988bb748a48e986710b2e0d447c344ad83e212b22b9c1b30ae517665e8820d18410f065f68c03237e2f4a1ddc17d07290c4e1dd8042857f00bc0564229857e0c4c11483c10abe0e0a2e7c2ab01d917362dd86530bc916e611a81d08b6708ec8d041b989ae1ee436086bb037203ba09ec4d7027a1b4436981b9221916c61bb841f2192141205dcdf91b663b2c05d8f3c885f42943d890d4871f1cdc3a0839f071a0e3c3c581f70a4a10bc3938511098a44f22d2c9c91995168e24a8fa28abb007c7f2453ba24e408a299c0d502d914c626390028a3f225c44a80048a2b0ad45f345138a5a057a286c4d5099629fa204c2af081113f622780a6823f00ec08f44d3935213462808130899f1d5c8e544ad895a133c54b85cd1535133e2e585c9153112b65498a910b8e2a3a02cc27b00b112762c392ed0b01121e975858088f734bc1068e7688af16a42c1441d89c2010a204c235039d0ffe26886b287fb131453c43f7806e1c0a144c29d05110f660bd899085d30ba43f243c7890a2aba1cec44507390a16142849c83270d040c943b98a4e2a1a1dbc00b0d0d054628f81508067001c01943b3876649c21dac44d21e90eae21f86b68683030495b409f88de027a0a0c34102810dfe265908686f70dac515437986420eaa1aac46f161d0c4e2719304861716e49324303865a4822179c32d14f50bc611c8e7a8453138c8a4421f802229a20fbc01106f5055e2ae929681370bf4970409394621b6a012c453004a4b7a02cc27f1cf1013e01e8df680430cc419580da803f013c04d80210aae007c02c84dd0aaa13642f484db0a8e137c31580eb14c21ca429b809281d7155401587250236163c2c040938a821ca404940518026006400e8a610e521fb2027c09b003e016426e855500a2136c2a3867f09be130c02788b511ca206c46b82ab01d623641fb83ff07b200fc3eb87f1087e08a48e240eb803e016426c804f11ba144426d88d706e2137c40d84dd11ca0aac01085c50aaa18ac3028013003a1ca444a404f813600842ab801f00b213742aa84d90bc6) (q (ReplayFast.packedGroup 6 0x204c010816b10ea05bc48180c3123619ac0f084c109221a2413e8ca31ae60dc448e41e19256155c2f7860b0b1624a411283c282df052400f82dd023a204c03381150232246c26a802102d621d40a7902f099e0a4c301892f11aa17bc495831f0a5e0aac0b784111f8e010c3ed84d90f72248430a8dd90b8a2bbc37e88ec82df047400f82dd0042133c46a829300ce045408c891b029e15542a483dd07062474282846508f60dc4490411d822a122c010814f00ce1004335801f0ed60b3c0f5845704f6431c31d82df081e140c10c81e0822b00840a7814900ce007c16e85570aaa264c02b816f022a1164344846909de328c359838305a6248c43a891d018a246c6d18149003e0b7440980210cd6357c00f8dad007a0dcc21b801f07421a5c34787110d92047428c83391f22361219cc5290996128c95e8777068e1ea41bf42d38292264c010876b0326133c36681eb8cd6007c1678338822b05bc0a489930042053c00f82dd0296141402181eb0696133c1f686cd018a18ec169849712de221408a833885a719ac00f82d2818b031440943ed8042019c0a4816f029e052c02181eb0696133c00f842905ba1dac46a88130bde155c2aa83c10c1224ac2c5866d12520a3c11282ad055e0f0c44e8583123609c435990bc878710f42b491dc878306141c9c0e708cd0d2e2ab818524f61834073847c83d7007c0b781491326008433582dd0526064c3b589031246126413e8dd283273e6c104882e82df05244c98021029e019c00f82dd0aae294c1cb82190566468c337829305061dec40988d51f361242010c1490cf2053c0338021081e1812010c14900ce0e4c13981190916053c200855500421124223814b0a6e161425a834b054a30ac62783c3146a431a010c39300ce05240f580db02de0d441a7811900421e0c0218715085213740c985948727019c0a481eb01b605bc1a8834f023206140e78769005507ae03381190916053c0a4840103d6151c2248447081e052c01584b507260abc80a835125b10e4e015826b0aaa161429b9193054a30ac62783c3218d07ae033802102921e0c0218685095e12c426c84290b2a2e2c0a78067003e14141ee804309ba0464148834d06a21c5c0c9c1490aaa061401581cf0b0e16da010c14f0292019c8158203004205bc02180dd01b612c4148414f8292019c0a78193231a1d4c06e902b0042036c37282910c060e720c9c14f0432019c2c7801f246640ac0a4866b0aaa07ac7468193231a046433f83ed00860e4c26784dd01d616043948a610a6e0a942a78e4707822f645258c0683273a3400f8067029e48cc0a4866b084a0e4c4c9839717020a4c15985af050636da0a7c14900ce064c746814f0cf20fb6302842483d7019c00f8557132a4a94212414f803e0b740338193029e07ac335827b0e6e240c1c98292818b248c06288748727155c2128503171218220f5c01f05ba1dac46a820d19d1053e0a4801f05ba48ec3c181eb0ed6053a0f5c06703260344036924f1d1a19ac00f82dd04f607ac8178737120507ae0a4878300ce48ec33583970b5e0acc5c58a3a8327019c0a4866b003e151c224844503260e4c3c181eb17060fb47c6854f0a7216bc746454f8056007c16e876b17fe152e409891b00321fda1f6c14900ce1124222802b088e007c2aa839d0b02022c1dcc537076f0a94638439380ce111c2ca81ea8673153c22b41eb8326019c224854b0cd6007c16e82cf0771064e0a480670892111401584470a8e15540c2923b02d605bc2ca834f06a20cb421581cf243a161429b8631054a31620a4c067032648ec8c6816b060603549588149067210ac22385948293064c91d855700ce05ac06a83030c1e4ac48c681490aaa188c01d839303d6010c1ee84e509d2289407c83e1070a37cc6f783b718110e4e2088de3003e0b74106877b11a9064e1f683930292019c335801f0aae155410c92330406163c02184df09d213ac2c086091702133c0c989150506244c48285691c090fb61c9814900ce188c330801f05ba23541f6820d089207ac34489250086378426f84e50b95188e0a4801f1a01172e491845b1241153e1068d008a97007c6fe4457803e379a1c9c01f1bfa0526033866b003e0b742aa82cf02921a1c19c84450886246c1c1891d072611c442480b1174624821dcc21907da34fa1c9c06702920ce4223923b231a05ac181859501aa4ac421541498cd60b3c033801f05ba155c2aa814908b2277c34480431946111410184110706247448d88d508f60dc449084651246131c1dc866b059e007c16e80670aae05244ef8043088a246c3448ca3123a10442aa83830406235423d83711242119449184c7088e24a422487f710ea0fb429484570a96159c8d783e50725152e8c4899888af246c4948555125616042b48d46829319ac167801f05ba155c2aa85050296249402184c309be13942758923124224ac22d83b908e2212405781490bd2172c7b143b98cd60b3c00f82dd247605ac181892f01820ee21f8c0b112410ce6021842509be13a41cb414b803e141494e414991da21b408a88f880cf052439b806682930f7c0a4814b03d50b4e1678e0283d3231445c80c910d1052e1ef83db00ce052400f81850a8e0fc4226844f089614140fe8b01072a18ec0f48219224e40ac8c685930296474c19983390c9e) (ReplayFast.packedGroup 6 0x19ac0c2816b04fa09b40d08fc7113a1f6c3f085fd04861ee4872892b0c2e18542b3825703a20ad4476416b803e046c4d48051002a1664010841f1d19005608d8331002a03040b64015803e0b7408d802100ee247c03887f7086a018c00a8629144e086c40980e7113a24ac1168996802b007c16e811b004201dc48f8071135224bc0318903172a05ac0218bb9123600544918665233a0d2200ac01f05ba046c4d4892f0636035400a881282d7007c16e811b135224bc18d802100ee247c03887f7086a05ec29580510b2619dc0318451089a246c1ed891d0d0e2494285840b0a62135449180d51045046e00f82dd023624bc8e9801f05ba046c497887500a2008433588d5010201e419d841f0b160344343922d0ce224a4261892512060d3c1a882250a4604741a080c30eb2137c411411d803e0b7448188d5063a0084031866b030a058436f86e10d821c1c107826d0342227451981cf158a204a08dc01f05ba21d401080630a5e0c8408d811d12060a4c0608f30823b007c16e8875064214bc01080630cd609fc798411b803e0b7443a83210a5e0084031866b1f8e1f7c371837901820a4c481827b1d610146010801f05ba0144491811b023a05ac337892f02de052c48180e30bee37320b7c01f05ba05ac337892f00a2248c0b781dd0bee039c513890282df05ac00f8f7282d717bc00f82dd023a014401080630aae06140b5860f0c12052c196814f01a6204c0b793090e72192c3fb889d005224a400b8c2f183206c48d8416f803e0b74010811d02d624bc0288923123e149403188d500fa0c7c7e387dd0eaa0d2448d845320e105ae00f867314be4cd208ec0510042007c2ab811d02d6468c30792330ce60cd419d804309d60d2a0b5c01f05ba0144491811d120619bc49785f702d600840b786471ea505be00f811b00a213ac06f8dd282d7007c16e811d125605ac41180511246240c2fa802102de3d4c07a864683d7061472f41e18cf6096412a92b882df007c16e80511246047448185f5023637320b5c01f00a2046c07280df1b9d047608d801f05ba014449180210cd6061408e807700e60cb40a788d50fee19cc0698223125e204c33b831f02d60a4496c80e7055a2274014892b03ba23b400b85d104aa30720b5c01f05ba0144491811d029e034c409802100ee23541968673125e0c7c29380730fee088c03185570bde468c159891b087e0064352808c823b046c00f82dd00a2248c010806310ea14a408e8673125e0c841bc86e30fbe47040afd1090525047600f82dd00a2248c43a852902360084031830d065e058449786e30fbe4d1208dc01f05ba014449180210cd6155c060811b04f6240c149811d029e03140a58995234613ac1ad8f1b092e3cfa0a7c2930aae4834196860901ce0a3a0a5c14f0101047600f811d02962b520a7c32b12fd052e060801f05ba19ac08d827b12060a4c02880210aae191c8d180e709d60a3c19680c4823b030400f82dd0cd6046c13d890305260144010855708d2047432384e3234504760a580208237030402880211d1a046c08e814b87b61c745ca411d80a2155c0608e8d023611a400f82dd1246008432389df09c6204c8d180c70526240a08dc02100a2007c16e8923233e155c0c284990296010c8d1811581ce1a8a028c01f05ba014446a80210aaa0454021811b08aa114c04c80fd113a1614080411b803e0b7408d805111aa00840318b9500f61fdc0b481ad01aa192c139889d102624a400b91b10ace040208dc115008610b400f82dd00a2235452f892f0cee0084031864702321124223844307d6141c48d87f71252247443a892502f608c428583210a5e046c411811d20ea417c356906f02be11c442484cd07e1047648e8185009208cc45d411b82f6135400c854520ba280a08ac01f05ba014446a8a5f125e19ac0c284c309be137426d88131256246c155811512060c6c00a811d02360fac36987f7005621d4900801903a6030c152853f17d1047600f82dd09be204c02888d514be24bc08a8903063600542ab84dd0c1613640108b9518c64c24235897f0a0e0d3438b83da822b007c16e805111aa0cac08e40518042018c00f82dd040a014481789ab125e21d403384c309be1374409892b0556045414980c106f205262bb86de822b0144010820513560204033811d069a007c26f84d900f20cec08a411d89b2137c08e8b8b051d047626c84df09622e3208ac4a907f614141ee8e1d017101460288ea080cf0cec0214051803e0b74028882312060814010866b04f60684393889d01aa0aec519807880a3007c16e8903062e0814010866b0aae06140728179053a019c06d81690ce624bc33b801500860144750850704fa0684492889d0a423d4c3058e49040e3f1c3f090e505c207bc2d988ba802b0304335801f05ba130c25784b109b2137426d80151256246c2f981151e763c3c14e83a1073e14fa08ac2891cf20e847434067803e0b74481866b0e4e09ec7504051a586104c227807c8043007c16e8149004205ac08e881310ea05bc48180c300a2086446a8cef041a3202028c149003e0b7408e8813004204540b5887502de240c06180670232246c0a785570822010c26e81e111aa40ac91980eb00a2182c7238be883c3007c16e811d022a019c0a784110086136449084dd0aaa046433f82df0292))))) (q (q (q (ReplayFast.packedGroup 6 0x1c419586d30a6e0bc40a74175852617bc00a88d711ca206c03c87f10556059c21f8019051e1d14157810c82df018c00a810500ea01cc05688d711d221ac46e8129007e014c93988d90d6e1b7421b85110e920fa20b6c7570526180c0b085ef003e40bc0318015020a061431b802f00561f0c15781d108920df4472881b11d221ac2b39043055649cc52e861682c315540c284df138e0ac40218099088e419c016411d8586031408e84df0c8e007c78d411d8586031408e855502c2010c3238419088e110c224838302d609ec75d416b805615540c288d3120a20843fa80fd0032226c2c2933f189d058616180c5023a061426e84d9025a234c482882100ea1b4c01587f52402074c00c814f854a313a096c11b00ea01cc40d80c310d5047600f8dac823700ac08a8537076218aa08acc3904f62fba062c015003e467c1ad8417094e140c28084df052604c403b80730c6e235c40d88d30fe2006472340718aae182430584b10f850056330801480a304b406f4021888e191200ac021003e0b742ab8051002a031408a866d00e21b3c021811b1252162c040920d0962177c437411b803e0b7400a8557018a014401080710d9e010c93d89210986240c46a83170bde018c335859b044a165c20f8687124a3a3413d81a1113a046c3fb8073048221d42918161023a1b7c07382b50f7224ac6ec88ec8237007c16e80c5120619ac028802100e2166c2cb841f0aae005408a86cf008649ec3438e8d04f6249433e89210cda17bc041817b088231841fe84b1124501c600a8051022a19b400f82dd018a240c01080630cd6155c2c8858d042224a433e811b10de039c01a82e1029e177c0b5807100861fdc0bd816d02de227414d869904ea05d42b6891b089642220bac66b003e0b74062890300a200841088015022a19b42ab811b10de039c01a82e10b1a24a433e814f02d601c43fb817b00c605bc44e818520a61e843d186b50376417c01f81f10db505be0c281d1202a159c374416d803e0b740108051022a046c2c8891f124614942c689290866018c2a1414f803e0b7402881150b22247c08d89230a4a00542ab80c50cda21bc481802100c621d418c80c902c21b843aa83491236139c27a411b803e0b7402881150b22247c2c689290866005406289030bde008403185ff12560a7c08d887500f614b42eb891b0e12451c3da411b803e0b740628903002a04542ff892b053e01442c8891f0b1a24a421982050cda17bc01080630cd606149068b3302d601c429980c115aa1fdc278881321023a3426b8e4904ea07846524115803e0b740628903002a17bc02880210aae24bc307860b0cee045418d80e711aa0844109803505c2046c038853300ee1fdc409891f0b263f242fe889d09e20a743f0822d21c9046e0628557002a182c30784dd00a200840c08042818b00542f780510042018c00f82dd018a0cf41a2811b1256053c81789ab125e21d408a852f11aa3f1c10987db0fbe1b8c1bc80c1051e1f0c158889d0372204a08dc015003e0b74300811b125d053e062801500a2007c16e85570c2218240a792330b1623541128928829f005402885570c22182433680c50042007c16e816d029e0a3c04082af0b1a2274117892882db007c16e891f002a01442ab86110c12248c26480c50bde008403180c1051605bc48d816d02d6037496589c082db08740c288d50b2e088444e857d03a105ae0288021003e0b742c68071125208c43fb40c5802a17bc028801f05ba06140b5892f205e1804491892b018a0bcc9068813051605b42c8858d123e24a421991dd0ace15ac2dc889c82db0aac0bc920d018219ec264801500a219b42f7802100c6007c16e88d50d9e010c0b6891f150a149401a82e102de246c5cd84e10a0a16c449089251d1a116c251820b21ca1dda0b7c52507160d243ba84a482db05e490680c10cf600542f780510042007c16e841f0b1601cc34389290fee249422083c307fa246c2708920818b007c16e801502d624bc300892b205e248c264802100a219b4062828f01ba05b43678c1a82db00542f780510042007c16e85910b1a247c03d8929146610cc44e8a090ad6476a062c01f05ba21d400a816b125e1804495902f124617bc028802100c60a5c15882af1026031444e816d063a23542c8858d123e24a4219869a82db14a40b086df0d821e3a0b5c0150bde014401080630cd6007c16e85570cbe19dc08a88d50426046c4958609135621d40ba852f06423f1c3ed87df1ff21ee4371837901820a3c14b82b1055a1c8c40988ed04ae26fa08dc0150c06197c0288021003e155c08d846d08d2141c271864707b6010c2268592823700840288399003e0b74491865f0a0a0ddc78d811b008610640c086f1123e11441c5891a8237039c00a81850d45045632f80150bde0144010801f05ba0614102831f0d9e166420f8687008624942908fc70fb61ee408a801f05ba0144010841f0086108400a85ef0aae155449586090232137c33f891b10263be478d839f0d75005602880210cd6007c16e8185023626a4497801511aa1b3c2cc831f0086107c03984c30fee05ec111816b120626ac5138923052e039c1568e49125607740f088ec82d7007c16e811b135224bc02880150b32008420f8687124a148446a80730fee088c0bd86cf0086130c18f85950cee) (q (ReplayFast.packedGroup 6 0x112422180150ace072c30d803514da051408a81a304de0bd413c85c0822b11242218015025e119405f804b05ea32dc6488cb304f64152061c149018a01c410280630aaa267c00a801f030a047406184dd0086191c1ad80670832111c221844902ce045431581cf1672186c1ac805d04d2195c16c907904f21fcc55188ff14ea22da08ac5550b0a14dc0ac8175184e15542c281590342045444f839f189905d6482889b0ada244a061c149018a01c4102801f0aae155430587290b0e030c1db816d803e00842c585b506a22cc20acc01f18e1030e2aa80c50e52161c08e814900e208144cf853703de1124039850302b205b444f886301860f5c7cc416d803a09c4061887682b315542c38827106a30dc40a856f1cea0e8473f4149818a01c4031855502ea010c26184dd09be05b43948587037607740f7831702920b3440a41498e5207bc2aa8587002a04140de820710c6030c0a48158840f007414041ef9f7e20820eec5550b0e007c076889b0bc231c20ddc0c502ea010c26e816d0e52137c038806300e614dc0dd838901da226c11081dc81db391c0768c2083bb241448a889b07561fd20ddc4d9002a155c260846b024602220c0c147006905b60ba804309be13740628071040a007c2aa87250c6e16040b68181066e06e62c5866e8303155402184dd09be1c942c0802f0396159c8f2801309b2130c0318015020a0ca411b826f0b8a0ed416b81bd01de1af4362906f0f7e18644c49273111905b60ba804309be00bc06287250396159c8f286370026136426e84c300c6005400f85550ce200d417081b905ee0bf417d812b02da116427d84b7142e0604416809f05ad060600a8105037a0604368814f108d06e606281750086137c0178725039600d42b386370026136426e84c300e208140318015020a04c4094835d061205b422c881d037a06040a7891512161e9448b4181911a21e43d2888e82db007c260919f0a0103160388205069e039c0b780c502da05d402184df09b2485c017416d802a007c2ab860b0ce61b3c20f804309be12a431b84d0818b0474073835f00e2081400a85570aaa03142c3816d02ea010c26c808916ce0afc03c8537024611ac26084212492021a0bac547082e12fa0b6c0e70aaa161c08e816f069e01c41028015003e155c305867316621b3c20f82a5008612a4280813100e614dc62c40ed9c8e40945f440c5823a039c03882050aaa18ac15a858100421562038c01f0aae155406288d700e203b408e881b02ea234c0b6862b03020d3c07382b502de23942c088d111aa2cc412488e90c161b5a0b6c8d70aaa147c0b6801d09ba010c22388e30b0a15b46154181803e06140e782410fe2006461a4175830a0a4c3ab860313f605b646b85550a3e161c086801d185505ae0b789b681db031446b8063002a041400980ed0c6e206c43584d5029e05b4469414f8632030c57190f081db004c0628063002a041426f816b008623540b684470886112446988e311b21fc433e8231140605ec357869f1f861b5409d88d1015e210a038c0710916100436581ab03ae122c20080710d9606ac86380c511ae155408e881b01da1124039804310d61374061858704e103b600e84d50536018c00f87f1087e08b404686b10d8203b413d8c44818b01c42458401003e155c2aa923300ea031486386cb04d606ac016811d1fb2391c30584dd0086111c2c28add04f609c2062c11b09de01d4038848b08020054062811d025a14dc61384fb1f4a30a2096c1850c5608d436980e7039d04764e3812c818b01d401584df0c8e3a32038c01f018a01c408d811d233e3a2208ec01f0a023a24253835a823701dc00a814f026101c6062801511ae047403888d3025a206c0ba835b082e0ecc9278b67023505d66ba8c250186006443580730fe104b600f855709be42bc379804306b612fc1a7841923d50476062801f023a137c1ad8e88823b031400f85550c6e479419d80670cfe3a2408dc4d90aaa467c25b86b71ce5031600f8555023604748cf835b082e108425385030766031492784dd09be4b3428082930c6e47940a788d310d612dc472881b11d2030c2f986b71b41047608d811d030a04b446a816b005e00ac8f28241165e38d445a416f803e05ba0b5c063002a041400f84df0086019c22384430892059c093812111c600b43f882d911c2210c28782bb03460b84537412d830a01dc03a802b005a137c15d823503a2010c32384bf0572085c223834d064a04dc134827911d9046e08e801f0aae1554038811b0a8e10642238443082e112425f8383025a48cc07e860b215e05ac29b8114825b007c2ab88d511ae234c3f892d1022a42bc00c881a823701c400f804309be04b408d919f094e0314280814f11ae206c4698e47003a006444a87f1048240540b7c34f06ae0b620a7c01f00ee328208dc04309b2137c26e8071023a053c46a890300ea046a0a7c5570086136409684c108d600540928088825b010c26c84df09ba155433f8071023a007c2ab85030c1648cc46a88d711a64b44096858b0b023e62038c01f0526271c301814f0a0601c419182d906ae0a3a0a7c5550826111c20b814e823b155416180c5023a0a4c3ab860302c205b40388413088e053e224839d0b02022c29b814e80e305b43ab82930c06058400f902f0086130c26c816f02ea) (ReplayFast.packedGroup 6 0x5bc15a860d0ce20a0c03382f1022e00ac4da8567023631fc0388133120a208400c87f4826713c4099882f0fc620d44118223029104ce2ab860d026600641118939127e246c0a4c2e3208104ce4008951018e365a08dc02b11d623bc40f87f3003203b208bc057056a005408b81cd20f6065a08bc06702de015c061834f06be01d400a818503a616d408a8171247e2d2208ac015003e18dc20f84d080cf0084073805701860abc00f834f0aae18343388283072e15540c2858103a626d47c1859500ce18dc0c98dcc8187039c2aa811680eb015c2aa80750186045408bc4470892194208ac0210ec9030e03a80210aae11b400a84fb00ae0e5c00f85550e521c9401585810892109421186370b16182414981930e5901d603a8057035600842aa818501ce081c2218449070600ac59c805d187e30b46258bf7178a00dc10f91a480eb00842ab846d002a13ec2348057003e004c096807501ce081c80a83510eae030c30786730d9e085c6d940c389c6039c23f862e80eb015c009862b004215542c084470ec9015e03a8057022a008408b80c301ce081c147832b0675030e010807501861d9208bc0210aae01d42368057022a00540b381230c820a3a03ac05702d61d5c1498115005e00841cb8401002a155c2aa8075022e04c408d8167051e039c2c380c30c12010c0b684ed054a11bc6278bf50d1a319208bc021022a015c149801f0aae06142808647083e0e4c8d14075805e005429b844900e648fc0564057822a018c0178021002a04142ab8133089201cc0c9805704e2205444d88630a1a053c03a860f0696034203ac0211152227c1cb80750bea22bc103811680eb370c1d38daa80af008408a813300e6064c02b80750892018c0178397002a04142aa81850b0e05d40a481ef040e007424c8c3714321bac14e84cb163a36ac6cb8d6f092609d40d7889f10c60e8c29e9072803b22a4417801d1271081e2ab87028293064c5f78be9029230da0bac5570c1e1884068414997d2005408280ed17fa226c469890d10e2126c153820b0dfe0dfa099c5550266161c2c284470fb104ce29b811500c600bc0108015003e155c0c28133029201e40b381750c1a183c07386730d9e1caa0bac537005e03b444d88d3120a208411082a709aa10fc2e94149822a00bc010801f0aae48cc03b92010c1e064c076817517e904560178021003e155c2aa81150a6e052410c9233099e163c307858501da05d40ac41498aaa052422382070fb2161a112c7930085081e1038149088e00bc08a853700420e5c2aa818502b2084410b80ed11361784482804309c60e1499f42118a6e00bc9968be913d22f22103c149088e00841cb8557030a0a4c02184290b160e4c3044149805e045429b8021072e007c2aa8585010e056407381490a8e110c31883830422085c147832d040e1b3210bc5570c1e268c0c942118a6e00bc9968bef25a62fb20a4c02f022a14dc2aa858502b2021c0108397003e010c21485951f1a0d2c0768174822b00841cb801f0892298405583d306a21d5c02184290b2a0d2c3384067803e155c214886f0b29008600a80210292010c26f84d900ce008408a81490086137c017855509ba161c4cf8537010e48040ac810d003e081e61a85d9030a08345e48bcd0e3e2f4a043c537005e15542c38086829304542aa81850a8e111c2218449040e161401681490a6e085c02d8210842f00540a18115089215542a38447040e052429b802d0b0a0614108c1fd20ca063a0a4c02d0aaa161485782a51e8104560108555002a007c0c2811509be0aec5198043088e110c0a48207030216040e8835106b208ec0b882d900ba04a485d80af0bce06ec107ca9d04f222da0c0c2bb0de6111c00a8185030202bc0a2814313760aec519801f0aae15540c290bb0bd626642b381cb006a0c340dd8a9d1d96390446488b70fde095412983d4840f010c00a840f08ba13ec25d41d7920e23c44ed894d0ff60a6417583d48377007c66d418188860aec519801f164e02fc7f4816185ea336a0a4c4df0086005400f80b124be119425d813f881e140208ac0210aaa267c00a801f030a045402184470886112401590290c56022c2c080e7039e0d441ac817105b204c409f8465254643ea09fc01502e204c42aa858101ce017400f8185157e186c25e84fb1a7a336c7848a9d081a1ada08ac021002a151c26e84d916ce02f409f82b500561ca2062c01502520cdc0c0407191ae206c00c87f080cf2d9c09f4021802a007c0c28071040a00841498757205e180c0b585ef02c2031415781cf0026027431b80670262130c26c84a9235a2afc2e282d70f8a2624446893f12d24c744a740c580420a4c301875702c201c410280150186010c26c9213055a0a3c0b3807916ce0afa061c5550b0e00bc2238449054a14dc0ac40218186075c0618013029217bc0628071040a018c00a801f0aae061408a80210bfa4bd4021860b0ace130c26f84d90952162c31b92d1026246b455f85c50376209c4108835105a0a7c30b87bf10521d3c1f341bb802a04143e2888d029e245208ec81d0f8a2a5208ac0c3018a155408a804309ba137c2c08724822b030c0a480c500e208140318015003e155c0c285470832104c221841708922a0419d81670ce6182c08a863303a2427411d812321c21f1a08ac5570c16))) (q (ReplayFast.packedGroup 6 0x25dc4a488c5087619dc02480c9024e049444288551c2a14644f880930986018c03281530225032615d8a33100225240248677087605ec4b785210a161d344b18fd30162004c0aa8854818b2cac2ab860f057628cc1cb80c51232254c4a1880b119e10dc2638049019211b44a240c9802a041409381251122218429480c915b627c2062cb2b0aae183c15d8a33072e005406285f701d6049417a8acf196903ae2fb855708da0f7424c8abd1b6d03162938677002a041448287f5120e22e4263843702f601244f8874d022d0276023801900ae027400a40318032015c00a8047006202760a18b26808f006402b8443008613ac1c340318082155c01080750c1e006402b82bb14660e5c2aa8383013a00c4237835508d2011c28880eb018a1fe43fa843716fd03ae24c891912861bac1b88eb904f63682062c35501d6240c48d831b018903ae0bd83550876144433b85270f121f7c18a80c50cca2412062c5270cee27943a1843b02f614442ab860f06e203141418a1a818b42bc97880130ace0eba023c0410aae008403a860f072e11bc234849906aa006402b82bb1466007c2aa855b120e1fec48e8953087e17dc0bd89eb0f9a252c02185010c8e080c46c849104f61c2a018c09d0aaa0e0c0208557004201d4307801900ae0aec51983970062156c48387fb123a251c4a9843f0bee0c6c0bd84e50166010c478844704920a64171894d1d723b14118839f1f8100c604e801900ae0aec5198041002a041402387f910161fdc3ff84c7086e19dc29380b301621fcc3f382e302ee1464018404780ea00640208015020a05ec075891912da24bc27280b301620c3c021890110c2111c124829905c6011c28c898515ca0312075c09d0082155c01080750c1e006400f81150a32045c09688491576214c075865904922112096c0af0162248447a824901d5045e23b890a822b0274293867700ea006400a8105022a2414485930d01623f0c09d8846822b027421d817b0082155c01080750c1e006402b85f706361f3408a8531123504560758249022a02bc05888f4822b0aec3798013087604540598fe91186055442941158a4e19dc21d88ef108a131c173912e81d717dc00f8ee2813b010401080750032015c15d8a33002a0414400890d12ee2524491817b0cee0c6c04e896309ca02cc02188f70162111c14c82e310aa25c428c80c5846201fa04ec801127225242aa8383002a04140c28371013a231411d8fe903f20dd418388f710aa28844ba409d803e012466240758032015c15d8a330082008400a801f0aae0614149875702d60a3c2f78609039e0744186832d09d6004c04e8567008604a491f842d088602c41ba9079037603ac1aa80c500ea24e2075c7ff0092230a062c4c50a2201d450d894280eb0f9c1b8874a80af010400c802100ce01d4158805680eb031402080210032019c03a90ae818b01042ab80210c1e006403383970aaa06142c38283018a010c6f8844703ba0a944f98f031caa3a7438f8dc2818b008400c804100ce01d6247802c80cf155c275860905260a0c07f84f6808300640108015008201341a68351065e0cd41948129015e019c2758555003e0054098855713be14048d68547246606142c3860d037219bc152841f03f603fc05584f91d3208346a2406780420064020804d069e015e02183650de5013600f85570ce60134910886e809b13ac857864f0085010600c8021003e155c15d804101a213ac026828f10dd013600f85570aaa06141a8832f03a218340dc85808083015c00c82bb1466007c0108397002a155c0c284470886019c1868351065e0cd40e88131025248fc2b384ef016202bc1ba84691ebe06ec0eb8dc9030a07a471a804d0082274a033c0190576151c02b801f2466008400a8557051e21bc33986cf082205c4250818080af006415d8a33003e008400a855702d60ca40d1886f05b213ac17d80430322110c17a81ba803300840c280570032019c224824103a201d40628329022d031603a816b0aae0084307801900ae0614033824103a2112402180c52152064c3e982831b8d031603a816b0aae0084307801900ae0614033824103a2073c00f863703261f4c39640758032015c0c28067048207440e7844900ea00842aa8043025a04cc14980eb018a1f4c08a8486818b09040b887bb042a0312099c557141d03ae1a6812d00ce1124021801900ae061412081d1039e008400a8555052604cc075858109da0cdc0b38b49090a00540c2826920f504ce03384490086006402b818504821e4c0e8412d80ce1124021801900ae061412081d10042007c2aa8117065e0d2c0dc87930b01045e00f8557051e21bc0ba867080cf006403a80570042005400f8557005618ac09690150e520d441ac875705b2019c30781750ce61b3c208817109a1019e00c8057005640541a8801f06b20b643ab8243043a18ac2b38729167204b40108397002a15540c2867100ce046c92592fd1be206442e286270086110c83c811701da31cc5fb8c51093e243208bc397003e01c42a58cdb1e120f9408b89431272250448283170bee0ba208bc185149a0e8471a40678056019c07680710a9600ac07684f105c6045c0ec8a4c822f250c2ea893880cf13c446989051042240c3fa8913087e0a8c18882e31f81006602b8021003e155c1a780e7055e) (q (ReplayFast.packedGroup 6 0x37406d84d9096212ac81792d9266e0c3409891ad017a0054082818524de171416b80e90f221af44c4888d20de14bc0ae40878082017c02b8019002a0f4c44489dd09b22d9a039c2af0e51010602b8025030a010426f84d9005601cc0e9872913f202f2039c01900ae0104258801f00be06e401284df005612bc26c8555133e130c06081850b0e14dc90080bd156a021c0ac8c1f003e01ca043c5370aaa161c0158185113e22bc40a87ed112a22cc5448aad0b9e10fc111831f0d86174434f808f007e07cc56388928083017c02b84c30a8e009400c80c1002a155c1cb80610056277406e80df08520594020858b0c12086c5138537055a01b62aa8587003e31c40c2810d0bb201b45e6820d181501b600f806d00e706c461a406d915222bc40a8899116609642f88e8480c3015c07a801880bf015c00c80f500be0094043405f80ae006400f80c300be137c258860680bf030c00c801f00be48b44d480e280bf00941cb801f00c2015c2a38019002a155c30691a3051a01cc03680f5005e4a9c06e80a706b208f416c805f203a014c097405f802a0f74091805e80e7006400a801f0aae01cc4ee841f13be14044ea81308187015c00c8557018612c430440c3804a018415285550b02015c00c8015018641b45db80f5005e27744cf80d1820231ac780898b1e4d030e02b8547004a006406184df01f20e5c530900e81870064012805700c202842aa85810a8e1c949538a6106a216541488429095e037a050c54706be03ec95340618aaa00942c080570a8e006400a801f030a074c07c91cf00561c947c182af01b6037c0b184b1085226a42ca4057804a006400a801f0aae155402b81650086111c22184490706021c06a80d3072e21bc306828301420aec00c8555004a005402b8043088e1604224808708860e0c06a83970aae034c3068165003e21bc1418061014315542c08185054a00b472a8e9d1e063cac63781af1315021e2aa8581003e00ac31583b880af009400c80570086111c22480c301e6021a02bc025002a155402b81290086111c224858100c2021c0a2802500ae010c00a81290aaa111c2c08061054a007c2ab8185015e48fc05885e90cae2b247b48ccf095a393a030c02500321ca4078872480af009400c801f0aaa061402b8043088e110c224858100c2036c05081d101930d441ac82d8814315542c08015003e155c15280c905f602bc09280b105b232842f483290b2a0282064c01f00b6032417c8b2f06a20b62064c05b05ea333a030c5550b02007c06b832300560b6431582fb05f20184152853705ea2f0a02bc0250032007c2ab8555030a038c191933705b2031430491a306b20bec17c82fd01a2179422184490282016c17a81d10efe091c44c4025888a010c08c80190182005400f8557098613a42708bb913ba03740b28057055e4b6401285ef0c122cc476b84f1002a061405c8abf024617140758e85105e20cc418882d01921f8a075ced712e625a44c0897b100e032622083fc80af006400a811909d203740b28bb909c2130c060801f0aae061402b82ad052217bc3048b31156a00d4134821d01721714091854d08ea0aa430a8e850f7a20cc3ce856b0b3d031600f901680af13a47fb4041803e155c919902b0c120a42018c09f16b617244b44027803e3dd200cc0270526155c00c811905661824197828f088a010c27082ad09d202f2013c0190232155c01382b30c19009e02080190232005400f8555004e06ac018805709d22e6c27382830ce206e433789a90652160c0c984d314a6221c24a8dbc8063006415980270082006408c81850062015c5cd807f00ca0c4c1de8285068603b203fc1851b0635bc03a81b10796370a02bc287003100c600c84450062010c01381ab008200641cd840109d22e6c1e583bd0052126403f80571f6e36aa03fc0410932009c00c8119030a082471d8073036229ac2794031804e2454154867b008200642228119002a041400f8031104205e402184e11736242c03a82091352246403b8903062a024c48891ad02462c0c42382e7027a01fa049c45b1ec901de00a8121017101d60c28d831ade06bc5fe4031803211144e040278032111402180190232009c44d803100ea0a0c04e891900822454264818509d22e6c0238821041205e40de817100c601cc03b87f511a6088c18f809300260f2c1de84991c760f140f088eb04960ad438692f51ef2244c7ca91d48127088c3158b6d0ace244c22091dc80eb111400f80d1008e19c2013c0410032111408c801f004e26a40218075013a2e6c2748185018e20540328313077a074a032cabd0931009e02080190232007c0328093246601d404e8193004e0bb204ec01f1ba5024e00f851f0c9200c447285f51ba501d614185f7006222ca032c0410032111408c801f0566010c274820900ae0a0c2fa8671008e22ba02bc4911b6e107c6e64047830a0d3c1a88056808300642228119003e155c0c2890d008225dc91980d10566237c274860d10de20bc0dc89a9069e0d447cd80471152015e0e783cb03a1011e2aa81ab034229dc2c18d7a8083006408c865f00820acc141404180320464010402789d2009c962403181ce4a32010c5570cbe183c486801f1dc63ac413d8dd28033005408280210032010402b82bb146601d4018809d1656011c06289391002) (ReplayFast.packedGroup 6 0x140475183db00b20f846114065830a49bc00a801f0aae09a44d9834d025e21bc28082831d46374c02cc01900ca3ae477680590e41019600c83db07c2019476a8ee11d8a0fcc5554065803209ec0df87211e45011e0c2924b0032005400f85570bde182493d832f06c60ab43398129051e09a47f180c102c6449c2cb85b70ace20743cf8a948043005400f906b008e02b401080430ce20194094806d016e196405c406d8aae137c3f5860c80cb007c85d405f914e227c1b888a28043155c835806d0c16006401080c50086137c00a80d909b601940b1878b0b32007c0608f730032166400f805f02e6024c13e8eaa8127006400f89091042245448c890b120a10c40de867b0a560ffc85d884680cb00642ab860b002a318c168846a804303ac036906b050603642ab8469003240ec30580c5002a007c02180c30172048c1ef8db700420194485809312210086010897681d701b42bf804281b3007c32c804301b2139438c865681b3155c2aa83c7008502866d58e8704f63b12036c0c5008e41ac00c80150aae036415782b1055a03ac1be8609052603040b1878b0086130c270802f014214dc03640d98aae0a4414780d90c1103ae00f85570aaa0d5c15685e90cad0316023801f002a02b485d8128815b007c59a4047808e010a03fc29504fe33ba03ac8b903e2322a02fc8e911ca17cc4694047803e0d3432b84850986031402f801f069a195c2e28351069e41ac00c80150aae15540c285e916ce011c2768075015200ac0e785410a6e01fc199902f080e4ccc30f407f830a0d3c1a8802b039e14dc00c807f065616642da809680ff155c06d860b03b901d602f8015069a0d3c835801f0cae2d9c06285c506a20c3400c810500c601ec04080ad06560ccc10980130e4a159c24e82d7037a03bc35e86c520de1efc30c895d0a262232023c0190aae136c02380dd00ea020419583330c1e064c141807f0a9901d606e801906a2007c054905100ea0ccc1978407032633ca03ac0dd0aae18241498193050601d42a640c580be0d4400a81670086031407584e1008e2d9c82840eba0d603ac00f834d0086017c521865681d7031400a804302ce017c1a884db06fa00ac5b380a8818b007c1a68019066a0cc42cc801500860cb42ab906b0c160594193816700be195c1a8834f030a073c05580eb09b60312075c185039e130c2ab860b0b8a006400a903b050603142708b9b01722d9c1ba8123103a0f7c6db8fb5023a005c0f58801035e1262062c53703b9017e00a805f066a059402184df018713a4033405f803e0d3432b906b00bd02d607f804280bf00542ab85550086137c27284e90bd203d40578067065204a202bc4071aa501062038d3e80671bec697402580320e54076872117dd006602b805f008200940738019002a06140fe8a110066010c26e839713ba037406f84290dca289c3008621209a1652019c03308862d7202bc0570066017c0208025013728b402140578066007c221844900ba0582019c05f0082009407380190802005400f8555013613740218447089200ac06180b50286103c1ad85dd0966105428091790432161480a835105b204c40a68c5b00e2015c01940c380be010404d802509ba010c224802b088e039c2aa818506b20c140e78585018502d604d802509ba010c2aa805f133e006400a801f030a050c06280b5217607f406180eb045612d424440eb88fe0efc25c40c5802a050c02f80410136009426e8043089200ac22380e70032155c2aa8185157e2b240618585026e405425c835108d60a4409180da8187017c0208449005606143158537031e30b460b81b118d1026e02f8041004a039c00c8015030a037406f8123144e026c94e84670085026e01280e700be010400c801501ba037c513860113ba0e5c212842b088e1bc202fc2b30049010600c804101aa005402f812b0252009427580430886112402d80e7003e2c6404d82f50efe03c40628465027e030a062c015020a061405f8227018a17141a881cf1611017e00f90bb004a039c05780190082035427580430886111c2aa855701e202c42f589990e02424c2c282350b2a07b402f40e98b2a0ea41d08f2681af16542aa85850202227a047d08d011d010600c80f10081034645c88bb04923b2a024c7f3116e01244784041872e0094275801f030a030c02080af0086110c2248ab703fa0582061c02509d602c4021846f080215540c28443089237c402d81fd05ea06145e28cab197e331c0048bb28083005400f85570aaa02fc0a280410cb617aa030c0611155027e23d810101a22f7c1d4889e810f15541c288d70a3e1adc9974061914e1fb445688a902f610e2020c025002a02fc0a2855708d213ac00c801f138a0104071828d05b204c4021850108223dc202bc20d1a9901060128015017e007c4e291c90aae13ac00c8401029a058c06981230086183c24084432466010402f8057006734640198cb280bf15541c2801f0d6e3c2202bc20d1a7901062aa8385189630b45ee820d0d6d0096030805f0082091402b8547004a021c017809f039a16da04fc0570032021c012802f00be01041228015003e030c0b28163166200d43dd814701ae022406f4031813e00c447a40d78aae483c304821a8187017c020824500320094043802f030a07442b380570026130c0608015003e)))) (q (q (ReplayFast.packedGroup 6 0x40404f851e8087472c2aa801d089a0e0c22a8019030a31dc2cc832f006a29b40fe82d4804f009407182b104d6007400c8015003e155c2aa8185004e01cc2c98597051a3e342048141054a010c8e59127005e04a405780b10bd2195c0188f68808700642cb8205003a00540c286c721c600d404a814502520b0c7278c69199e0fdc74c4027804a038c1588019003e052c10c8d53003215542038a330b0a16f2012c0c1003a006400a801f02c6034c0b280d5207603c4026835906be00bc2d68025135201cc10c804700863aa46a880271e6d010e10c80150aaa0614141805325e205cc2c28a33167206440218d1b1a1609f403a4043803240ec00f806100863aaa030c01f1e71011e10c801f00c20a0c29a80471d55018600c825b0039009600e8019003e155c0c285ef0c1e1834339896b0b2e40a43728025089600641ed80150322018417a8cca80c300641ed8015032200742168185015e02c409180610eda012406881891c81009600a8191003240ec00e842d0aaa16144cc85c5139a009405780b102460e94030867d00da05ec03288c711864c94462406d802a04144074065803240ec0c2817b00ca006c71681f11779019600e842d127224ec1fe8936804b006481d8015020a007c32d8024809b006406a903b002a05940698163003a041400f8557030a0854026860f0c1a266c339803512d6165c63b814508a211344cc8a6d0b8a462413281fd017e27bc11486a10919013600a816502c60854078818522ca0354069801f135201dc0238d1b002a058c06980d501e206148b28165042a007c4d48077008e006481d803b1d5230bc7418e1b0506002407989c5006a462413281451d2a02fc24a846f0ebd011e023804d041a014e47489b911a501360c28c79160a397a023c18517be35446858d27035e09f444d40438032009e10686a88043007405181cb1541007601080b500390086036801d0aae008402990af0c12183419792208043007401084e50085008600c806d2076011c00e8021002a007c2ab8555030a014c14990af0bc6009c379810309ee28fc1c28283009a161c4d491d3069a0d44194923f04d202ac0fc8031080e0b6c64681f11a19009e2aa85570042007402990af0bc60a4c036834f056e01940188283004d01de00c8015003e05942fc40738032007c2cb859313522e02036d08b0039019e3be8014808f0074845804680b332840984047803a27040234051802a1bcc0b7923e808f00740238051003a006400a855700b2183430482b1065e0a3c0b190c921c604a43408043028e03e4036405980320054033805902ce020202cc06706560ccc02c4067803a019402c82b1144e057a02cc28300b1019600f867080b3008400a90cd00ca00742ab855500ce25cc02c80b30bc6258c2e3802680b325cc2ab85550bca0162033c015219a00743e6804280cb006481d895f12ea250448b8987071617d40504055805e006419281b512fd01462ab805100a605ac3068055003a019c02140558032007c4d4885919420202029cc1b0039014600e804789d6010a012c48d0d4227ba00ec185008e039c00e8025005e08940e8402f803e0322012c01d008e039c00c81850086138c03b802f010211f4012402f80ee005400f8ca1024a02e2012c0470086137400e80e7266e037c2718051005e00548548193004a292429b4051a0e2011a00ec047003a010c073818509ce138c3a38724803b011c0738185003a08940e9401d80860054029801907be011c07385570aaa061427384dd09c60e54236838500a22afc5b3861d0c4e0a4c56481d518b600744f981ef0932031c13e809c80a3137427180150262039c0c2805080a7011c00a80530246026a029c053008e039c0398019003e010c27180650a020f041ed86710b32164c3e982391f0d014e0238055002a03740738073051e064c0948019003e25fc040804309ce138c03285010fa60f6c392862b0422014c27e4073802a04a4039801900f6011c00f85550086139c2718065070a140412e83da80e70d44023805501ba006400f8073065e0ccc021819309ce0f0433785970bfa4a9c01784070bb501ce1a8804700aa037400c8073065608642c980470bfa039c2ab860f032645f4953802f0a6e0092039c351002a04a400c8073080e050c0544073803216640be40658aae0154234405991ee172401340478042005400f85570aaa061402380650246016403985e3017a2afc156834f01b6471c0c9860d013a19c41414073883a016600a804700ca048c0a180210032155c2aa8059005e01b403d853700e6101c81583f5017a17941be80dd099e183413b4073803e2f92036c019014e46040404059802a011c03281230286008400c85570aaa061402c824101520204036837d0bc602f415a8abe80db007c2ab80dd0f86064c306809d23a60a0a02cc015008e019409180590286051400c8557030a01ec015807320521ca40e980db080e0d7c15a856703f202f41be81930c1a3394670881904b2046a032c019003e0f7c7a74059802a011c0a181450032007c2ab81850242049416c8ca106a20ca419180810b3207e430580db0152101c011807500fe34a468f827b19e1011e02180b9002a02dc1288019003e155c0c28089249e138424284790906011c937857f00ca0d3c0b789f9056a21bc097802f0506) (q (ReplayFast.packedGroup 6 0x13600e85550b0a115429b4049804a007400c84530896101c1ed817100ca01a2023c01d003244da020c025003a151c37990af05760b12019c01d002e0f24020845500660a82020c04b002e155400e83c90b0a00ce0d5802b01ca0064102801d002e31dc012801f005e101c0a687271d560064102801d002e31dc0b9827b0d2500be00c8205003a005c63b817c802f081400c80170046165c0c54023803a06142288455054200ac15d92f4802f081400e8019005e0124011845308960f6c020801d0046112c2298205005e00cc024818503a600942a38171069e1bcc08080610fda0174449801705dd008e102802f006601240c281d3004a00742a38023089e14dc37990af069e05c404b402380320e54102802f006601240c281d3004a15541ed8383004611ec4d180e901ad00ce024818503a6009400e8547002a007c2ab855508a21154226853707061bcc857834f02de0ac40b886730262182c02390fb006501260c281d3004a00742a380190aaa165c2d5859908a2115422689a30a6e0e0c20386f300a201341ab81f8805f081400e801900b2165c226801907b618fa012c01d005e115401284510056006400a90e3089a0f6c0c280490b4e074c29b806d0c7e01aa036c0490032005400e802f08aa438c012858d0f1501ae00e802f08aa00942288185005601242d381d30a6e006422683db20ca2252024c019002a0074017845521c611341ed84511d9a00940158555003e155c0c2806b00ba01b42fe8243202a0abc15a835702de335432d80490bca35344a8808518bd01b600c801d005e115422683db004a1144015853718b901ae00e802f08aa11340c2897d164200ba034c0690fd9019e080889300bf2a7466a402f805e012e00e844f0063007c00c8052805f00c40178025003a006400a90e30432017c030856700ce112c1e483db009634fc03487fd0fe2202c40282cb0a560c7c8d44069802e22547488c5c802f0064034882b114a005c1068c2e809700c400c801521c60074012805f00c2019c1e4818516720194025823b06ae41ec0fc40678aaa00ac045858480c3086400c818500c200ac0e981010a6e1fb4452851f00d22f7a030c2190032007c0c2806103a604043f688a50a3e01a46a940618032007422583db085a0614009873100ca012c11d81d106ae05bc15781f90f9e17b401f8231011e168202fc019006200548718025003a061402f806100ce18ac015844b00ba33546a68e591d423d9c0f8800d1c7d019e00f8067005631ea033c01d0032112c1e483db18b9019600e8185069e0d4480a926303a100be00f8673066a00ba030c03100320054871801f1aa60064018801521c600940878219003a01c43f8844b010a017466a405f8062006400a90e30432009400e818500be14dc021844b00ba0bbc66a81f1010a056c3f8405f804a0074398803100b3007c63d40318032007c018805387b63d3a021c8170fde005c44940318032007c00e85930b2e009400a8555030a112c22790e3005640a42c285370062037c7c683b68063007422780250896006400a90e3030a165c01590290a6e15542c28593003e474c2ff83b6805f009400f8780804b03c401240238aaa161400c802708f6008c4ad8935114a15b431c8d468047009c2aa858500320e547a18023113e218c1cf806b1a6d008e00c8395005e21dc0358d1b0362008a017c39f0ada34dc035888a804f08642aa858511c6235c44a856d1e850096012801d0032005400f8027005e1154226807b07b600c425a8501026204ac18082fb080e0b6419485991a9900ce00c807b0aaa0e0c1ca8101010e017c23d40318032007422683db0086115403d855508a20e0c00f85570066169c2d58e5b0bf24bc41a68a110cb6017492a82c70062013457b80e0809b00641ca82c0806700641ed807b0aaa0e0c1ca848b043200cc7664043803e4364033402f804a007400a855500b2112c017838507de014c3be402f8086013410c80250032007402c844f080e151c1dd844b002a0614017813100a60d4c0fe82ef116a22f43f788c91a6e041c23d402f8432007c2aa8185005e4b348b2858501ae2f7c0748d2e80b3010c0268219004a006400a83db00a604c4095802f0286029435f40538086013410c801d0a8e009c3ca848b004a006400f85570aaa14048228465096a3b34397866f00a600ce20380231a362f7c69b80331aa1014e00e80190aaa114c16480e725e228cc2c2404d804a007400c8015003e155c2aa81852192438c965897f00aa113c04a834d02520f6c0fe865b015e02c42f5907904f2083c477838111e9010e0138025003a006400a801f0b26165c1998671096a010c871844f07b6140402c40438032164c00f85970666007433885ff002a155c2aa81851c7a40ac10a90290dca05040178191026204a428080af01620f6c2f4844b21760a940188cd11a92394c0f880e0804f009400e8019002a007c2ab85552076038c15880272596112c22883db0086164c2cb8f8d2396050401783d1026227fc2804043803a114c96582b1003e155c0c2804322ca14d41a88b850521010e00c8219080e008c1308019080e00742168015020a147c4528863115214942a186e11a41009e01280e3004e0ac400c903b003a06142d68455089a459403d83db2396101c0218d3e808f0064203807b2076) (ReplayFast.packedGroup 6 0x402d8039003601dc1068b7516f2311c7788ef500f606c48db8ef70dee1bbc39f8785007e1004023806f071a366c041839b22a900fe33385bf251e0cfc2cd8570804700ec02d801b009601f401f80231e7900fe2af83670aba3d3402c803f222501fe0158eee80fb00ec008801b1de501ee02c827d092a042c97384630df2100c20284cd0a11012e025803a80ef00ec008801b00eb005c772407384fa1eac0f2868a8077005400d803b1a7901ae0a180f1213641ec237825100d61bb4388806c80e30af4305403b80b6006c779803b0d2e1c4438286f70dda08345aa81a900da062412481e680db445c7d0406b8e6a1d848dc81f708be118428e850b098e10dc06540698b7e199c8f78056807f3eac01f40678cce18b47e5406587362a9a031c0111a55018630d830b21ae182a02fc0111ddd00e600d803900bb0054029405b80363b2a02cc7630e261d6c7bc9175031a457a02bc6670b7e184a025c01b00120044025405580363d22029c0111de5012e78a8c5b04023bca01cc039009500be0178053135a18747c2405389623e1201cc01b23661c443828039023e3b2c01982cf03120932028d135009b284c7aa404b803634f2024c36b0c49011e13d8497218d01165178574808729045cf4041a48a107c9344033859e00ca01fd2e7220a4542019c24f0342079a017c3670ac600ba018cf791ef6199c0d381a504d608144d790ef0b31001e003837a805f001c515402d800e1542015c00706d9009e0038a14804b1bb48d540238abe170a002c0070009008624a90ea803f007c1e492c6803f41a425880f1255600aa00ec84b0e66475a00dc0071fa100662008572802f001c80840159f9a001e00c801b000e0074018844b089e00b400b8015030a06ec7ee81908037001c00e80310896113c015802d057606141a68359224e07442b380328033001c00e80310896113c01580250a8e00b415d8019072a113400b8013002a041400f818500c601f403d8235066206b40e880350b26159c5a882e1028a474c29c861b0086195433e91b10ff21ff440487e71002146c0bb81390db2279a00bc017003a061401f80230036009c22a85a7005e07f41fc401b800e007401183c90042011c2b38013004a151c2168019089a113c5a8801b00c601f403d81b50b2614e402191b10ff21ff402088008087001c00e83c90ace004c2168019127a256c4b88041869218f41d6401b803a113400380230042006400d8007003a008c1e4844f005611340108567007e005c0c288e30fe200cc186834d03f222d40228843015e234408480170fe205ec34e800700260074216801923623f0420382990606234a019c019003a113422780170fe2238c0038013004a05c420391b08047001c012801d0032007c0c28023004e112c227802b005a0aec0e88351046a01f42cb817100ad009e013803f13b6007c57e4027807e06140fe83e100320f6c0038013002a041400f802705ea42ec54e88cd11821fbc464803300c601ec50181230d5a231c3bc81508067005c45a801907c20f6c0128d3d14d60382013c3e100320f6c0038017003a028c04c8a9d116a006e10c8b2d0429001e00e8033003600742168019002a007c2aa81850b2e164c8e985ef000e18ac81482350ace0104031901506ae039c15a8b510b02114c96584f1004e00fc02d8123008601242ce871b0f361f8c886880680933b5c00e842d003220cc4ad89810d4e25e2021c94d0e361fea013c01d0aaa1604229801916a20f6c2b3801f030a07e432d83bf041e091c2e040078032007400f8007089e014a003c01f003a006400d85970b26474c01285470aae009c07286f3215e01040b782b7056240ac306807b091605340218271000e1db400e8015003e29048e490d921cd001e01b8007003e03347dc8691001a3ff2003c0070d71010e76b8015020a22b43f6889b113a22640bd82310269009e00d8027009200642cb801d0b260ccc37285370086112c1ed805d1565009e0138019003a006c36385970b260ccc00a8555030a012429b844b0096160c073803514da07f43b6814505e9012e0c2801f00963a7c0db8e208097061400f81af0366395a024c01f18e9009e00e801b0d8e018c21688ad0fda08c4013808d0d6a1e842d040278fda22b400e85370896228c28b80270085006e00e8019002a155400d80410092012c2c2845308960f6c026821900f6059c589805d18b6017c021404d803a006c2aa8049009616142298041002e225474880588097012400d80410ace007407e804b08a60142025c01711c6009400c8015020a007c03287f100fa05c4339886b080e28744744049803a00ce00c801f089a014a013c1850c85006e00b801d003215540c281d3004e114422a844d072a0e0c1ed802f0fe2225446b801b267e3d0a017c01d08aa006400a82190c96059c03d4027830a074c00b8025003a151c00c8015003e009c080851f0fda2294456821900aa297c031807b02ce227445981b516260c541af875711261bcc44d851705ca2054451829d08960f6429b85891881009e00e818503a6005c2298019089e0f6c01380951592019a00bc017040a0064025807c802f081400e8019003e005c63b803300820164017815b009a01240d78eaa809b01040128019009a0144203806502e1014600e855508aa09042c080e72029))) (q (q (ReplayFast.packedGroup 5 0x125400987410f66454401085fb073618442c381c918b5001600685610b7e199c01c803d000a3f2c2cc85a9080205fc0088fd5135e182c24586210af615e486584bb001643f462d403f802a00fc77d403b803600ea01fc561002a00ec016803f1e0d00ee00a8ef28073199c2df8af100d2067a002c00d0ac20c9401c80050306066a013c02700363c5a013c561004e011c01d801b1e7d00ee00d8f5100763d4a023c01500363bd2013c561004d00fe00985a2807711cc55240018076006c000403d869a098c01c403b80363d3a01cc361001b071c00640338b76199c30d80610c161004004402584fa1eac949870d0eb61cf40128f90805f18c42e640258f5e0b0c012402989fe1cec8f84027805a3d22012c4952059008e0488028803f0f3c2434019874e00641c640138e26455a000c0011c81004601e8df8801b097c81340098cce0cfa002c2350a2900060c3801b0012008c00f801b1e8200ac00d8009002e3c440068daf036200040028c5701e20044777839f0026058c4ee92bf091609ac84a40138012006c00b8f1100223bbc5c78b911bf24a84023838e80230dbc00840058036002400b8f110362007c00983a703a600541e888a100090036088802b0019004600a8eee801b002400d8ec880130054012805b003e000400d8039001200340088ef1197a311c0d88ef5004e366c13d84971f521bdc37a87610065009e1c480f123ca0e6c6568ef70d560f349218f96804b016c088805b0036009c0d8802f004a01d4039868b1dee00c477a4025805e06c434a869703b60092017c1df03c61b9a013c03b00b6007c00d8ef119922e5c5c98db1002e009c62c802f009e00f4035402f803e006c789802718b2000434b868b0dda1c447bd806d1e8600fc12c8f471e8a00c40d5802e807700ec023c0370ce900fe24a915107220e6c20091e521fe03dc92e81d08077007c00d8f408073004403a401f8056007a019c41b019d007e00a801b00a6006c00f8c5b004f00e40f181df2259007e00d8ef3004e006c7658f3d003e006c019871f020a2e646658b9d00d636ca019c71f003e000400d80370d2e1bb44f081ab1b66058c87e806516a5009e00d80171e29008e015801500bd007e015801b1e7a007c00d805c803f007c2af836700b6006c6fc80270aba3474026401f80b6006c6fc8023007a0b3c68e86970d161c14388824d049e09ac7a48039003e014401881890065007e62d801f1de500e686081db16ed007e22c80bb003e3d32011c05b003637e400092d51e923c541b48625142636d491b8d1d1ea9000600d803b000200540314001802a00ec008801b00fe008c01d80090022) (ReplayFast.packedGroup 4 0x640d5848b18b6197407f8022800700540208ef31e823d2c665839f08e6003c5388037001e000a004c00500123c5478f836b1e5a199c2ae801f1e2a0dac796855d002a16947928eeb1e5e34d401b800f08e6083434b801d0e223144009800c803f007c5208a0b00863f2c01085b68013154c0044021a03a2c7a00fd12700ae0f8c19281430dca281c10a40138cce16fc10291272046015c0e282c321a24862006c6670b7e3f2c033904d0b6e07140e09219224a0662004c02d0b7e00140048f490cce00e4161800b0e1a00c40d5819d0336097c0fa83232431002e126824f04a209ac0ce8071243100267a48039058600240d586350062067c38690ec801306740cd82ff0a7608fc7e540058012001400a800b00923c542b08f49001a11bc7a68aa51e79003613385bb0ac20f1c3ae81c91f7600340ca85e9017e02f432985b310ca1bcc109816900f1004613e8aa5092a004c23787b322fd0026002804900123c52005c75d0386072413385bb001a15840ab861b001612144d685cd0cce00d4305828d09750026002875d039206ac00a8f4900123bcc7a68f3d195a0e8462d40098b76199c30d80330c16081400480670849002e2dd81570c3612142e680350cd20c2c3058427003d001600d8f1500363cf400d8027007e15840028f4d04fa)) (q (ReplayFast.packedGroup 3 0x3eec3ae82670476002478a8f2d000e0f1c34181ff06ae00ba004c0030eba06ac13385650b76001400a800b00aa0034004800f1e7a3d748ba86f50e1e0f1c89a8683005237fa007c5bb004a006c7a640099eb200247b5400d8b7600340038f40801b0e7c333800d04d626bc305848b0c2247f4880400d834e4254377848b0f0a0112005c5651de6001c7838efb0013159400840038006006c78a4003800a000c01d801b1e7a3d3413e84951e8210bc7a54003800a00240018f1500823cb2001c009000a01540208f3d00063d04006870d0aa6199c2df80390586002a006c01500823bcc33385bf1ef63de43c680312202) (ReplayFast.packedGroup 0 0x140018000800b006c74640039fae3d3c015805b002e001400185bb0aca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45431 : (runProg 6 (evenMask 217) (s45431,get4 s45431 0) p45431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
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
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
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
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h69 h73 h74 h83 h85 h89 h110 h111 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s45431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4026,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5127,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1977,(R Z6782 u89 89),Z1977,Z1977⟩,⟨Z3032,Z7472,Z3032,Z3032⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4226,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1377,Z5379,Z1377,Z1377⟩,⟨Z2176,Z6887,Z2176,Z2176⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7600 u54 54) u83 83) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 Z607 74),Z4466,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1557 96),Z6134,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7081 u61 61),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3515,(R Z7755 u55 55),Z3515,Z3515⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4710,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1760 u66 66),(R Z6566 u61 61),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2675 u115 115),(R Z7329 u83 83),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3758⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,⟨(R u32 Z1206 32),Z5176,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,(R (R Z6807 u83 83) u89 89),Z2022,Z2022⟩,⟨Z3086,(R (R Z7500 u61 61) u83 83),Z3086,Z3086⟩⟩,⟨⟨Z395,Z4276,Z395,Z395⟩,⟨(R u32 Z1424 32),Z5603,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2211,(R Z6945 u61 61),Z2211,Z2211⟩,⟨Z3337,(R (R (R (R Z7623 u54 54) u55 55) u83 83) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z647,Z4526,Z647,Z647⟩,⟨(R u32 Z1582 32),Z6293,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z7106 u61 61) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3613,(R Z7778 u55 55),Z3613,Z3613⟩⟩,⟨⟨Z941,Z4770,Z941,Z941⟩,⟨Z1822,(R (R Z6613 u37 37) u55 55),Z1822,Z1822⟩,⟨(R (R Z2864 u54 54) u55 55),Z7360,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3831⟩⟩,⟨⟨⟨Z257,Z4130,Z257,Z257⟩,⟨(R u96 Z1244 96),Z5230,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R (R Z6835 u55 55) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3155 u117 117),(R (R (R Z7541 u37 37) u54 54) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z512,Z4338,Z512,Z512⟩,⟨Z1463,(R Z5951 u61 61),Z1463,Z1463⟩,⟨(R Z2241 u111 111),(R Z6997 u55 55),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3434,(R (R (R Z7700 u54 54) u89 89) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R Z697 u10 10),Z4582,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1633 32),Z6374,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2467 48),(R (R Z7151 u37 37) u61 61),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3651,(R (R (R Z7803 u37 37) u54 54) u118 118),Z3651,Z3651⟩⟩,⟨⟨Z1027,Z4940,Z1027,Z1027⟩,⟨Z1856,(R Z6720 u89 89),Z1856,Z1856⟩,⟨(R u113 Z2933 113),(R Z7384 u55 55),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4186,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1349 74),Z5265,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6861 u37 37),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3233 u55 55) u61 61),(R (R Z7578 u83 83) u89 89),(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨(R Z563 u67 67),Z4402,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1519,Z6048,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z7054,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3464,(R Z7730 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z749,Z4646,Z749,Z749⟩,⟨(R u96 Z1653 96),(R Z6498 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2552 113),(R Z7307 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3704,(R Z7828 u55 55),Z3704,Z3704⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5066,(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1924,Z6745,Z1924,Z1924⟩,⟨Z2991,(R Z7416 u83 83),Z2991,Z2991⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1151 21),Z5141,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z1999 u37 37),Z6791,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z3046 u115 115),(R (R (R Z7482 u54 54) u61 61) u118 118),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z375,Z4236,Z375,Z375⟩,⟨Z1385,Z5416,Z1385,Z1385⟩,⟨(R Z2183 u110 110),(R (R Z6896 u54 54) u118 118),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3318,(R (R Z7604 u61 61) u83 83),Z3318,Z3318⟩⟩,⟨⟨Z622,Z4482,Z622,Z622⟩,⟨(R u96 Z1561 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R (R Z7090 u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3542,(R (R (R Z7762 u54 54) u61 61) u118 118),Z3542,Z3542⟩⟩,⟨⟨Z894,Z4726,Z894,Z894⟩,⟨Z1765,(R (R Z6584 u54 54) u118 118),Z1765,Z1765⟩,⟨(R Z2679 u115 115),(R Z7344 u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4086,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1215 32),Z5185,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2028 u111 111),(R Z6811 u83 83),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3093,(R Z7516 u89 89),Z3093,Z3093⟩⟩,⟨⟨Z403,Z4290,Z403,Z403⟩,⟨(R u32 Z1431 32),Z5712,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,Z6953,Z2218,Z2218⟩,⟨Z3384,(R (R Z7628 u55 55) u83 83),Z3384,Z3384⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4538,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1602 96),Z6315,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z7126 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3617,Z7784,Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4779,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1834,(R Z6638 u55 55),Z1834,Z1834⟩,⟨Z2873,Z7367,Z2873,Z2873⟩,Z3850⟩⟩,⟨⟨⟨Z263,Z4146,Z263,Z263⟩,⟨Z1255,Z5242,Z1255,Z1255⟩,⟨(R u112 Z2065 112),Z6842,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3179 u54 54) u61 61),(R (R Z7545 u37 37) u61 61),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z531,Z4354,Z531,Z531⟩,⟨(R u21 Z1477 21),Z5974,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2248 48),(R Z7010 u37 37),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3445,(R (R Z7705 u37 37) u89 89),Z3445,Z3445⟩⟩,⟨⟨(R u74 Z714 74),Z4598,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1639 32),Z6394,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2482 112),Z7160,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3672,(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118),Z3672,Z3672⟩⟩,⟨⟨Z1031,Z4985,Z1031,Z1031⟩,⟨Z1863,Z6732,Z1863,Z1863⟩,⟨Z2959,(R (R (R Z7391 u54 54) u61 61) u118 118),Z2959,Z2959⟩,Z3874⟩⟩,⟨⟨⟨Z310,Z4196,Z310,Z310⟩,⟨(R Z1355 u89 89),Z5272,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2133 u73 73),(R (R Z6869 u54 54) u118 118),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3250,(R (R Z7582 u83 83) u89 89),Z3250,Z3250⟩⟩,⟨⟨(R Z587 u10 10),Z4418,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u32 Z1523 32),Z6062,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2286 112),(R Z7060 u37 37),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3489,Z7735,Z3489,Z3489⟩⟩,⟨⟨Z767,Z4662,Z767,Z767⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z7314,Z2645,Z2645⟩,⟨Z3710,(R (R Z7834 u54 54) u118 118),Z3710,Z3710⟩⟩,⟨⟨Z1095,Z5070,Z1095,Z1095⟩,⟨(R Z1946 u37 37),(R Z6766 u83 83),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2996,(R Z7435 u89 89),Z2996,Z2996⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1184,Z5145,Z1184,Z1184⟩,⟨Z2006,Z6797,Z2006,Z2006⟩,⟨Z3052,(R Z7491 u83 83),Z3052,Z3052⟩⟩,⟨⟨Z380,Z4250,Z380,Z380⟩,⟨(R (R Z1408 u83 83) u89 89),Z5440,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2199,(R Z6924 u37 37),Z2199,Z2199⟩,⟨Z3323,(R (R Z7609 u37 37) u83 83),Z3323,Z3323⟩⟩,⟨⟨Z632,Z4494,Z632,Z632⟩,⟨(R u32 Z1574 32),Z6162,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3560,(R Z7769 u37 37),Z3560,Z3560⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4737,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6603 u37 37),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2833,(R (R (R Z7348 u54 54) u89 89) u118 118),Z2833,Z2833⟩,Z3794⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4102,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1221 32),Z5202,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),(R Z6815 u83 83),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3103,Z7532,Z3103,Z3103⟩⟩,⟨⟨(R u74 Z498 74),Z4306,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1445 96),Z5743,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2225,(R Z6965 u83 83),Z2225,Z2225⟩,⟨Z3394,(R (R Z7632 u61 61) u83 83),Z3394,Z3394⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4554,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),(R Z6334 u55 55),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),Z7138,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3632,(R (R Z7789 u54 54) u118 118),Z3632,Z3632⟩⟩,⟨⟨Z993,Z4916,Z993,Z993⟩,⟨Z1845,(R (R Z6680 u54 54) u118 118),Z1845,Z1845⟩,⟨(R Z2888 u118 118),(R Z7371 u37 37),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3856⟩⟩,⟨⟨⟨Z287,Z4158,Z287,Z287⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R (R Z6851 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3184 u54 54),(R Z7553 u55 55),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4370,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1489 u61 61),Z6005,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2255 48),Z7024,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3452,(R (R (R Z7713 u54 54) u89 89) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z736,Z4614,Z736,Z736⟩,⟨(R u96 Z1645 96),(R Z6422 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2508 113),(R Z7168 u55 55),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3680,(R (R Z7812 u37 37) u55 55),Z3680,Z3680⟩⟩,⟨⟨(R Z1037 u83 83),Z5057,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨Z1867,(R Z6737 u89 89),Z1867,Z1867⟩,⟨Z2978,Z7395,Z2978,Z2978⟩,Z3878⟩⟩,⟨⟨⟨Z334,Z4206,Z334,Z334⟩,⟨Z1369,Z5298,Z1369,Z1369⟩,⟨Z2141,(R Z6873 u61 61),Z2141,Z2141⟩,⟨(R Z3260 u111 111),(R (R Z7586 u83 83) u89 89),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u74 Z593 74),Z4434,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1533 32),Z6076,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2302,Z7066,Z2302,Z2302⟩,⟨Z3500,(R Z7742 u37 37),Z3500,Z3500⟩⟩,⟨⟨(R Z775 u111 111),Z4678,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1723,(R Z6526 u89 89),Z1723,Z1723⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7321 u83 83) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3718,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),Z3718,Z3718⟩⟩,⟨⟨(R u21 Z1101 21),Z5083,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1954,(R Z6771 u37 37),Z1954,Z1954⟩,⟨Z3005,Z7455,Z3005,Z3005⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨Z159,Z4064,Z159,Z159⟩,⟨(R (R Z1197 u83 83) u85 85),Z5160,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2013,(R Z6802 u55 55),Z2013,Z2013⟩,⟨Z3078,(R (R (R Z7496 u54 54) u83 83) u118 118),Z3078,Z3078⟩⟩,⟨⟨Z386,Z4262,Z386,Z386⟩,⟨(R u32 Z1414 32),Z5492,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2205,Z6932,Z2205,Z2205⟩,⟨Z3327,(R (R (R Z7618 u54 54) u83 83) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z639 u9 9),Z4510,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1578 32),(R (R Z6274 u54 54) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R (R (R Z7102 u54 54) u83 83) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3566,(R Z7774 u37 37),Z3566,Z3566⟩⟩,⟨⟨(R Z930 u66 66),Z4757,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z6609 u37 37) u54 54) u118 118),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7353,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4118,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1236 96),Z5213,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z6830 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3141,Z7536,Z3141,Z3141⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4322,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5797,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2236 u111 111),(R Z6990 u89 89),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3424,(R Z7695 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R Z692 u10 10),Z4566,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1627 32),(R Z6358 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2460 48),Z7143,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3642,(R (R Z7793 u55 55) u61 61),Z3642,Z3642⟩⟩,⟨⟨Z1008,Z4924,Z1008,Z1008⟩,⟨Z1851,(R (R (R Z6688 u54 54) u61 61) u118 118),Z1851,Z1851⟩,⟨(R u113 Z2921 113),(R (R Z7376 u37 37) u61 61),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4172,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1316,Z5261,Z1316,Z1316⟩,⟨Z2083,(R Z6857 u37 37),Z2083,Z2083⟩,⟨(R Z3207 u110 110),(R (R (R Z7557 u54 54) u55 55) u118 118),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z557,Z4386,Z557,Z557⟩,⟨(R (R Z1514 u85 85) u89 89),Z6038,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7029 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3458,(R (R Z7719 u55 55) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z745,Z4630,Z745,Z745⟩,⟨(R u96 Z1649 96),(R (R Z6434 u55 55) u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2520 113),(R (R Z7302 u54 54) u118 118),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3697,(R (R Z7818 u54 54) u118 118),Z3697,Z3697⟩⟩,⟨⟨(R u21 Z1044 21),Z5062,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1899,Z6741,Z1899,Z1899⟩,⟨Z2985,(R Z7407 u55 55),Z2985,Z2985⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4216,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1373,Z5306,Z1373,Z1373⟩,⟨(R u74 Z2166 74),(R Z6879 u55 55),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7595 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z600,Z4450,Z600,Z600⟩,⟨(R u96 Z1547 96),Z6114,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,(R Z7074 u37 37),Z2338,Z2338⟩,⟨Z3506,(R (R Z7747 u37 37) u61 61),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4694,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6539 u37 37),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨Z2671,(R Z7325 u83 83),Z2671,Z2671⟩,Z3733⟩,⟨⟨(R Z1142 u85 85),Z5104,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1972 u110 110),(R Z6775 u55 55),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7463 u37 37) u54 54) u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4030,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z1147 u118 118),Z5133,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1984,Z6783,Z1984,Z1984⟩,⟨Z3035,(R Z7473 u61 61),Z3035,Z3035⟩⟩,⟨⟨Z353,Z4228,Z353,Z353⟩,⟨Z1378,Z5383,Z1378,Z1378⟩,⟨(R u74 Z2177 74),(R Z6888 u83 83),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7601 u55 55) u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z616,Z4470,Z616,Z616⟩,⟨(R u96 Z1558 96),Z6142,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7082 u83 83),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3519,Z7757,Z3519,Z3519⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4714,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u66 66),Z6574,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2676 u115 115),(R Z7330 u83 83),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3759⟩⟩,⟨⟨⟨Z185,Z4078,Z185,Z185⟩,⟨(R u32 Z1209 32),Z5181,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2024 u111 111),(R Z6808 u83 83),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3087,(R Z7513 u89 89),Z3087,Z3087⟩⟩,⟨⟨Z398,Z4278,Z398,Z398⟩,⟨(R u32 Z1425 32),Z5606,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2212,(R Z6946 u83 83),Z2212,Z2212⟩,⟨Z3339,(R (R (R Z7625 u54 54) u83 83) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z648,Z4530,Z648,Z648⟩,⟨(R u96 Z1599 96),(R Z6306 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z7122 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3614,Z7780,Z3614,Z3614⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4773,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1825,Z6629,Z1825,Z1825⟩,⟨(R Z2865 u55 55),(R Z7361 u61 61),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3832⟩⟩,⟨⟨⟨Z260,Z4134,Z260,Z260⟩,⟨(R u96 Z1245 96),Z5235,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z6837 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3156 u117 117),(R (R Z7542 u37 37) u55 55),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z518,Z4342,Z518,Z518⟩,⟨Z1466,Z5954,Z1466,Z1466⟩,⟨Z2242,Z6999,Z2242,Z2242⟩,⟨Z3436,(R (R Z7701 u55 55) u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u74 Z702 74),Z4586,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1634 32),Z6377,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2469 48),Z7156,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3654,(R (R Z7804 u37 37) u55 55),Z3654,Z3654⟩⟩,⟨⟨Z1028,Z4945,Z1028,Z1028⟩,⟨Z1857,Z6725,Z1857,Z1857⟩,⟨(R u113 Z2936 113),Z7386,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3866⟩⟩,⟨⟨⟨Z300,Z4190,Z300,Z300⟩,⟨(R u74 Z1350 74),Z5266,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6862 u37 37) u61 61),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3235 u55 55) u61 61),(R (R Z7579 u83 83) u89 89),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4406,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1520 32),(R Z6058 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R Z7055 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3465,(R (R Z7732 u61 61) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z761,Z4650,Z761,Z761⟩,⟨(R u96 Z1655 96),(R (R Z6502 u37 37) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2556 113),(R Z7309 u89 89),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3706,(R Z7831 u61 61),Z3706,Z3706⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5067,(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1937,Z6746,Z1937,Z1937⟩,⟨Z2993,(R (R Z7419 u55 55) u83 83),Z2993,Z2993⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4046,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1159 21),Z5142,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z2001 u37 37) u55 55),(R Z6793 u83 83),(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨(R Z3047 u115 115),(R Z7484 u55 55),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z377,Z4238,Z377,Z377⟩,⟨Z1396,Z5421,Z1396,Z1396⟩,⟨Z2189,(R Z6897 u55 55),Z2189,Z2189⟩,⟨Z3319,(R (R Z7606 u37 37) u83 83),Z3319,Z3319⟩⟩,⟨⟨Z626,Z4486,Z626,Z626⟩,⟨Z1570,(R Z6153 u55 55),Z1570,Z1570⟩,⟨(R u48 Z2350 48),(R Z7091 u55 55),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3553,(R Z7763 u55 55),Z3553,Z3553⟩⟩,⟨⟨Z895,Z4730,Z895,Z895⟩,⟨Z1770,(R Z6586 u55 55),Z1770,Z1770⟩,⟨Z2821,(R (R Z7345 u37 37) u89 89),Z2821,Z2821⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4090,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z5186,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2029 u111 111),(R Z6812 u83 83),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3094,(R Z7520 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z404,Z4294,Z404,Z404⟩,⟨(R u32 Z1432 32),Z5720,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2219,(R (R Z6954 u54 54) u118 118),Z2219,Z2219⟩,⟨Z3385,(R (R (R Z7629 u55 55) u61 61) u83 83),Z3385,Z3385⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4542,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1603 96),Z6322,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R Z7129 u37 37),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3618,Z7785,Z3618,Z3618⟩⟩,⟨⟨Z989,Z4854,Z989,Z989⟩,⟨Z1840,Z6646,Z1840,Z1840⟩,⟨Z2876,Z7368,Z2876,Z2876⟩,Z3852⟩⟩,⟨⟨⟨Z265,Z4148,Z265,Z265⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5247,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R (R Z6843 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3180 u54 54) u61 61),Z7546,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4358,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1478,(R Z5977 u83 83),Z1478,Z1478⟩,⟨(R u48 Z2249 48),(R (R (R Z7011 u37 37) u54 54) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3446,(R (R (R (R Z7707 u37 37) u54 54) u89 89) u118 118),Z3446,Z3446⟩⟩,⟨⟨(R Z721 u110 110),Z4602,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u32 Z1642 32),(R (R Z6405 u83 83) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),Z7161,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3674,(R (R (R Z7809 u37 37) u54 54) u118 118),Z3674,Z3674⟩⟩,⟨⟨Z1034,Z4996,Z1034,Z1034⟩,⟨Z1864,Z6733,Z1864,Z1864⟩,⟨Z2962,(R Z7392 u55 55),Z2962,Z2962⟩,Z3875⟩⟩,⟨⟨⟨Z320,Z4198,Z320,Z320⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨(R Z2134 u73 73),(R Z6870 u55 55),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3252,(R (R (R (R Z7583 u54 54) u83 83) u89 89) u118 118),Z3252,Z3252⟩⟩,⟨⟨(R Z588 u10 10),Z4422,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1530 32),Z6066,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2287 112),Z7061,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3493,(R (R Z7736 u54 54) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z772 u111 111),Z4666,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6517 u55 55) u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2646,(R Z7316 u55 55),Z2646,Z2646⟩,⟨Z3712,(R (R Z7835 u54 54) u118 118),Z3712,Z3712⟩⟩,⟨⟨(R u21 Z1096 21),Z5071,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6768 u89 89),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2997,(R Z7441 u89 89),Z2997,Z2997⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨Z141,Z4056,Z141,Z141⟩,⟨Z1194,Z5146,Z1194,Z1194⟩,⟨Z2007,(R Z6798 u37 37),Z2007,Z2007⟩,⟨Z3054,(R Z7492 u83 83),Z3054,Z3054⟩⟩,⟨⟨Z382,Z4254,Z382,Z382⟩,⟨(R (R Z1410 u83 83) u89 89),Z5441,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2200,Z6925,Z2200,Z2200⟩,⟨Z3324,(R (R Z7610 u37 37) u83 83),Z3324,Z3324⟩⟩,⟨⟨Z633,Z4498,Z633,Z633⟩,⟨(R u32 Z1575 32),Z6237,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R Z7098 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3561,(R Z7770 u37 37),Z3561,Z3561⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4740,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1796,(R Z6605 u37 37),Z1796,Z1796⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7349 u55 55) u89 89),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4106,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1229 96),Z5203,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R Z6816 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3104,Z7533,Z3104,Z3104⟩⟩,⟨⟨(R u74 Z501 74),Z4310,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),Z5744,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,(R (R (R Z6966 u54 54) u83 83) u118 118),Z2230,Z2230⟩,⟨Z3395,(R Z7688 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z671,Z4556,Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z6349 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),Z7139,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3633,(R (R (R Z7790 u54 54) u61 61) u118 118),Z3633,Z3633⟩⟩,⟨⟨Z999,Z4921,Z999,Z999⟩,⟨Z1846,(R (R Z6682 u54 54) u118 118),Z1846,Z1846⟩,⟨(R Z2890 u118 118),(R (R (R Z7372 u37 37) u54 54) u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3857⟩⟩,⟨⟨⟨Z288,Z4162,Z288,Z288⟩,⟨Z1309,Z5258,Z1309,Z1309⟩,⟨(R u112 Z2074 112),(R Z6852 u55 55),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3191,Z7554,Z3191,Z3191⟩⟩,⟨⟨Z544,Z4374,Z544,Z544⟩,⟨Z1502,Z6023,Z1502,Z1502⟩,⟨(R u48 Z2259 48),Z7025,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3454,(R (R Z7714 u55 55) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z737,Z4618,Z737,Z737⟩,⟨(R u96 Z1646 96),(R Z6425 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2509 113),(R (R Z7169 u55 55) u61 61),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3683,(R (R Z7813 u37 37) u55 55),Z3683,Z3683⟩⟩,⟨⟨(R Z1038 u83 83),Z5058,(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1868,Z6738,Z1868,Z1868⟩,⟨Z2979,(R Z7397 u61 61),Z2979,Z2979⟩,Z3879⟩⟩,⟨⟨⟨Z335,Z4210,Z335,Z335⟩,⟨Z1370,Z5303,Z1370,Z1370⟩,⟨Z2144,(R (R Z6876 u54 54) u118 118),Z2144,Z2144⟩,⟨(R Z3261 u111 111),(R (R Z7589 u37 37) u83 83),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u74 Z594 74),Z4438,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u32 Z1534 32),(R (R Z6082 u54 54) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2308,(R Z7067 u61 61),Z2308,Z2308⟩,⟨Z3501,(R (R (R Z7743 u37 37) u54 54) u118 118),Z3501,Z3501⟩⟩,⟨⟨Z777,Z4682,Z777,Z777⟩,⟨Z1725,Z6534,Z1725,Z1725⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7322 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3719,(R (R Z7851 u55 55) u61 61),Z3719,Z3719⟩⟩,⟨⟨Z1112,Z5091,Z1112,Z1112⟩,⟨Z1957,Z6772,Z1957,Z1957⟩,⟨Z3006,Z7459,Z3006,Z3006⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨Z160,Z4066,Z160,Z160⟩,⟨(R (R Z1200 u83 83) u85 85),Z5163,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2015,Z6803,Z2015,Z2015⟩,⟨Z3080,(R (R Z7497 u55 55) u83 83),Z3080,Z3080⟩⟩,⟨⟨Z389,Z4266,Z389,Z389⟩,⟨(R u32 Z1418 32),Z5506,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2206,(R (R Z6941 u54 54) u118 118),Z2206,Z2206⟩,⟨Z3328,(R (R Z7619 u55 55) u83 83),Z3328,Z3328⟩⟩,⟨⟨(R Z640 u9 9),Z4514,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1579 32),Z6285,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R (R Z7103 u55 55) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3572,(R (R Z7775 u37 37) u61 61),Z3572,Z3572⟩⟩,⟨⟨(R Z932 u66 66),Z4763,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1818,(R (R (R Z6610 u37 37) u54 54) u118 118),Z1818,Z1818⟩,⟨Z2840,(R Z7354 u37 37),Z2840,Z2840⟩,Z3828⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4122,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1238 96),Z5216,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z6832 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3147,Z7537,Z3147,Z3147⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4326,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1456 96),Z5800,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2237 u111 111),(R (R Z6991 u61 61) u89 89),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3427,(R (R Z7697 u37 37) u89 89),Z3427,Z3427⟩⟩,⟨⟨(R Z693 u10 10),Z4570,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1628 32),Z6361,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2461 48),(R Z7145 u37 37),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3644,(R Z7796 u61 61),Z3644,Z3644⟩⟩,⟨⟨Z1011,Z4926,Z1011,Z1011⟩,⟨Z1852,(R Z6693 u55 55),Z1852,Z1852⟩,⟨(R u113 Z2924 113),Z7377,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4174,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1330 u10 10),Z5262,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2084,(R (R (R Z6858 u37 37) u54 54) u118 118),Z2084,Z2084⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R (R Z7560 u54 54) u61 61) u118 118),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4390,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R Z1515 u89 89),Z6039,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2273 112),(R (R (R Z7030 u54 54) u61 61) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3460,(R Z7721 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z746,Z4634,Z746,Z746⟩,⟨(R u96 Z1650 96),(R Z6442 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z7303 u55 55),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3699,(R Z7819 u55 55),Z3699,Z3699⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5063,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6742,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2988,Z7409,Z2988,Z2988⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4218,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1374,Z5357,Z1374,Z1374⟩,⟨Z2170,(R (R Z6880 u55 55) u61 61),Z2170,Z2170⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7597 u37 37) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z601,Z4454,Z601,Z601⟩,⟨(R u96 Z1548 96),Z6115,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,Z7076,Z2339,Z2339⟩,⟨Z3509,(R (R Z7749 u54 54) u118 118),Z3509,Z3509⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4698,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6542,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2672,(R Z7326 u83 83),Z2672,Z2672⟩,Z3735⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5110,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6776,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7464 u37 37) u55 55),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z4034,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨Z1148,Z5138,Z1148,Z1148⟩,⟨Z1995,Z6784,Z1995,Z1995⟩,⟨Z3037,Z7477,Z3037,Z3037⟩⟩,⟨⟨Z354,Z4230,Z354,Z354⟩,⟨Z1380,Z5385,Z1380,Z1380⟩,⟨(R u74 Z2178 74),(R Z6890 u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7602 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z618,Z4474,Z618,Z618⟩,⟨(R u96 Z1559 96),Z6146,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7087 u37 37),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3524,(R (R (R Z7759 u54 54) u55 55) u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4718,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u66 66),Z6577,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R Z2677 u115 115),(R (R Z7331 u61 61) u83 83),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3760⟩⟩,⟨⟨⟨Z186,Z4080,Z186,Z186⟩,⟨(R u32 Z1210 32),Z5183,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2025 u111 111),(R Z6809 u83 83),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3088,(R (R Z7514 u37 37) u89 89),Z3088,Z3088⟩⟩,⟨⟨Z400,Z4282,Z400,Z400⟩,⟨(R u32 Z1426 32),Z5658,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,Z6950,Z2214,Z2214⟩,⟨Z3341,(R (R (R (R Z7626 u54 54) u61 61) u83 83) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z654,Z4534,Z654,Z654⟩,⟨(R u96 Z1600 96),Z6310,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R (R (R Z7123 u54 54) u89 89) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3615,(R (R Z7782 u54 54) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4775,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1826,(R (R Z6634 u54 54) u118 118),Z1826,Z1826⟩,⟨(R Z2866 u54 54),Z7363,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3842⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,⟨(R u96 Z1247 96),Z5236,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R (R Z6838 u61 61) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3157 u117 117),(R Z7543 u37 37),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z519,Z4346,Z519,Z519⟩,⟨(R u21 Z1471 21),Z5958,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2243 48),(R Z7000 u61 61),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3437,(R Z7703 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u74 Z703 74),Z4590,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1636 32),(R Z6386 u55 55),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R (R Z7158 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3656,(R Z7805 u37 37),Z3656,Z3656⟩⟩,⟨⟨Z1029,Z4946,Z1029,Z1029⟩,⟨Z1858,(R (R Z6726 u54 54) u118 118),Z1858,Z1858⟩,⟨Z2946,(R (R (R Z7388 u54 54) u55 55) u118 118),Z2946,Z2946⟩,Z3868⟩⟩,⟨⟨⟨Z308,Z4192,Z308,Z308⟩,⟨(R u74 Z1352 74),Z5267,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2110,Z6863,Z2110,Z2110⟩,⟨(R Z3236 u55 55),(R (R (R Z7580 u37 37) u83 83) u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z565,Z4410,Z565,Z565⟩,⟨(R u32 Z1521 32),(R Z6059 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2281 112),(R Z7057 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3467,(R Z7733 u37 37),Z3467,Z3467⟩⟩,⟨⟨Z762,Z4654,Z762,Z762⟩,⟨(R u96 Z1658 96),(R Z6506 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2557 113),Z7311,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3707,(R Z7832 u61 61),Z3707,Z3707⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5068,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨Z1942,(R Z6747 u61 61),Z1942,Z1942⟩,⟨Z2994,(R Z7421 u83 83),Z2994,Z2994⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4050,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1160 21),Z5143,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2002 u55 55),(R Z6795 u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z3049 u115 115),(R (R Z7485 u55 55) u61 61),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z378,Z4242,Z378,Z378⟩,⟨Z1405,Z5432,Z1405,Z1405⟩,⟨Z2191,Z6898,Z2191,Z2191⟩,⟨Z3320,(R (R (R (R Z7607 u37 37) u54 54) u83 83) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z627,Z4490,Z627,Z627⟩,⟨Z1572,(R Z6154 u55 55),Z1572,Z1572⟩,⟨(R u48 Z2351 48),Z7092,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3555,(R Z7764 u55 55),Z3555,Z3555⟩⟩,⟨⟨Z897,Z4734,Z897,Z897⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6594,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2822,(R Z7346 u89 89),Z2822,Z2822⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4094,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z5196,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2030,(R (R (R Z6813 u54 54) u83 83) u118 118),Z2030,Z2030⟩,⟨Z3099,Z7525,Z3099,Z3099⟩⟩,⟨⟨Z405,Z4298,Z405,Z405⟩,⟨(R u96 Z1440 96),Z5727,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2223,(R Z6955 u55 55),Z2223,Z2223⟩,⟨Z3392,(R Z7630 u83 83),Z3392,Z3392⟩⟩,⟨⟨(R Z667 u73 73),Z4546,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1604 96),Z6324,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),Z7131,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3619,(R (R (R Z7787 u54 54) u55 55) u118 118),Z3619,Z3619⟩⟩,⟨⟨Z990,Z4904,Z990,Z990⟩,⟨Z1843,Z6665,Z1843,Z1843⟩,⟨Z2885,(R Z7369 u61 61),Z2885,Z2885⟩,Z3854⟩⟩,⟨⟨⟨Z266,Z4150,Z266,Z266⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5248,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6844 u55 55),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3181 u61 61),Z7550,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4362,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1480 21),(R Z5979 u83 83),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2253 48),(R (R Z7017 u54 54) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3447,(R (R (R Z7708 u37 37) u55 55) u89 89),Z3447,Z3447⟩⟩,⟨⟨Z724,Z4606,Z724,Z724⟩,⟨(R u96 Z1643 96),(R (R Z6406 u83 83) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),(R (R (R Z7163 u54 54) u55 55) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3675,(R (R (R Z7810 u37 37) u54 54) u118 118),Z3675,Z3675⟩⟩,⟨⟨Z1035,Z5007,Z1035,Z1035⟩,⟨Z1865,Z6734,Z1865,Z1865⟩,⟨Z2965,(R Z7393 u55 55),Z2965,Z2965⟩,Z3876⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4202,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1362,Z5287,Z1362,Z1362⟩,⟨(R Z2135 u73 73),Z6871,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3255,(R (R (R Z7584 u55 55) u83 83) u89 89),Z3255,Z3255⟩⟩,⟨⟨Z590,Z4426,Z590,Z590⟩,⟨(R u32 Z1531 32),(R Z6070 u37 37),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2292,Z7062,Z2292,Z2292⟩,⟨Z3495,Z7739,Z3495,Z3495⟩⟩,⟨⟨(R Z773 u111 111),Z4670,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6518 u55 55) u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z7317,Z2647,Z2647⟩,⟨Z3715,(R Z7837 u55 55),Z3715,Z3715⟩⟩,⟨⟨(R u21 Z1098 21),Z5072,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1950 u54 54),Z6769,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2998,(R Z7442 u89 89),Z2998,Z2998⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨Z152,Z4058,Z152,Z152⟩,⟨(R (R Z1195 u83 83) u85 85),Z5147,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2009,Z6800,Z2009,Z2009⟩,⟨Z3075,(R (R Z7493 u37 37) u83 83),Z3075,Z3075⟩⟩,⟨⟨Z383,Z4258,Z383,Z383⟩,⟨(R (R Z1412 u83 83) u89 89),Z5459,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2203,(R (R Z6927 u54 54) u118 118),Z2203,Z2203⟩,⟨Z3325,(R (R Z7614 u55 55) u83 83),Z3325,Z3325⟩⟩,⟨⟨Z634,Z4502,Z634,Z634⟩,⟨(R u32 Z1576 32),Z6254,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),(R (R Z7099 u37 37) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3563,(R (R (R Z7771 u37 37) u54 54) u118 118),Z3563,Z3563⟩⟩,⟨⟨Z920,Z4751,Z920,Z920⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6606 u37 37),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7350 u89 89),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4110,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1232 96),Z5208,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R Z6817 u61 61) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3134,(R (R Z7534 u54 54) u118 118),Z3134,Z3134⟩⟩,⟨⟨(R u74 Z504 74),Z4314,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1450 96),Z5745,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,(R Z6969 u83 83),Z2231,Z2231⟩,⟨Z3397,(R Z7691 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z679,Z4558,Z679,Z679⟩,⟨(R u96 Z1608 96),(R Z6350 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),(R (R Z7140 u54 54) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3639,(R Z7791 u55 55),Z3639,Z3639⟩⟩,⟨⟨Z1001,Z4922,Z1001,Z1001⟩,⟨Z1848,(R (R Z6684 u54 54) u118 118),Z1848,Z1848⟩,⟨Z2891,(R Z7374 u37 37),Z2891,Z2891⟩,Z3858⟩⟩,⟨⟨⟨Z289,Z4166,Z289,Z289⟩,⟨Z1312,Z5259,Z1312,Z1312⟩,⟨(R u112 Z2076 112),(R Z6855 u61 61),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3205 u110 110) u118 118),Z7555,(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z545,Z4378,Z545,Z545⟩,⟨Z1508,(R Z6026 u61 61),Z1508,Z1508⟩,⟨(R u48 Z2260 48),(R (R (R Z7027 u54 54) u55 55) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3455,(R Z7716 u89 89),Z3455,Z3455⟩⟩,⟨⟨Z738,Z4622,Z738,Z738⟩,⟨(R u96 Z1647 96),(R (R (R Z6429 u54 54) u83 83) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2510 113),(R Z7294 u83 83),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,(R Z7815 u37 37),Z3684,Z3684⟩⟩,⟨⟨(R Z1039 u83 83),Z5059,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1869,Z6739,Z1869,Z1869⟩,⟨Z2983,(R Z7400 u89 89),Z2983,Z2983⟩,Z3880⟩⟩,⟨⟨⟨Z336,Z4212,Z336,Z336⟩,⟨Z1371,Z5304,Z1371,Z1371⟩,⟨(R Z2159 u10 10),(R (R (R Z6877 u54 54) u61 61) u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3262 u111 111),(R Z7591 u83 83),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u74 Z595 74),Z4442,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1535 32),(R Z6086 u55 55),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2318 u61 61),Z7068,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3503,(R (R Z7744 u37 37) u55 55),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4686,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1727,(R Z6537 u37 37),Z1727,Z1727⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7323 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3721,(R Z7852 u61 61),Z3721,Z3721⟩⟩,⟨⟨Z1133,Z5097,Z1133,Z1133⟩,⟨Z1963,Z6773,Z1963,Z1963⟩,⟨Z3009,(R Z7460 u61 61),Z3009,Z3009⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨Z161,Z4068,Z161,Z161⟩,⟨Z1201,Z5167,Z1201,Z1201⟩,⟨Z2016,Z6804,Z2016,Z2016⟩,⟨Z3081,(R Z7498 u83 83),Z3081,Z3081⟩⟩,⟨⟨Z391,Z4270,Z391,Z391⟩,⟨(R u32 Z1419 32),Z5537,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2208,(R Z6942 u55 55),Z2208,Z2208⟩,⟨Z3333,(R Z7621 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R Z643 u9 9),Z4518,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1580 32),Z6287,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7104 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3589,Z7776,Z3589,Z3589⟩⟩,⟨⟨(R Z933 u66 66),Z4768,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1820,(R (R (R Z6611 u37 37) u54 54) u118 118),Z1820,Z1820⟩,⟨(R (R Z2861 u54 54) u55 55),Z7355,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3829⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4124,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1241 96),Z5217,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R Z6833 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3152 u117 117),(R Z7538 u61 61),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4330,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1457 96),Z5860,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2238 u111 111),(R Z6993 u37 37),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3432,(R Z7698 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R Z694 u10 10),Z4574,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1629 32),Z6366,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2464 48),(R (R (R Z7147 u37 37) u54 54) u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3647,(R (R (R Z7798 u37 37) u54 54) u118 118),Z3647,Z3647⟩⟩,⟨⟨Z1014,Z4931,Z1014,Z1014⟩,⟨Z1853,Z6717,Z1853,Z1853⟩,⟨(R u113 Z2927 113),(R (R Z7378 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4178,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1333 u10 10),Z5263,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6859 u37 37) u55 55),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7561 u55 55),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4394,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6042,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2274 112),Z7034,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3462,(R (R (R (R Z7726 u54 54) u61 61) u89 89) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z747,Z4638,Z747,Z747⟩,⟨(R u96 Z1651 96),(R (R Z6446 u61 61) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2550 113),Z7305,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3701,(R (R Z7825 u54 54) u118 118),Z3701,Z3701⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5064,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6743 u54 54) u118 118),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2989,(R (R Z7412 u83 83) u89 89),Z2989,Z2989⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4220,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1375,Z5368,Z1375,Z1375⟩,⟨(R u74 Z2171 74),(R Z6882 u61 61),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7598 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 Z605 74),Z4458,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1549 96),(R Z6126 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,(R Z7078 u55 55),Z2340,Z2340⟩,⟨Z3512,Z7752,Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4702,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u33 33) u50 50),(R (R Z6549 u54 54) u118 118),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨Z2673,(R (R (R Z7327 u54 54) u83 83) u118 118),Z2673,Z2673⟩,Z3737⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5116,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6777,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7467 u37 37) u61 61),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4038,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1149 21),Z5140,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1998 u37 37) u55 55),Z6787,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,⟨Z3044,(R (R Z7480 u54 54) u118 118),Z3044,Z3044⟩⟩,⟨⟨Z374,Z4234,Z374,Z374⟩,⟨Z1383,Z5398,Z1383,Z1383⟩,⟨(R u74 Z2182 74),Z6892,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3317,(R Z7603 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z621,Z4478,Z621,Z621⟩,⟨(R u96 Z1560 96),(R (R Z6149 u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7089,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3540,(R (R Z7761 u54 54) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z883,Z4722,Z883,Z883⟩,⟨(R Z1763 u66 66),(R (R Z6582 u54 54) u118 118),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2678 u115 115),(R Z7343 u89 89),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3761⟩⟩,⟨⟨⟨Z187,Z4082,Z187,Z187⟩,⟨(R u32 Z1212 32),Z5184,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2027 u111 111),(R (R Z6810 u37 37) u83 83),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3092,(R Z7515 u89 89),Z3092,Z3092⟩⟩,⟨⟨Z401,Z4286,Z401,Z401⟩,⟨(R u32 Z1430 32),Z5666,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,(R Z6951 u37 37),Z2217,Z2217⟩,⟨Z3351,(R (R Z7627 u55 55) u83 83),Z3351,Z3351⟩⟩,⟨⟨Z660,Z4536,Z660,Z660⟩,⟨(R u96 Z1601 96),Z6314,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R (R Z7124 u55 55) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3616,(R Z7783 u55 55),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4778,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1828,(R (R Z6636 u54 54) u118 118),Z1828,Z1828⟩,⟨Z2872,Z7364,Z2872,Z2872⟩,Z3848⟩⟩,⟨⟨⟨Z262,Z4142,Z262,Z262⟩,⟨Z1250,Z5241,Z1250,Z1250⟩,⟨(R u112 Z2064 112),(R Z6840 u37 37),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3158,(R Z7544 u37 37),Z3158,Z3158⟩⟩,⟨⟨Z522,Z4350,Z522,Z522⟩,⟨Z1472,Z5973,Z1472,Z1472⟩,⟨(R u48 Z2247 48),(R (R Z7004 u54 54) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3439,(R (R Z7704 u61 61) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z705,Z4594,Z705,Z705⟩,⟨(R u32 Z1638 32),Z6393,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2481 112),(R Z7159 u55 55),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3660,(R Z7806 u37 37),Z3660,Z3660⟩⟩,⟨⟨Z1030,Z4979,Z1030,Z1030⟩,⟨Z1860,Z6729,Z1860,Z1860⟩,⟨Z2958,(R (R Z7390 u54 54) u118 118),Z2958,Z2958⟩,Z3873⟩⟩,⟨⟨⟨Z309,Z4194,Z309,Z309⟩,⟨(R u74 Z1353 74),Z5271,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2131 u73 73),(R Z6865 u55 55),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3248,(R (R Z7581 u83 83) u89 89),Z3248,Z3248⟩⟩,⟨⟨(R Z586 u10 10),Z4414,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u32 Z1522 32),Z6061,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2285 112),Z7059,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3488,Z7734,Z3488,Z3488⟩⟩,⟨⟨Z764,Z4658,Z764,Z764⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6510 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z7313,Z2628,Z2628⟩,⟨Z3708,(R (R (R Z7833 u54 54) u55 55) u118 118),Z3708,Z3708⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5069,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1945 u37 37) u54 54),Z6765,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2995,(R (R Z7422 u61 61) u83 83),Z2995,Z2995⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4052,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1173 u55 55),Z5144,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2004,Z6796,Z2004,Z2004⟩,⟨(R Z3051 u115 115),(R (R Z7490 u83 83) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z379,Z4246,Z379,Z379⟩,⟨(R (R Z1407 u83 83) u89 89),Z5436,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2198,Z6899,Z2198,Z2198⟩,⟨Z3321,(R (R (R Z7608 u37 37) u55 55) u83 83),Z3321,Z3321⟩⟩,⟨⟨Z628,Z4492,Z628,Z628⟩,⟨(R u32 Z1573 32),(R Z6155 u55 55),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),Z7093,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3559,(R Z7768 u61 61),Z3559,Z3559⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4736,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6601 u37 37),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2823,(R Z7347 u89 89),Z2823,Z2823⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4098,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),Z5197,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),(R (R Z6814 u55 55) u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3101,(R Z7527 u55 55),Z3101,Z3101⟩⟩,⟨⟨(R u74 Z497 74),Z4302,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1444 96),Z5733,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2224,Z6957,Z2224,Z2224⟩,⟨Z3393,(R (R Z7631 u61 61) u83 83),Z3393,Z3393⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4550,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),(R (R Z6330 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z7133 u55 55),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3620,(R (R Z7788 u54 54) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z992,Z4910,Z992,Z992⟩,⟨Z1844,(R (R (R Z6676 u54 54) u55 55) u118 118),Z1844,Z1844⟩,⟨(R Z2887 u118 118),(R Z7370 u37 37),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3855⟩⟩,⟨⟨⟨Z267,Z4154,Z267,Z267⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5249,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z6850,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R Z7552 u54 54) u118 118),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4366,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1483 21),(R Z5986 u89 89),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2254 48),(R (R Z7022 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3451,(R (R Z7710 u37 37) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z735,Z4610,Z735,Z735⟩,⟨(R u96 Z1644 96),(R Z6410 u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),(R Z7167 u55 55),(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3677,(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),Z3677,Z3677⟩⟩,⟨⟨(R Z1036 u83 83),Z5055,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1866,(R Z6735 u83 83),Z1866,Z1866⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7394 u55 55) u61 61),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3877⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4204,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1368,Z5293,Z1368,Z1368⟩,⟨Z2136,Z6872,Z2136,Z2136⟩,⟨(R Z3258 u111 111),(R (R Z7585 u83 83) u89 89),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z591 u10 10),Z4430,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1532 32),Z6074,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,(R Z7064 u55 55),Z2295,Z2295⟩,⟨Z3498,(R Z7741 u37 37),Z3498,Z3498⟩⟩,⟨⟨(R Z774 u111 111),Z4674,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1712,(R Z6525 u89 89),Z1712,Z1712⟩,⟨Z2648,Z7318,Z2648,Z2648⟩,⟨Z3716,(R Z7838 u55 55),Z3716,Z3716⟩⟩,⟨⟨(R u21 Z1100 21),Z5077,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1951,Z6770,Z1951,Z1951⟩,⟨Z2999,Z7451,Z2999,Z2999⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨Z158,Z4062,Z158,Z158⟩,⟨(R (R Z1196 u83 83) u85 85),Z5158,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2010,(R (R Z6801 u54 54) u118 118),Z2010,Z2010⟩,⟨Z3077,(R Z7495 u83 83),Z3077,Z3077⟩⟩,⟨⟨Z385,Z4260,Z385,Z385⟩,⟨Z1413,Z5491,Z1413,Z1413⟩,⟨Z2204,Z6930,Z2204,Z2204⟩,⟨Z3326,(R Z7616 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z638,Z4506,Z638,Z638⟩,⟨(R u32 Z1577 32),Z6269,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R Z7101 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3564,(R (R Z7772 u37 37) u55 55),Z3564,Z3564⟩⟩,⟨⟨Z922,Z4756,Z922,Z922⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6607 u37 37),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7351 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4114,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1235 96),Z5211,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z6829 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3135,(R Z7535 u55 55),Z3135,Z3135⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4318,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5746,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2235,(R (R (R Z6987 u54 54) u89 89) u118 118),Z2235,Z2235⟩,⟨Z3399,(R (R Z7693 u55 55) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z680,Z4562,Z680,Z680⟩,⟨Z1624,(R Z6357 u89 89),Z1624,Z1624⟩,⟨(R u48 Z2459 48),(R Z7141 u55 55),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3641,(R Z7792 u55 55),Z3641,Z3641⟩⟩,⟨⟨Z1005,Z4923,Z1005,Z1005⟩,⟨Z1850,(R (R (R Z6686 u54 54) u61 61) u118 118),Z1850,Z1850⟩,⟨(R Z2892 u118 118),(R Z7375 u37 37),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3859⟩⟩,⟨⟨⟨Z293,Z4170,Z293,Z293⟩,⟨Z1314,Z5260,Z1314,Z1314⟩,⟨Z2079,(R Z6856 u37 37),Z2079,Z2079⟩,⟨(R Z3206 u118 118),(R Z7556 u61 61),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z548,Z4382,Z548,Z548⟩,⟨(R (R Z1513 u85 85) u89 89),Z6030,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R (R Z7028 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3456,(R (R (R Z7718 u54 54) u89 89) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z740,Z4626,Z740,Z740⟩,⟨(R u96 Z1648 96),(R (R Z6433 u55 55) u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2519 113),(R Z7296 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3688,(R (R Z7817 u37 37) u61 61),Z3688,Z3688⟩⟩,⟨⟨(R Z1040 u83 83),Z5060,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1870,(R Z6740 u37 37),Z1870,Z1870⟩,⟨Z2984,(R (R Z7406 u54 54) u118 118),Z2984,Z2984⟩,Z3881⟩⟩,⟨⟨⟨Z346,Z4214,Z346,Z346⟩,⟨Z1372,Z5305,Z1372,Z1372⟩,⟨(R Z2162 u10 10),(R Z6878 u55 55),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7593 u55 55) u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z599,Z4446,Z599,Z599⟩,⟨(R u96 Z1546 96),Z6110,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z7069 u83 83),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3505,(R Z7746 u37 37),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4690,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1734 u33 33),(R Z6538 u37 37),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2670,(R (R Z7324 u37 37) u83 83),Z2670,Z2670⟩,Z3724⟩,⟨⟨Z1138,Z5100,Z1138,Z1138⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6774 u54 54) u118 118),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3018,(R Z7462 u37 37),Z3018,Z3018⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z4070,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u32 Z1203 32),Z5173,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,(R Z6805 u61 61),Z2019,Z2019⟩,⟨Z3082,(R Z7499 u83 83),Z3082,Z3082⟩⟩,⟨⟨Z392,Z4274,Z392,Z392⟩,⟨(R u32 Z1420 32),Z5592,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,Z6944,Z2209,Z2209⟩,⟨Z3335,(R (R Z7622 u61 61) u83 83),Z3335,Z3335⟩⟩,⟨⟨(R Z644 u9 9),Z4522,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1581 32),(R Z6290 u61 61),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R Z7105 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3591,(R (R Z7777 u54 54) u118 118),Z3591,Z3591⟩⟩,⟨⟨(R Z934 u66 66),Z4769,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1821,(R (R (R Z6612 u37 37) u54 54) u118 118),Z1821,Z1821⟩,⟨(R (R Z2862 u54 54) u55 55),Z7356,(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩,Z3830⟩⟩,⟨⟨⟨Z247,Z4126,Z247,Z247⟩,⟨(R u96 Z1242 96),Z5224,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R (R (R Z6834 u54 54) u89 89) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3153 u117 117),(R Z7540 u37 37),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4334,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5883,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2240 u111 111),(R (R Z6996 u54 54) u118 118),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3433,(R Z7699 u89 89),Z3433,Z3433⟩⟩,⟨⟨Z695,Z4578,Z695,Z695⟩,⟨(R u32 Z1630 32),(R Z6370 u37 37),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2466 48),(R (R Z7148 u37 37) u55 55),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3649,(R (R Z7799 u37 37) u55 55),Z3649,Z3649⟩⟩,⟨⟨Z1015,Z4932,Z1015,Z1015⟩,⟨Z1854,(R Z6718 u83 83),Z1854,Z1854⟩,⟨(R u113 Z2930 113),Z7381,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4182,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1347 74),Z5264,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6860 u37 37),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3211,(R Z7562 u55 55),Z3211,Z3211⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4398,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6046,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z7053,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3463,(R (R Z7728 u55 55) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z748,Z4642,Z748,Z748⟩,⟨(R u96 Z1652 96),(R Z6494 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2551 113),(R Z7306 u61 61),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3703,(R (R (R Z7826 u54 54) u61 61) u118 118),Z3703,Z3703⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5065,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6744 u55 55),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2990,(R Z7414 u83 83),Z2990,Z2990⟩,Z3885⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4222,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1376,Z5376,Z1376,Z1376⟩,⟨(R u74 Z2172 74),(R Z6883 u61 61),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7599 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u74 Z606 74),Z4462,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1556 96),Z6130,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,Z7080,Z2341,Z2341⟩,⟨Z3514,(R (R Z7754 u54 54) u118 118),Z3514,Z3514⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4706,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1749,Z6561,Z1749,Z1749⟩,⟨Z2674,(R (R Z7328 u55 55) u83 83),Z2674,Z2674⟩,Z3756⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5122,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6778 u61 61),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3031,(R (R Z7469 u54 54) u118 118),Z3031,Z3031⟩,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45431 ok45431)
