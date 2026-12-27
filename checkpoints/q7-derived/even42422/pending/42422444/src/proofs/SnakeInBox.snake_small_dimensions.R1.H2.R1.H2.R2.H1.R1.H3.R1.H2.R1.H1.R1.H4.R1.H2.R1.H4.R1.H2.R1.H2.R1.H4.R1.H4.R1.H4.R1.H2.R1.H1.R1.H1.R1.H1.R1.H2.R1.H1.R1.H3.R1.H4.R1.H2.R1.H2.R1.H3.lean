import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s16148 : Store4 := (node (node (node (node (node (lf 2113546) (lf 954875284410613892) (lf 16712016057) (lf 6051225685288554807304)) (node (lf 10403111059) (lf 14027448523) (lf 3244315) (lf 8707754992490189996044)) (node (lf 160532187643941) (lf 8255135771) (lf 3178861) (lf 7453376403172240179226)) (node (lf 65424633159703) (lf 16577781927) (lf 9150666024534118629430) (lf 8707755023276515573828))) (node (node (lf 11208302727) (lf 128106595147973) (lf 1153060609606910172) (lf 8560036922513145774088)) (node (lf 7896026205551489900690) (lf 16174948557) (lf 3457321) (lf 7231862349700968775702)) (node (lf 57727112241161) (lf 14832853149) (lf 3244411) (lf 7305658340891777351716)) (node (lf 12416639157) (lf 7315742795) (lf 747686058896179222) (lf 9224434995226674561094))) (node (node (lf 110510650499205) (lf 58829979623499) (lf 3187075) (lf 6124994649384040972300)) (node (lf 50029859659787) (lf 7986667591) (lf 3211591) (lf 8707754997987748134934)) (node (lf 8560118009301034123428) (lf 14967038111) (lf 981894683016511560) (lf 9224263839749136498724)) (node (lf 8523341855) (lf 1974385) (lf 1157552658589745188) (lf 8523341855))) (node (node (lf 10537279629) (lf 59928551710733) (lf 3178761) (lf 9076536751577721241612)) (node (lf 10671579287) (lf 8120901705) (lf 3359063) (lf 8707601877799440515098)) (node (lf 1450153) (lf 2105553) (lf 7896026205547059920926) (lf 7453376409769309945894)) (node (lf 1450145) (lf 138554707181748) (lf 1157552660871446598) (lf 1450145)))) (node (node (node (lf 1204359) (lf 179226167279687) (lf 1702428837122228314) (lf 7453178234893030866952)) (node (lf 5704687641) (lf 1695943) (lf 3490079) (lf 8707773006888699510796)) (node (lf 12148056197) (lf 138003676356763) (lf 3441009) (lf 9224263834251578359834)) (node (lf 135802505322663) (lf 66528037642281) (lf 725162012505718792) (lf 9076707919149887209540))) (node (node (lf 1630343) (lf 114912455598217) (lf 17114816735) (lf 7453367386077380771848)) (node (lf 1253401) (lf 16174948497) (lf 3277107) (lf 9076536757075279380502)) (node (lf 92919941079177) (lf 16980353229) (lf 3473789) (lf 9076545771971115532324)) (node (lf 12416622761) (lf 68727060930637) (lf 1157552657650221078) (lf 9224416983027188301898))) (node (node (lf 7379382255801213173892) (lf 50033081278475) (lf 3252619) (lf 6051225687487578062860)) (node (lf 10671579283) (lf 103367511432038939215052822) (lf 3457353) (lf 8707773012386257649686)) (node (lf 8560118009301034107016) (lf 106390194915959185433296928) (lf 7896026197850478526480) (lf 9224281854147646013476)) (node (lf 12819292319) (lf 16175177961) (lf 1157552658723962918) (lf 12819292319))) (node (node (lf 10604380294) (lf 114912724082829) (lf 3178765) (lf 7453232280287582666764)) (node (lf 14966579351) (lf 16711885015) (lf 3514795) (lf 7305658335394219212826)) (node (lf 16174686353) (lf 1990887) (lf 9150404808059149271080) (lf 9224263840848648126502)) (node (lf 1614019) (lf 140204310192311) (lf 1157552661139882058) (lf 1614019)))) (node (node (node (lf 9463472261) (lf 8486466157489704943750) (lf 17114816755) (lf 6125057697579801018376)) (node (lf 1237015) (lf 7583965261) (lf 3260709) (lf 9076861010750892507148)) (node (lf 161631833489447) (lf 1126020867820175514) (lf 3211639) (lf 9224281848650087874586)) (node (lf 1107989974287311014) (lf 1621361843598065704) (lf 1044923633363648520) (lf 9224434994127162933316))) (node (node (lf 1122313) (lf 8560262142083443769540) (lf 2105473) (lf 8560199052099731406856)) (node (lf 119309428007049) (lf 22683533398) (lf 3473729) (lf 7453232285785140805654)) (node (lf 128104447402121) (lf 6376054863) (lf 900827138327379996) (lf 8560172045895129923620)) (node (lf 16711622809) (lf 16175177933) (lf 882794047985975322) (lf 9224435013918372233320))) (node (node (lf 5033271307) (lf 12175328519691929477130) (lf 3318163) (lf 7453178237092054122508)) (node (lf 1946378253) (lf 999917878962077846) (lf 3391821) (lf 9076861016248450646038)) (node (lf 1351821) (lf 2105567) (lf 7895918115857467949080) (lf 9224434976534976888868)) (node (lf 96718788214909369626001440) (lf 2023667) (lf 1044942876494856260) (lf 96718788214909369626001440))) (node (node (lf 13825720454) (lf 130306155323589) (lf 3457297) (lf 9224119711366920847372)) (node (lf 270353) (lf 16711885001) (lf 3228003) (lf 9076545766473557393434)) (node (lf 1482805) (lf 1908967) (lf 8855337975369133785142) (lf 9224281855247157641254)) (node (lf 46734412161093) (lf 9150697582724241866934) (lf 1157562558757945448) (lf 46734412161093)))) (node (node (node (lf 13221601413) (lf 57729259986953) (lf 14020102025498287898684) (lf 9224110701968642834440)) (node (lf 1252047979033116695) (lf 14027448521) (lf 3211559) (lf 6125012669280108625942)) (node (lf 126456052375686) (lf 8389369885) (lf 3424633) (lf 9076861018447473901594)) (node (lf 1107989974220062870) (lf 1080992019110232232) (lf 725164211797442572) (lf 9224281872839343685702))) (node (node (lf 40134926082057) (lf 1663051) (lf 2105597) (lf 9076861008551869251592)) (node (lf 1269787) (lf 14564368581) (lf 3260741) (lf 9224119716864478986262)) (node (lf 128104447385737) (lf 17114587355) (lf 963877534855512118) (lf 7453376408669798318116)) (node (lf 16778772634) (lf 17047617766) (lf 1062938033081122842) (lf 16778772634))) (node (node (lf 42333143965709) (lf 119860593516738) (lf 3449251) (lf 7231862344203410636812)) (node (lf 1302559) (lf 5973401685) (lf 3227987) (lf 7231862351899992031258)) (node (lf 166030416937007) (lf 1810593) (lf 9371765728147973521432) (lf 8560172046994641551398)) (node (lf 2105535) (lf 16711852213) (lf 909835981346619425) (lf 2105535))) (node (node (lf 9731940489) (lf 8707854109071898132620) (lf 3211543) (lf 9076680866765797359628)) (node (lf 1319057) (lf 6241869851) (lf 3178857) (lf 8560172040397571784730)) (node (lf 1499191) (lf 2023655) (lf 9371900852629469298742) (lf 9076861025044543668262)) (node (lf 117111747322053) (lf 16712130793) (lf 5682272789415183171592) (lf 117111747322053))))) (node (node (node (node (lf 1106053) (lf 1630279) (lf 9445854497302006923448) (lf 6125012661583527231496)) (node (lf 10335994003) (lf 13893198023) (lf 3293467) (lf 9076689873965052117004)) (node (lf 19596214309) (lf 67626072629275) (lf 3244397) (lf 8560181047596826542106)) (node (lf 135802102669479) (lf 15503777959) (lf 9372026953419035902006) (lf 9224263857341322543172))) (node (node (lf 13355786375) (lf 110514274869385) (lf 2089087) (lf 8707610875103090622472)) (node (lf 7896026202252887867526) (lf 14027432081) (lf 3506479) (lf 7305649325995941199894)) (node (lf 57727112224777) (lf 14832804045) (lf 3277179) (lf 7453232293481722200100)) (node (lf 12416639145) (lf 8255266891) (lf 1157516373765963798) (lf 9224480031222948347974))) (node (node (lf 110512261177481) (lf 50032947060747) (lf 3195139) (lf 7305586270103599759372)) (node (lf 1270031589472165898) (lf 5839052823) (lf 3260743) (lf 9076689879462610255894)) (node (lf 8560081976655523119240) (lf 17114587343) (lf 7895891089861657165840) (lf 8560199067492894195748)) (node (lf 1564855) (lf 13577380161132188991536) (lf 1062939682818326564) (lf 1564855))) (node (node (lf 13758505101) (lf 59928551661581) (lf 3211529) (lf 9224110704167666089996)) (node (lf 12819095707) (lf 8120901657) (lf 3318163) (lf 9076536759274302636058)) (node (lf 1450129) (lf 1712289) (lf 9371765731446508404766) (lf 8560181054193896308774)) (node (lf 2105521) (lf 138555109834932) (lf 1157554859894734918) (lf 2105521)))) (node (node (node (lf 1597575) (lf 179226167328839) (lf 1702429936633856090) (lf 8559982879317617229832)) (node (lf 5704687645) (lf 1827023) (lf 3522847) (lf 9076707888363561631756)) (node (lf 98967322140804) (lf 1126021967399051466) (lf 3457393) (lf 8560199061995336056858)) (node (lf 135802505322647) (lf 62129453998121) (lf 747686057956655112) (lf 9224281871739832057924))) (node (node (lf 11208417415) (lf 128107668906181) (lf 17114816703) (lf 8707745983091911983112)) (node (lf 1677910025) (lf 185823505596500) (lf 3309875) (lf 9224110709665224228886)) (node (lf 128104447402149) (lf 14832738461) (lf 3383707) (lf 9224119724561060380708)) (node (lf 12416622745) (lf 13429788193594314408012) (lf 1107974029086474262) (lf 9076861044835752968266))) (node (node (lf 7379454313395251101828) (lf 58829174300683) (lf 3260675) (lf 6125012663782550487052)) (node (lf 14698143899) (lf 135804250415255) (lf 3244363) (lf 9076707893861119770646)) (node (lf 1450149) (lf 1827037) (lf 9371765723749927010320) (lf 9076843009546522525732)) (node (lf 17114325151) (lf 16175177937) (lf 1107976778603741222) (lf 17114325151))) (node (node (lf 113260302041222) (lf 121509793849541) (lf 3293453) (lf 8560036924712169029644)) (node (lf 8191210140627843104918) (lf 14564384921) (lf 3539297) (lf 7453232287984164061210)) (node (lf 20535754804) (lf 1892547) (lf 9371765736944066543656) (lf 8560199068592405823526)) (node (lf 1630403) (lf 135805189939383) (lf 1157554862176436328) (lf 1630403)))) (node (node (node (lf 11074084997) (lf 1646665) (lf 17114816731) (lf 7305649318299359805448)) (node (lf 30238650343447) (lf 7583965257) (lf 3309861) (lf 9224434963340837355532)) (node (lf 100066833784966) (lf 1126021967331803290) (lf 3252619) (lf 8707908122574102265882)) (node (lf 1107989974287310998) (lf 136904835670185) (lf 1157552656710696968) (lf 8560199086184591867974))) (node (node (lf 22541666230281) (lf 7969930299079227113608) (lf 1056895) (lf 8707773004689676255240)) (node (lf 828750302635278472) (lf 1744981) (lf 3178821) (lf 8560036930209727168534)) (node (lf 97318121808009) (lf 8523603999) (lf 900827138461597726) (lf 8707745998485074772004)) (node (lf 1564827) (lf 138554573168844) (lf 891801247240732698) (lf 9224480049914646020200))) (node (node (lf 5033385995) (lf 12175328519692063694858) (lf 3326211) (lf 9076491715581447454732)) (node (lf 85837127663781805736280076) (lf 1108004270018969750) (lf 3457357) (lf 9224434968838395494422)) (node (lf 1941669) (lf 1826977) (lf 7895963151853741735960) (lf 9224480012531250675748)) (node (lf 1564857) (lf 2056435) (lf 1157552660737228868) (lf 1564857))) (node (node (lf 1187857) (lf 130305886822541) (lf 3490065) (lf 7305793435686459179020)) (node (lf 1319071) (lf 14564270233) (lf 3260771) (lf 9224119719063502241818)) (node (lf 434213) (lf 16577798375) (lf 9150485880549023481910) (lf 8707908129171172032550)) (node (lf 178125984563269) (lf 9372058511608756486326) (lf 6124949611188743929864) (lf 178125984563269)))) (node (node (node (lf 13221798021) (lf 57729259970569) (lf 16980599021) (lf 7231871349203642138632)) (node (lf 118208171532435) (lf 16174948559) (lf 3260711) (lf 7305604289999667413014)) (node (lf 1384489) (lf 14832853205) (lf 3473785) (lf 9224434971037418749978)) (node (lf 8120639541) (lf 1117020816129196200) (lf 891801246301208588) (lf 9076843028238220197958))) (node (node (lf 1188989886728896521) (lf 50033081294923) (lf 2105593) (lf 9224434961141814099976)) (node (lf 17044376608779) (lf 14832804037) (lf 3293509) (lf 9076680872263355498518)) (node (lf 128104984289417) (lf 14967070879) (lf 981891933365026870) (lf 8560181053094384680996)) (node (lf 8389107741) (lf 16108011726) (lf 882795691481792545) (lf 8389107741))) (node (node (lf 1206980094371930122) (lf 1679437) (lf 3482023) (lf 7305649320498383061004)) (node (lf 52231030431767) (lf 5973401673) (lf 3277139) (lf 7305649328194964455450)) (node (lf 7583703087) (lf 1777873) (lf 7895918118056491204636) (lf 8707745999584586399782)) (node (lf 1515697) (lf 138555110080724) (lf 909835987185123398) (lf 1515697))) (node (node (lf 11879456905) (lf 8707854109071898083468) (lf 3277079) (lf 9224254819355742208012)) (node (lf 1351717) (lf 6376087579) (lf 3211625) (lf 8707745992987516633114)) (node (lf 3691307031) (lf 1892551) (lf 8043744286519220420662) (lf 9224434977634488516646)) (node (lf 954875284611965122) (lf 16712130745) (lf 6051207670890045292552) (lf 954875284611965122))))) (node (node (node (node (lf 1204357) (lf 1468220762757857351) (lf 2056315) (lf 7231817306008113594376)) (node (lf 3557007385) (lf 14966972619) (lf 3326235) (lf 9224263826554996965388)) (node (lf 12148088997) (lf 138003542139083) (lf 3285391) (lf 8707755000186771390490)) (node (lf 135802102669463) (lf 1908841) (lf 9372062982216054931510) (lf 8560199085085080240196))) (node (node (lf 1237127) (lf 128106595147913) (lf 14093889002893308837950) (lf 9076545756577952743432)) (node (lf 7896026205551489900678) (lf 16174948553) (lf 3162419) (lf 7453223278585886048278)) (node (lf 89464347826477860678565896) (lf 16980353237) (lf 3391869) (lf 8560036937906308562980)) (node (lf 12416639129) (lf 1941613) (lf 891801246972297238) (lf 8707908148962381332554))) (node (node (lf 110512261243017) (lf 58829040082955) (lf 3219847) (lf 7453160222693544607756)) (node (lf 1270064574820999178) (lf 7986667543) (lf 3293511) (lf 9224263832052555104278)) (node (lf 8560118005452542083208) (lf 14966972575) (lf 7895918111459421437968) (lf 8707773020082839044132)) (node (lf 1564831) (lf 13577380161132188794928) (lf 891803996489564198) (lf 1564831))) (node (node (lf 13758603405) (lf 100344827939109294114897932) (lf 3293449) (lf 7231871351402665394188)) (node (lf 14966579355) (lf 14564384981) (lf 3375457) (lf 9224110711864247484442)) (node (lf 1974449) (lf 9445732885817342951584) (lf 7379517376979811090472) (lf 8707755006783841157158)) (node (lf 2105505) (lf 69826975031351) (lf 1107994370789785670) (lf 2105505)))) (node (node (node (lf 1597587) (lf 8486430125394151096454) (lf 140204713140467) (lf 9076491713382424199176)) (node (lf 151738242203672) (lf 5436465229) (lf 3178789) (lf 9224281840953506480140)) (node (lf 1368103) (lf 999920078253801626) (lf 3482023) (lf 8707773014585280905242)) (node (lf 135801968320663) (lf 66527500509225) (lf 882794046778015752) (lf 8707908145663846449220))) (node (node (lf 13355901063) (lf 119310502109321) (lf 17114783935) (lf 8560181037701221892104)) (node (lf 84628054252200188107210760) (lf 22683500628) (lf 3326259) (lf 7231871356900223533078)) (node (lf 128104984289447) (lf 16980353181) (lf 3539327) (lf 7305793448880598712356)) (node (lf 16711622837) (lf 1639378441399517260) (lf 1157560354231730198) (lf 9224434997425697816650))) (node (node (lf 7379454317793297612932) (lf 58829979607051) (lf 3285391) (lf 7231817308207136849932)) (node (lf 14698111123) (lf 135804116066455) (lf 3293515) (lf 9224281846451064619030)) (node (lf 1450125) (lf 1827033) (lf 6198808653873847435288) (lf 9224416962136467374116)) (node (lf 499761) (lf 16175145137) (lf 1157560355305472038) (lf 499761))) (node (node (lf 13825605766) (lf 130305886871749) (lf 3408145) (lf 8707610877302113878028)) (node (lf 270367) (lf 14564368585) (lf 3162467) (lf 8560036932408750424090)) (node (lf 2506804) (lf 1990851) (lf 963870381587218478) (lf 8707773021182350671910)) (node (lf 1663171) (lf 9372063017957968363734) (lf 1108013062487457896) (lf 1663171)))) (node (node (node (lf 13221568645) (lf 57729259987013) (lf 1144052860663513306) (lf 7453223270889304653832)) (node (lf 47832447049751) (lf 7583965201) (lf 3326245) (lf 9224479999337111142412)) (node (lf 126455112851590) (lf 6241820749) (lf 3342711) (lf 9076843004048964386842)) (node (lf 1107986675685179542) (lf 1117024664621465800) (lf 1157554855733985288) (lf 8707773038774536716358))) (node (node (lf 40133852274697) (lf 8560262142083443769480) (lf 1056881) (lf 9076707886164538376200)) (node (lf 972878685320454294) (lf 761941) (lf 3195205) (lf 8707610882799672016918)) (node (lf 101716168319113) (lf 14967070935) (lf 963877533244899358) (lf 9076680879959936892964)) (node (lf 2056383) (lf 17114734799) (lf 909815645750247450) (lf 9224480052113669275756))) (node (node (lf 1155085) (lf 113263389532354) (lf 3350935) (lf 9224065668171392303116)) (node (lf 120957017759898) (lf 9076798002144061472918) (lf 3162451) (lf 9224480004834669281302)) (node (lf 1941645) (lf 1810649) (lf 7379517368183718068248) (lf 7305793449980110340134)) (node (lf 1564849) (lf 16846348531) (lf 1157554859760517188) (lf 1564849))) (node (node (lf 10035389090458612408332) (lf 8707854109071898132676) (lf 3293461) (lf 7453367388276404027404)) (node (lf 1319069) (lf 16711884953) (lf 3309923) (lf 7305793443383040573466)) (node (lf 12416622757) (lf 15638257863) (lf 9371846809433940754486) (lf 9076843010646034153510)) (node (lf 178126521434181) (lf 2039929) (lf 7453115184498247565320) (lf 178126521434181)))) (node (node (node (lf 1122439) (lf 99135754527527676485877768) (lf 16980599005) (lf 7305658325498614562824)) (node (lf 6715326495144419672198) (lf 14027448465) (lf 3309863) (lf 7453178242589612261398)) (node (lf 22542605918217) (lf 14832853197) (lf 3187075) (lf 9224480007033692536858)) (node (lf 8120639529) (lf 1117024664621220008) (lf 1157552656979132428) (lf 9224416980828165046342))) (node (node (lf 1188989886728962057) (lf 58829174317131) (lf 2105585) (lf 9224479997138087886856)) (node (lf 50029859676187) (lf 120960776315076) (lf 3342661) (lf 7453376400973216923670)) (node (lf 128105521160329) (lf 14967038159) (lf 1144021519950659638) (lf 8707755005684329529380)) (node (lf 4228243487) (lf 17047617742) (lf 882795695575695396) (lf 4228243487))) (node (node (lf 1207006483456303114) (lf 59928551710789) (lf 3514795) (lf 7453223273088327909388)) (node (lf 10551960982613844549658) (lf 8120901719) (lf 3293523) (lf 7453223280784909303834)) (node (lf 7583703081) (lf 2105561) (lf 9371765730346996776988) (lf 9076680881059448520742)) (node (lf 1515681) (lf 138555110080692) (lf 909835985037639750) (lf 1515681))) (node (node (lf 114908697043081) (lf 1695823) (lf 3293463) (lf 7453376395475658784780)) (node (lf 160532187643941) (lf 8255135819) (lf 3309929) (lf 9076680874462378754074)) (node (lf 7986405415) (lf 1892519) (lf 8855401025763917086774) (lf 9224480013630762303526)) (node (lf 918844288368394372) (lf 136905775456441) (lf 7305586267904576503816) (lf 918844288368394372))))) (node (node (node (node (lf 1597573) (lf 179225630408775) (lf 13946306041455445885018) (lf 7305604282303086018568)) (node (lf 5704491033) (lf 1695947) (lf 3391773) (lf 8560199054298754662412)) (node (lf 11342749829) (lf 138003676356811) (lf 3408241) (lf 9076689881661633511450)) (node (lf 105015642742935) (lf 66528037642313) (lf 9372080996614564446262) (lf 8707773037675025088580))) (node (node (lf 1368199) (lf 128107132035269) (lf 17114816759) (lf 9224119709167897591816)) (node (lf 7896026205551422750854) (lf 14027399313) (lf 3195187) (lf 8560027923010472411158)) (node (lf 101716168335525) (lf 14832803997) (lf 3416479) (lf 8707610890496253411364)) (node (lf 16711622839) (lf 62129722712141) (lf 1157533965952270358) (lf 9076843030437243453514))) (node (node (lf 6198790635083801870468) (lf 58829979639883) (lf 3227907) (lf 9076473701182937939980)) (node (lf 1270064574955216906) (lf 65426780905495) (lf 3342663) (lf 8560199059796312801302)) (node (lf 8560118009301034123400) (lf 17114587295) (lf 7379517363785671557136) (lf 9076707901557701165092)) (node (lf 2089151) (lf 111225898279994892218925104) (lf 909818394999078950) (lf 2089151))) (node (node (lf 918820095555379332) (lf 114912724082885) (lf 3326217) (lf 7305658327697637818380)) (node (lf 12819095703) (lf 14564384969) (lf 3473761) (lf 7231871359099246788634)) (node (lf 16174686377) (lf 2900074) (lf 8855256902879259574312) (lf 9076689888258703278118)) (node (lf 1153025970560958624) (lf 1684412239320891446) (lf 1157560357452955718) (lf 1153025970560958624)))) (node (node (node (lf 106662426886276) (lf 8486466154191170060422) (lf 17114833147) (lf 9224065665972369047560)) (node (lf 151738242203676) (lf 5436448841) (lf 3195173) (lf 9076842996352382992396)) (node (lf 161631296618535) (lf 1126021967399051418) (lf 3506545) (lf 9076707896060143026202)) (node (lf 855785096552431766) (lf 1621357445551554600) (lf 891801246032773128) (lf 9076861041537218084932))) (node (node (lf 13356032135) (lf 128106595131529) (lf 9445881521099733975230) (lf 9224263824355973709832)) (node (lf 101715094462601) (lf 22683533396) (lf 3350935) (lf 7305658333195195957270)) (node (lf 128105521160359) (lf 6376087583) (lf 963877532842246168) (lf 7453367401470543560740)) (node (lf 16711622825) (lf 16980517101) (lf 747686059164614682) (lf 9224480033421971603530))) (node (node (lf 1812045835) (lf 12175256455500821782538) (lf 3293443) (lf 7305604284502109274124)) (node (lf 981871590655615122) (lf 1108007568621101254) (lf 3342667) (lf 9224416954439885979670)) (node (lf 1941681) (lf 1827025) (lf 7895909108658213191704) (lf 9076861023945032040484)) (node (lf 466993) (lf 9445818463007429755056) (lf 891820489163980868) (lf 466993))) (node (node (lf 13825720464) (lf 112713566560397) (lf 3440913) (lf 9076545758776975998988)) (node (lf 270361) (lf 16711885013) (lf 3195235) (lf 8707610884998695272474)) (node (lf 2506806) (lf 16242229442) (lf 9371765743541136310324) (lf 9076707902657212792870)) (node (lf 1613893) (lf 9372063017957968363702) (lf 1157560359734657128) (lf 1613893)))) (node (node (node (lf 11074117765) (lf 40136939708425) (lf 2072701) (lf 9076536749378697986056)) (node (lf 1252047979033067543) (lf 14027448525) (lf 3162407) (lf 6051225692985136201750)) (node (lf 1035927981128999046) (lf 8389369933) (lf 3408249) (lf 9224416956638909235226)) (node (lf 9076653869361651826838) (lf 1117024664621465768) (lf 1107974028146950152) (lf 9076707920249398837318))) (node (node (lf 40134926016521) (lf 8560262142083443753096) (lf 2105599) (lf 9224281838754483224584)) (node (lf 972878685320454280) (lf 696389) (lf 3227973) (lf 9076545764274534137878)) (node (lf 128105521160357) (lf 14967070927) (lf 878301994975412276) (lf 9224254832549881741348)) (node (lf 2056347) (lf 139654084739278) (lf 1157552657918656538) (lf 2056347))) (node (node (lf 15944059559947) (lf 119860459299010) (lf 3416479) (lf 6125057699778824273932)) (node (lf 120957017759884) (lf 1108007568553853078) (lf 3195219) (lf 6125057707475405668378)) (node (lf 129754184581260) (lf 2105565) (lf 7896026202248525037592) (lf 7453367402570055188518)) (node (lf 1564833) (lf 16980533461) (lf 1107993271278157892) (lf 1564833))) (node (node (lf 82209907429036952849055752) (lf 8117504253868195217548) (lf 3326229) (lf 8707745985290935238668)) (node (lf 1319065) (lf 1794139) (lf 3342691) (lf 7453367395972985421850)) (node (lf 12349513892) (lf 15638257831) (lf 9371864823832450269238) (lf 9224416963235979001894)) (node (lf 178126521466949) (lf 13872528070709319761976) (lf 9224002615577585745928) (lf 178126521466949)))) (node (node (node (lf 10134560903) (lf 114912455614661) (lf 16980484317) (lf 7453232278088559411208)) (node (lf 7895918115861830975622) (lf 14027432137) (lf 3326247) (lf 6125057705276382412822)) (node (lf 57727112241189) (lf 16980353243) (lf 3219847) (lf 7231871364596804927524)) (node (lf 8120639513) (lf 8255283307) (lf 1157554856002420748) (lf 9076861042636729712710))) (node (node (lf 84122371432581) (lf 43435877294091) (lf 3162371) (lf 6051207673089068548108)) (node (lf 50029725442059) (lf 1761367) (lf 3162439) (lf 8560181045397803286550)) (node (lf 6789194545579406164104) (lf 17114587351) (lf 918844288233209928) (lf 9076689887159191650340)) (node (lf 8523341871) (lf 17047535822) (lf 891802896977936420) (lf 8523341871))) (node (node (lf 9731940485) (lf 42336231399437) (lf 3547567) (lf 8560027917512914272268)) (node (lf 10551960982613844549654) (lf 8120901717) (lf 3342675) (lf 8560027925209495666714)) (node (lf 7583703057) (lf 1777825) (lf 9372026939125384740892) (lf 9224254833649393369126)) (node (lf 2105529) (lf 136355683926196) (lf 1044943976006484038) (lf 2105529))) (node (node (lf 7674638256168252833928) (lf 14027448523) (lf 3424537) (lf 8560181039900245147660)) (node (lf 19596116005) (lf 6107521051) (lf 3342697) (lf 9224254827052323602458)) (node (lf 7986405399) (lf 16577781959) (lf 9371927874227233570870) (lf 7453376426261984362564)) (node (lf 954873085387358340) (lf 136905775325369) (lf 9224047651573859532808) (lf 954873085387358340))))))
set_option maxRecDepth 524288 in
private def p16148 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10e42c3843d0b06010c2ba80450aee09ec02a843b0b0a0e1c0ef80630a96021c0ce819b0ad617a42b74045875207c42ea4043839e10dc21e85830872161c29e80770aee0ea40218579008a0adc2ea4045887610e40ef83e30402006c0bb404386c2010c018835d008a08d41c280d303de10dc21e858300ee15dc14884390b0e0ea418b843100b2015413284d109a6115c22d85070a520f1c0e68418808b034c0e78437087a160c21c858700ee15dc1d48043006210ec2c281e303be088401485eb071215ac022814680b310dc03b8577008600c41b081e503c601fc02c854a81a70d741ab82bc815b02040074077808600c40e7843706c20d741ab83c308aa152c03b827b046e01541c28075008600c421b843b0b0a0d740f281df05c6170203ac437087a160c14a815f01e210ec2c2843100e9021e21b843d0b060a540af80f10876161421882df00eb0fdc28c845908de01d203bc437008600c41ae835703ca077c0fc8579016e1564043829280cb00bc022c3830231010e0e784370876161421e85830872161c1b0835d03c6077c16e8385071215ac0218595046e05241d48577020a07e41f14043886e10f42c1843b0b0a0b741c4856b0872161c2188527008a010c2ac854b01de0a5403285770752016402a807708e6117428783c480b310dc21e85830872161c1d481cf0b3e01640694065886e10f42c1843b0b0a0b741c4856b0086152c02285590be2149c0e7836106ae019413d81f90159034e422855c815b10e421d81cf03c60f8c082815680cb10dc21e8583052a10ec2c282e301de015403b846d08de11c422b845908b6121c23f84b109ce02b406980650ab9034e0488439086e161c218835103ca076418c81bb0692034c0e880db017203ac2b142dd86ba0d5c1e182dd0a4a0af21e1c437087616141ae81e503be067c2f885c085bb10dc21d85850af20b7c21c8587087a160c16e83a90aee073c21881e307ee146422c846f0a12164c22a854b02be0f8c1ed83c306d2055c08283968a1310dc21d85850af20b7c21c858708620fdc28d845b0942146422c846f087a160c16e83a90aee073c0f185270786055c07d812507c604142b543c380aa018c2a580f10a2d0b760e784370876161421e85830862165429383c30a12116428c85f105ba15e416f83f685bb10dc21d8585039e16542f885eb044a08bc2ea85e304260acc2e982dd109b08240fa884b8f9e12fa2f8c19d033e15ac02285588ba7073c2ca8437087a160c29383c30a12116428c843b0b0a10c41fb43c3886e10f42c184310785149e0ae815f0ad6010c2a54525839e10dc21e85830872161c0fc85770752165411785ea8a2f0a5403b41cf886e10ec2c2843d08720d741ab83b3039e0b7c17085790aea07e415e41cf887a10e41d9843706ae07940e782938aba019406b41cf8be20e9421b843b0b0a10f42c184390b0e10c41ae81e503be0c640dd84190a2e14940e7819d033e115c2b585590a0e02dc1e38045052615d228bc1bb06320fdc20c85170a4e14922e0c0b70ab111561b081e503c6018c03f40fd8b82174c22a80fc8977124c24ac4e30975115624a845503ed17c6425835d06ae0af421b843b0b0a10f42c183890ad610e40ef85f0909710f421c83b3086e160c21d8585070e15d41c4856b03be07e42f8c3e30bd304140bb457f8bd217c421b835706a20c2c17e857e909307cc259c3670966211e28e84ec908b0d5c0f280d689b70ac4225c00109b6141422543b786f20eda421c0e1019d205624b84618a3a118224fc49f102a0822420c161020a04fa108c1eb0421035607a80d4907f0f4c1b743cf887a0a941e7483d83f20c8c13b483b887a0f3a41cc1e903fd11e628f8478906f0bfc3a44835818e1364240c513090120ce1ea836e816703dc059483186760c32417c37d06dd20b626584d890570dec1b7482986f20dba413c1ed04b110ce213837907e510962198424904b1364295c5130a41138629584e08a03147428044ef89de0d9a23dc50508f5208e1b08357003e003c00a801104f520860f1801b0032055a262c4e30989111e2238480903f09f43de481d81b2031a22ac4550979206e22a849e9033127c40bc20b102b11542634445888a1306260820a902712a42268581889600021c5c43d08760e2c1c6858090230b04407c20b101b0ac4405c4c10a3e135a265c51309952026027880783ee11062598441087f10fc000480588aa1252401c7cf09a90176027805c8f9700043e581029003013c06880c48fff05f416087f48ffb007c00747fb89c61372279c4f306cd1fe61b382af09e713cc3fbc50509b512661b384990a3e13ba3fac2b10fe705bc3f8c4dd09c612aa3f7c17d0fb30d9c3ec816e8fdb006400747eb89321114253816e8fd3034404747e7888a126408847e582f616b23f1c17d02dd1f8627983668fbf12943eec51d091911a628e84688fb70e8422447d989e61f5e28284a8888f144c22347bd8f7a094a266c4e309991f5612e82508fa700a4007444984a2132c22487d1888e00023dec7bd09951f3e28e84b28f871f0c24c445186ce13d4227c451089e00023e6c025001d1f2e246851d087d0176068805c8f93007400747c784161f1626087c3888a110e22180008f8313bc3dfc51f09811ef622487bb89e20d9a3dcc51f09311ede21e84370771) (q (ReplayFast.packedGroup 6 0xdba2bfc1eb107d14063f087f709f10eb628083ac8afb0bf42bdc051089115ae2b5816c8af3206c27f45178236145a254c4a90415134e26988268aef046c07f41938326045a205c1d9081515d6011820e8ae712cc0fa45718046003a2b7c2fd056115b60bd87d88ad71fc4157448f81fe1f9c24745698f8604422b3c44d098d04a609480210229158e42582068ac3081c28284be8abb08544244559834e0f1a1f3c3f507cd128e16284a28a970b14156453d82f2045a294c17d0221149e0c081108a4b0dc41b74523853620ea290c7d70a3f05fc0b7451d86f608321e7c17d02d5059e00d83cf02ce07f428dc2a110751466130825d0cc9145e0b8810a8a2705f4288c1110a07046c281810a82570ddc09544f7858a13da287c2c1041104ae09581148997132c12843cf82ca0f3a286c1370a1705d4085450985ee0aba276c2ad04260afc1074199845e13b20cac19903a60652283c12102211406280808489e71f7427945058f9e07ca220c44103e5140e0b8816a88fb0bfc23e44fb840213e615982ae89ef060404c44f5802a088c41c421f843e0832279c11d01fd13c615987f7055913b600a883889cb0dd427244eb88f20262274c27d05c1139e044816a89cb088410744e381b6082226ec25b05660802269c2f7056113460f4836e8993084c1598838871b0f9c1c68110891b084c24688388983085410444bb84320822258c0f3013e1692231c46306cd12be0fe820104260acc256c2090953202c15644a38156025c23d85808943113c255816a893f03840f1448d85660ab2245c1a30325049e0ba8127021512260b5808905590cb619680d6890f05c41ef4485842e0822241c25d056e07da23fc12301fd11f6129882d078911de0b9847287830f041dd4475856e116a239c16b08e31f7c081446f83d220fa236c1730f9511ae277814107cd0eae20b83c10755119e00d820088cb09740fb44638ff60ab222fc44308bb1efc104445b855a200c0fb445984ba07ca1e2c2ff056101661e2805908050f1621a83c4800312bc0004457895e12b222ac4af0909114e2578476889b12bc233444789c6120a21ec4e308f910ee27184748873138c235443789c61192218c5130a0510be28f84fa8843147c23144198a3a13e21b3c4f506cd0d2627583488807139c1a443f789ca0d22000c453000103b60f487ec81bf03b406f41cd803207320ffc01b03fd0f960d4884087af0a7c41e407f81f201fa0fec1e903f909560f6825481d703cc075420183d208020fdc1e903f5083e0f5820e841b07ac10640b781ee02da05ac0f70169095e0f68256878f10ec20143c3886e10ba1d4c439084103f60f480fc873b0d9c08284ec87170dec144802904210b761b387d909ea13c4271851309ba148416e82b0871301e4034435785820d5a1b0c25d0fb50d763df848e86af0bf4407425983da0964065807086a3009c08c403980721eda021c04302dd0cbe3e28206862f0bdc3fa42e383da0dba148c2c70415077e25387e283b3141429141bf802a1ff201cc37d0071056e02f815682b3040c1b38847091900e61bd8039086e0da421c81b7082a10f421b835706a20ef4143830c820b147424680fe81bb1ee425a403986f200e2066c27d104d010e40b84ac807f00941b0403983b2077c0c8843d086e0d741a88371077a09f40dc80b9007e020406680c905aa041401c804301ba0c5c2f340dd85820e22021c56d0afa15842bd81bf02b603b419780dd02b2122427484a2807f07640ef819106d6010c148803f020a0b8c2e485ef0b521f8c253851f0bc20b1c2604317858a169a082c3170b4605fc0824389858616b21c3c40b104a0ac201fc0e1004a00fc0f1436181020384053431989e60ac2171c43d08760b8c1c58571071215ca18bc17d02090b8e21e843b0ace15a41c3856483cb1264088403f86d6003c0f2835d03be027401f80b685c30094070807085bf13dc1b342dd87ca102a149c2bf04150a461b5836106ba08c40a4823484cb0f5c1b74237853e0c741b240d781ea035a0cfc3d5033d03f600a80fc83f30d2c1a7827883e30b9c19e829906c9078e01280688187000422380c283a3009405641cf893e04420e6c26f00cd06ee1e8819f86e60dba0cec1eb002a088c0fe419b87a20dba0bbc3d303d620aa0aec45f0915052600a87c88283147c2884125855a1fc40b541058fca173207ec22f03f903be25d810081b71f041b340d386e20e5a043c4b303ed0216276836680ef1134254816c80eb12ec07f405988b6142a022c50d0991010e0f181df0282051c00987c8807300e421d8439087a010c1ca836907ba0e740ef85e8807301141598437087a160c21d8585008615d41c382e1039e10e42c3836106ae17ac1d48577007209ec02a80630a9601d40ce819b0ad615bc08280fc807310dc21e85830872161c0e7843b0b0a010c2ba83870bd60ea42bb82e103be00e402a826f00c615fc2a583d300ea0f740ce85e90ad500e621b843d0b0610ec2c280430aea0e1c21c8587039e17ac1d485770a7a0d741ab81e503c6077c0ab859d01ae157406885b70072156405b80b50102208a01cc0fb086e10f42c1843b0b0a010c2ba838705c210c40cf808507ee15bc28d810508b615ac250815d00720492022c4370086073c29e8045104207fa022c4370af20d5c1b081cf086e) (ReplayFast.packedGroup 6 0x85422048fb82f611da248c39f0fb101de03b849091f30a1c4138413077d23de22788f5823e124c07f41038926040a475c11f11d523ce08c81a3022913ae27584a691e3109c1dc48ef823614a2476c301073e1fe2475c17b0221033610a82b70199060e0c18118916b131c26f88b48d4f1b7c04086a685970b2c19d480d8586203405a48e981520232473c0cb00e1239615b88c310ee0bdc12b825b03ee12f4471c8050205238646182b08a0b01e400282570a0a03521b0c2ff00a60d8245ec44f1179237e1d082de91bb0adc0fa48db858622e246cc217056e0bca46bc2ff00a6222a059c0b3008d14161908066889b02ac10d889d089a00f2265c2c304151116161844510a512fe15b84ca83270b0c10a80b5032612fc12d8504913f0adc44f426f850e09ba265c287113d112e2258852896f132c25b48d5856e212e10a82f383ea212c05a4075842a047c03a40b585860822059c0b3016a0bcc02548d385ca0af2468c34b06aa0b42467c3a10965200e42982171005233610a85728fe31fc41564205842e11020c9c25704aa0bdc13e82b110160812096c1d503b604b40c948cb884e1052464c4bd03e9231e25e880508ae14f22d4c1f70b520aba462c2ff04a114f6080811b0a7a05aa461c4d50fba040a241c3a10966120a460c05308a122fe1608462917b124c08048bb86360c8c12b48b9916e137c1e248b780a6000213fc17d039d09a613f826904a922d610584d384fa134a459c21503ea212c28748b1842a158e2b181f4915f0fd419d459f810e167c3fc484f8866213c19d42258046089410748ad805a083a455c0dd03e922a612082451115229e1d0825d010d229617e83a30ff103be08f821501dd033606681f491470c043fa48a1860215aa44fc2551133209c12d82f70bc5223e3fc80870b530bdc12d825681e30b0c15684d709aa1efc3e781f70b52082a02cc0f100b111f6029847c8fbf0dc444c4313852e0c4a056c011015901963ef80648b4700442d1482586e6223a2dcc3730b7105160138114828705140ed8142896303dc25847c58f8a2092219c3d508650cee1ea833a8a8b0dd42a248838396220a423c1e9108d02960d880a49093071c424489d843607d244dc325075122661e4839686270a640fe431186260d2c188489790520f0a22dc25b08b512be16084ae912b0e041b7440d8792149414a840d076513461b884d0912307b40cd429587920dc41dc415f850e209a02cc15f052a0162447c3f9072916e61fc83968b6b05c41f044a9858212a22d8c5b50b72096c447825d02a222442d843ad882e0eb2449c5cd0751224607c80f503c2055c00c8066911f16d42cc82610b71045e0988377022e01341cd81a50149033625a84b90f7e1fdc10380cd055d2236004820d0422084c15f88589117112c15744e3842a138a444c34101d501fe0b1807e910f0ae415d8364910b01dc2c04575844615d2421c0051085220e1a383c291030f6c0d683e0848721dc12181f6820705cc08141ff83d207fa43fc0110f9121f6014806a90cf0d641a98867061a21ee0db830a888b111426b4393872608c243cc0f901e617a22cac1dd01e6075c07b802d013a165404f43b7884e0eda43bc2b7055d21d6162847490e70b143fa4871813a028401682ce90df0b0416185aa90db07b40dd486b858605ec3fa48698426046c1cd486781f203cc143806e90cb03e40798029050601aa409c17308e311c40b64565900a040a2aac0f900d1151e409816e806703e407b85650aaa00cc2a34863843608542c7433586360cd4186486186020ac22a2c225004608322a1c5450126150a1a6c04d008e0b9c153836485af0db41ef81a903cd0b4e16b834d05a5217e0f582e7059d12c6005800d03d612c242ec1e903d60d3c1a6823084eb07a40f68329083609d242dc301055d21661568803900607d242bc28304a921561c08832830f00ac0c3811890a70b0c156485188a612f218fc31f0751158610b8560909f069c0f3482987a220a213dc15102a609ea424c33908260f0a423c2f105de07fa422c28704a900e612a8827041a084419a803890830bf4157432b8656035a193c32701ad20f60098135021520ae10d81f2904b009c411c37d023120861918364859b0b34051444d889a12f240bc21703e51ff6055803c8fdb174c1c847e7842a07d23e2c02706fa1f1223ec2c108f91f961bb883e80730b9c01c47df870600bc3e247db83461eda3e2c1150346070c3db47c1868a0d1c1df47b782c2079a2f8c0270bdf0df408a41138386044a2f5c1b303cd17a601380688bcf03e407980688bc707dc2f0c803055d1756161880e8ba7131427e40ad803e02b219dc379084e0fb2065c1c50676032c075415b82c6056a2b4c17b0ad1035603c801101aa019a2e6c371107d172617a81b1016d029617a80b48143028400480a48b830f54414423786e20f241dd4039807208da0f8c03903e10d9601c836483cf00e40f345b7858208122d6c039022a04640a781a303cd033617b80cc8b53096c13e825482b305cc0ac40ef81de07d22d3c27d040d156e02982ff089109e60a882788a9f156c049854e8b4701e4024459f848611422cec3a108a11656166819086070e8c18184488b270bfc15745878fc21f5c0b5407580ea07d2137c26f04a916160bc835088d705fc235458383d6))) (q (q (ReplayFast.packedGroup 6 0x141447284448a231b3c04087168a0b0adc2cf844d849a09142f14257883e02fc078800104ae25ac222c6cd01021c42204c6b901021bca094c70901021b12078c129056e112c42984df0fee202c47182150812111405f80090fc203c412587490ee204ac3d44129817e22342268741056e14143b4837d025114160a9815112121e8434284951255113605f850482530024094812b0c5e11343ce412782f6144208bc6db01021a8a05fc4bf1026045c15b841f0bd602042f6839f024e02fc0a880870ca117b645280bf02a625622f5c117056e107c2f5839f024e02fc0a880870c8917ae45280bf02a61b222f0c6bd01021c022d6c6af01021ba22d4c48b12f202040a986a289171b04040870488130adc42984d708f20b0c004817b013211140c4c0d904fa01c208cc1890231049e17e85e0822f102416182b710a6137c22b851f09aa1f3c0fa821308ea235446c809101060024002848b11c616a42d68117129e049c2f6814b0bd5045e3a581170c2d16b6394890502a6098c3bc45a9856e0b0c23a885309be238c46a800d0b5a00340dd872502a605443b982630cd5122e15b840910a61fec484440992fa1fcc2d4848b01221022245c88d091621d43b345a982e6159415b888d09be16a443b82ad05fa0b143cb47f392fa0adc44680050fe223ec39f8973073e1262245c72112ea0544131866688130df40048409023204540d9848a8bc3178423247ad85820ab231cc2c102fa1fca20fc813083e12fc3d682b711ae18e23d6c41f12160adc4b588090e92054c3d646398e92054434645a9897a137c2d44505911a05cc2b284df097a25ac4938798883f107c05c8408883f107c40f895707460e7c25f8944883f23b418087ff0172207c4ab83a3073e0adc43b88a109aa137c0b887cf121607d40fb8215042e096c0f788bb12fa107c31c87ab0a0a1a4220fc153083e198406a861692fb003441449578602225245dc8bb12fa255c3a7497d82a6055433048bb801a0f440dd88bb12ed241649b8728912b0adc3fc45b587a20fe41ed440980120df4482811883b31f5c0ec816d0b6a10222d6c3d11129061e1be8009030d0d461a881450386122a0c3c1870b5921ce0bf887292f70d44482c1c3037123b648282b7060221dc26c8481111a25ec0a888ed10021a02482c30110ee1fdc4468153120a25f41d187e092fb207c39c497b856e2234476881f0e79241615b888d02a60554482881f0cb5232600088c892f31c140a986da92ef1e940a9874292eb1d940a9872092e71e7c0a9873e84af0adc12b49718bb61f124b7c70711ae1e5a4b6c41b076513de27b844e92d70adc26f84bd05be21dc4b4c24103ed259e15b88d687330f241cc44e787460b7a21bc1210a0e086c24e849b086e12543eb803d09ce22724b2c11f0209258e0be847692c31b2c040870e92bf115c3f141058fc6041425244f7858a10f43fd84f684230e8c108493d89560f3a45dc3e107ba22ec49e45218a4216024aec17f058a049244cc92f0e91215e34f80810dad0a0e15b82831132215a4adc41b07c1256636480810e19255e0a8869092ab02ac04b495384be19b24a8c6f101021ada108c3670ff608424a7c009025508461e282ff00a6084229ec1730a792536028844e92970f441924945928a1db24a4c17b128f05cc0b5845709d925160a98722812b12043eb80948cab19441d18654903f05cc15b88a084230afc40f82109287075c0dc494185fe1dc249fc37f001a20ca49ec2ef057903fe40280fe924f0adc2d4432587f224cc1ee8325057913de49384f692770acc243453d88ae2014004853c92730544345493782a219ba446c37b11191fce3f982ac890f0fd424348518dc60204354444d889a214444e444d800a1132363c6c701021c2a325c0510c951fc616287f10a3d1136055844d0a2e023249ac3d10e511aae35580810dc914b61e88932884b109406f815d0a5924ce1fc83de911b0adc144888c89db0adc276493187f20fb244dc3df11360f7220ec3df07ba107415e492f801a20fa432c1510cd1126624c892e80cb179c032409b81362192497c17b0b0e145c088492d82fa241a495c26303ed16d620b85b491870f9c1ef408f82e60adc08188c30876023c43b44b786c21ce21c5c2ff00a60e8412e84b681370024144838b013601c2444c11f00ef01dc47f486590ca22223fec21b0ff924a608d8104920324040b74243892a1fec12144b7896e07da07fc11f01fd019e03c8066812b031c04a816e90cb002414480c900e120d641a82ae80730a0c432803889db137c25e84ed03e9249e06082b091130024144838b00e2071444447d580a60bfc1d087d4918b014c46249238586248a124c249056124960bd85468a470594291492386ce13143fd84cb0562092422849218d42020436c40bf8d4a020436e408f811e02fc442481d80122074038491f848e0ac248ec7eb11d517c6275816e826304c42f8491b856e15ca48cc2150169245e0288806922b014447e4913874209742ae491188ae05ba487c34501d50a4e13e8292921b23ac08f8105092d202613188089217013c000480b816a202c429408784c6021a12cc28704b124260bd8907895605ba482c04f04ad14260b2883a84af201c000825b09be142412b48dd842a2372481c04f089d24060638447095523fe0b9810091fb) (ReplayFast.packedGroup 6 0xbc06080f10e4902560898095014a05141c1857e828b0e0c19d40a592ce0b6c052876f056e1fc2052c2db005e01140f887a702f624740524095812a05140898970833f106c20a4145833e044c4b38739028a1d820cfc113033e084404ac2ff00a622e43e880950b0108464868760833f044c017879305921d8a0c1c1550ccd04c628380dd1139044e089837d0262044c04883508263044c1c0889082330e0401385e703060462089c2830226061c3b38287104e0bdc4394113830e00bc02281f1022600e61bd8038825b047c2474113924a013c341811302a21cfa089c17b03da05bc25382f90f7223ac33f887f0c59012e33481510e4500be096802f11b6095c02581130262236431a411380960ddc05c811312f504b6436802f0096067c46c88db06ee0b0c10886371066002c09642118b0a228a0cfc1310097012c01788db0182095c3b782c3033e1ca40328936833f012c01788db0182095c3b782c301e3238c45a404b805e03041e888db06e60b8c078804f0cd2012c46c861e80970f441b982e302a21c8c15b807900220074161885310b2135410987dd0aee012a078c02f056e112a060c2c302f6249412180c10be1019648588b4805f0844078802f00c9044e0f687e481e3084405c80f1058a05fc451811311721e64097c027025b0ddc097411386ee0a3a078c21106ee067c1c280b90122179417d896f0f2e0acc02988b7089e133c24987d50f3e0cec1e9883f0836002c1ed83e101e204b40d6817103ce040408d8112867702e44bd42fb81720a3e0f6883f12f508460cf828f06ea07ac41f8211058a05fc45181f100721dc417f8872842307ac1ba883f05f61df4014803904221dba17dc1eb06ea20fc02282fb067602960f58925014a014c3458747002e1f4a19dc33b023a207c3d780530ad10cee1ba833b0c7a1ebc11282bf11710cee0bd83751146249415f8053044a18d217dc37500710be627984a4851f067c14782c502fe228c0f8817f0122065416982c50a7217343b4428f833e1d9c14787670f2e0b260298924851f07b42e6817b0f460294341815509221e7a0f8c4f70956147a0cfc967051e07c40f5819e828b02941644119828a04643db41f1851e0be42ed809107f20dcc1ea842706760efc1f788d103e206d43ed839a85f307b40cf428f851e21b43cc82db83d620a2147c373030e0f442c185db0f8a0fe41e8837301221d840bd88a302de0afc25583f107da1fec216885b031e0acc0d08932830f07b441440a5809e2492047c1eb037500e60148038808b033415b852112fa02940478045088a1b1c4598960819b25ac15b859f089a0002052c88d008a111405280cd074a16a2066c88d008a111404780cd0bc102964468045088a023c2f080a5001a17040c3828f12d616b41be853c851f05cc1e7845712d507de006819e819b120c245408f811e03320c3c6c301021c1a095c3c90729033600680a5019a215415b8045088a04ac472885111661f9435340cd819a011422288e510ad033609580a5019a0adc0228445001a2394353819f0c722142095c045088a22344728116808b0adc0228187051e04ac404838b014a223400688550fca24e416488b302a21a1a095c00d014a011414787e510aa061c15b81f711ae03ec4bb88b3025507de0228187056e223413d82ff10ee13543e781f704be0114446815102a61a02147c187008a0adc14782db10120e2c15b80a5001a219431c85c112710b6e052800d0b820a3c0c3804501f60adc0a882db058218e423a894504be054c33642db91ae04aa147c187008a0adc446828f10120e2c164c1510cf90a3e446804501f625d4446804501f6061c052800d0b8225cc0a9879512be25aa13dc1530f29023e04780a4830f0294022808f801207bc13d4045830e0adc04782c9051e0b0445982ad09ae1efc242804505b60be41c585c30f890be63a181310c290b6e0228187056e0a3c160847504b622cc164808f014a101400682db04be0554206865e85b722641bb8742808b061c15b828f058211d412d88b30592023c02280a5001a1c8c392838b081a1c9a164c187056e227c13e84a9051f02940478045001a1024052800d0b821ca20c3c0450172020c44684bf011e16fc25b8721030e1cf2022c2b7008a235c0528639001a12fc047821d8b821d1a022c2b711ae12fc15b8445111a17742ec873902e6159426f84bd10ee0ab40fb81f505f60be414782db07ee100c2708045059204144b2811d0439144e26184c70fae0c1640d851284f70a1c12a882700da0c14151827a825f179c0a281b5025e1eda290c00d0b9a0292288c3d312b5141616184eb049609342ea44eb8f8e091c26d4445814a107e04881b7010510261e9882e84af0b0c0bf852104860304275851e84870b0c3fa412b82a61eaa078c73f02561e6a05fc00d0b81029620f80bf01e2223409482b70012141435580a5081204ac2888215123607d425e80010ac6113413e889f08890296446841f017e03c409482b704ae090c2268445113e09f445880a4889b0adc22640a5911a107c05f80f10252141435582b7001a0024002827d0ac6084c10b80a501021c5c3078139009a042c0548171011a06ec21d893d0e39029600480050d9e17fc09c804d014a0dc41cd4243883e02fc07882b7111e0d9c12184448a0b107c05f80f104ae)) (q (ReplayFast.packedGroup 6 0xa428e43c7803a01e40d342f982f60be21a3c1650b71078611081e085eb05941d7883a85530a141df41bd837a0d1a108c2f503620f1a0b4c2a902d208421a7c34f06b60b421f2c05108a10ede133816a828f08540a3419f87a6067a1ccc01b09090a8e41c8825054206ea0f0c20f041a078401540d781ae0a8a0ebc3a303ad0e0e01280ec83fb08540fe4365842a143a05fc04f017d0d8e0a581c701ed06360ed81d5031900ae19e802a833b00540178199033a15141728323067a07840b542f183d60bc21afc37312610d6613980fc86a70de44784035856600d2131c263102d0d460be850684db09b4422434d8ace00f216ac04d008e0a9c11841cb83960b521a3c33308490d1608e8104864b070c0c6409f801600341a2833d013d0c5e0d780f685c706d407b42d7838e225a115c22b10710b561a380ea8547210c0e840f5854603d214cc14b036603da06dc0db0a1d0a5e07380e1037109d620587e0847f0dc41cc409d81c20272113c6af05821ada0ffc2fd10d507f606d820683ef13bc3df8451047e081a0f8c02501c2027a0f3c4a709ae122201bc2c1000a129c25587bf0ff600da0f0c297044e07f20eec2e5059d075e17e87bc81e30a6415283b6805700ac07841cd8056213a0ddc02b110d065e01582d6831f00ac1a6418d80561eda0b5c02b06c903de01581e681eb018c03f40f381ca01c205bc09f034a02da015c0f301ea00ac43380f68057075c01581b8827f036c26540f985fa094207bc0cf0012155205dc2c30f8d025616284da80af0e8c17e8448806f12342874035842607fa019c1eb06ea20fa015c0f901e600ac00e80688057113401585c10016179a015c03301f203cc2f4802b06be0d4c16a8035095600dc0b7817b02fe172a01bc0f901e617a401585ab0fc6168201ac0f901e617a40b584c5031a065c105820904fa01ac004818f03ba03e407980f503c203dc2a1854f006a00dc2a88553027e113c0a8886700ae02ec04a8598832f063c163817b0b95063e01585ab02fa16820c6c4c501f203cc2f481dd03ae00ac0cb818d01f203dc2a48557006a08220c6c02b10dd00ce0b580f901e617a401581dd03ae17142d2818f036e16cc01981f10bc900ce01585a50b8a05ec2a3802b0b4a17140bd80f901ea014c02785db0b3607b40e681bb081200ca0b5c02b0b1203cc07c85e90b1607740eb818f02f611342c7806f04fa010c0158589057e0b1c2198596828f0adc42c410f8f86043a05fc80109021f42019c35f03ba0d8c0f08235028e00ca05ec45d094d025607980f5019d012608e88bc80570c5c101835f06a603cc07b8049010200ac04a800b1051025602483d1010203cc07b809d013e0fac17184448093012404a80a183d220a204ac04903d20c5c10180a106fa11d2024c943062e080c1af835301e603dc0248095005700ac43840959286025400585c0812b03cc07b89430092027404f83eb012a03cc07b89430092027404f83e907d606341b1835f062e080c05f823107a60d4c07a8359061a20fc20a8007083609d40b5840906a214fc2988541017a16c205fc943009203cc07b80bf013a06344a18049017e0fe41b983d3062e080c1af836305c620fc003816b04660e6c1f2832482d703dc079809f057e02740bc831708b2112c3fa40bf86e6250c005883e80930c5c1018049017e07dc050c35f06a6077407981d701ee0b3c0c880a0817f00343f2404986be0c5c004800507a6080c1a981dd01f203cc1b180f70462012420480bf059e0f1c050841d02f205c40b584a70f7e011428785d6862f0c5c00485e6862f03cc07b848f062e0e0c0c3802b86be0d4c0ee80f303ae03dc167802a862f0e0c0ee80f303ae03dc2488179062e122c15f802b832200ac04f448b892205e4245449181e603dc247c0250139122e1c18091062e0afc2588828862f176c18b85b305fe1fd21c1c0f301ee00b42ca809d013e0afc0bc8382862f03cc07a831687070e0c0f580f301ea11d418bc317019d1216110883888eb20fc4a1445981f203dc02380490236084c0e7440988b210242e744598812174410c858c889b03e4079828910f9112e2e382ff0b5d11161a980f301ea0d6443d80ce886b0b0c26d440d87aa232a204c8630b22085c2ef42cd805a0b32203c161028d100e42383c687ef08641c885d304110e5610a884c871b03ac1c5c02501450dde00f809c86a314cc007433b86360c3217dc1410f721efc160817d071a143a17cc507024220543fe409b8136003a13fc2c104fd0bc61ba836e85930a3c37282fd0db90a3e18088368507006c085425784ae0c0417e86ea84af2504379424386f20eea030c16300c2055a112c3bf077a08461b8883a834f01a4487806c83270f4c1f083db05e206b41e341458636234a08cc2fd0746101a089c1a1034e0f72078c83903fa0b9441040a5919e116202cc43500b102560f6883280cb00742d1402f86ea0892013c8790f89005e04a88d5004e005c04a802f11b6095c08c87a6804f02540608017005e236c3b54017812a064c052802701e207b4022800f002e025412b80a5058600bc08c80650d1d03c6052809504ae0b0c017811901e21d2a052c09503260254060802f014a07b40898145003a18820a2c8d90129044e04a80c1005e011400780170cd60adc027844a814b02540c980950586) (ReplayFast.packedGroup 6 0x15721b9c3a307421c6a124c11f0435029610b80a48263047429440a7803e029c0bc813104921be436c86e7023e07941d0837f0df5092609880a7003e092437186f10e2a047c0bc837f06e61c62124c131014e007c1c5837f06ea25941248712871715fc096437f87a6106c089840a8303097c48a4131814e007c09886fd0dce060412486fa8263007c09881810e3209741d0817907a6161c453817105660eb41f04131803e04c41d081790fb109261d087ee826309240bc83d303020bc4098870484130f9c1044249803e0e2c0c0c3d30836070c0898190814f007c05380cd0df905be2cf88a9100e09342f140a78afe007c05386e70dd205bc376891303021bba0b7c37505820f240d6841b0566116c1d9412d8db21b7c36d82c10915029e00f8395014e04b437a86fb05820e8427787e10f7e1fdc2288249041504b60b782c102fa04b20b7c4830e09029e053837f0de9029e41f81ad06fe0acc0058045003e05f43f887d902de1a6c25580a7092a25a429d4395803e1b6436d837f0717120c370437f835a0acc31c437589061bba1b9c3a103c90cf608d823e8673104414a42f388ca1a5a166c11d043705f40f2418b823a079200fc027003d06064598147856606b209cc2c1028d049610c80da81df086c48d40ab802a02a61608488805b05c4296401f803e0284016408f858602aa016c01f0dd61c3c0168487006a1c0427a82b3011e1a742a5895d09ae05c43dc83390505023e016801f090e1bac38780350e02088c04782bf0679023e016801f090e1bac38780350e0213d4159817d024a0ab40b884d705061ee4477408d82e60492016c70f005a023201ac01b0a2600d2016c01f0dd61824016870b06a2048424e84c5006a1c04375817d03ca12340bb8710805b007c00d86eb011e046c294849d098a1fec01a8701073200b4159854b0d39023e00f86eb050605c41e784a70f7e00d4380822107320dd41ec839a806b18e401a850e805b00b40f0408d8dd6182438783450db900f6162818080430b041fb401f8dd61bdc01e80ef0042023c38082b70026011409c870b11aa08541ca81f50d3a0afc25a84bd003e003c217845308ae0dac04681790a0611d2046c3d101460fc405483f5011a145c1c8413987a2004c09c837307f214342dc839b02ca084c07b82f3095a1a7415f818b07e1008637b86dd059a1c041e88173056e11cc01081790e160dcc1fc83f1057e12b4156821309aa24a41cd42cd8dee01141bf802302e60adc4a4894709da1a740bc845311d20b32077c70f0dd61bdc01e80ef011e1c0415b8638811f004c047438182fa12842278171093a23bc08540ef8dba03bc37b870f0dd605f43808131858204b60b982b7024903be37b86dd0e1e1bac0be803d01de04b438540ef804605f41ba8946811f01140f58570807b03bc37b86090dd6023c38582db0e020adc098884b02f21a74090821b008a227425684b5057e108401e80a90715023e1e8837307f20adc0478701042e12b415f83f102f207d448884bc81df1bdc38786eb02fa18241c080ef086e1c2a1c0c3450dba0f4c388815102a61944386839f010f0adc04340ef81de0bc438040ef8582085c15b84ac804303bc10a86eb03ea0e0401088c6890f1c3c36e89630dd50d361fb848706b902ae055834c84131efc104449186ce13bc26282098f7208244348110891b0e7c0a9870c8917085427184ad07460e8415986e5035a1b821e0c27d078111d6088821511550f6e3f5811081cb039403543358a120ee2140c8190221035613980d484a3096c1598251105a2102053c335063620c4053416b850205aa05bc0b7014d0ea61b483a907b50c0e0e3830283030604293849d087a25521dbc57908e90cb60028838811709ac1db4089856605c4045808907be0f842e4832d0a99122623184c901b50ce608d852686470c8c15e42a986720aa21e0c3c108e9037606e882a83ab0efc1e183bb03aa146a23ac121071d0c5e0b08316816b02d42648852861f21140af8287063a0b8412180e9061d069e020807e80f703dc00e807b034d119615f88ac86bb04041ae84ba87ef048c1fb414f829e03da173c2bf007d026616180988487009403840f584862122065c2e705a101be0af8845050e032c07a806e83cf084c2d34037806e1f8a04bc1e7012d05ae142816a88bb0bac032407782e601da130c3a104c2156a22cc0ff05bd11360e2806887570bf418c41f384ba11940f982b304260eaa1e5c3dd07c20bbc2ac42338792224a10fc16b057a09c41e583b2841b0e6c1528232805715d4111821f0056083210fc313043d04060918100860707b444b41cd80a60c0a04dc029013507060a681cc81bf070406f435f87a20d7a0f8c08103e104ae1b8812a864b068c19243e985120fa220ec3d308390cfe1f8833f07dd0d3610c8121069a12ea225c009000a07861ba81e0869f0024038434187e60fbc468834f06820ba40b5411586fa0024411811511e60c92222c39f04c215f219ec37b11590cce19e833f077d0a6e14d83be81bf0ccc06f442588360f72113c227058a0b0c3b3435b860e209a02cc33100b106b628883d308360f6c0d6840a84ef0d541ad82768817053c17143ab8b6a0eac412440983da1ac420488a50d72102c0db8698881710240f688d70d6110260f482b70d590fae07a806c87d3)))) (q (q (ReplayFast.packedGroup 6 0x235c15982f0841f204c08b86a300a60bfc0068813041e05f43f189010956036422381e3100201e432d409789861efc23d809680b3003402c403b902603d401d841f0bf6020401082210536184a110c05305fe204c00683ad0b82185a01dc8130076093c110804500a6235c000814711be1cca127c1211026024417c803d011e1cd449f825080770484006881301ea107c01d802101020a6c08b821904fe01662e086a88077001417f805311ae22e418b844f087e000415982b505b20e8427e8461099e0cb4100821304b600ec1c78059049d0d4617f811d8ff213742244077823a01da1a3c2b311ae008218cc05305b50c5e2ad84dd11ad02ce008807901650bce160831885e30cb4109832f04fa207216dc1b700410b362828922848b092c122856085930f340ab414983d20522158c04f0ce904ee09d8346849b09341258810837f07a40df42ab835a106c1eb83b285370dec4974293884e0de414d8352831b096c27d412b847e04ac0c681af01ee10ac14a429185e6110a140c14d01ed09a611f83170255097612f82b7122d0946351872d05f2184a124c01d00dd0886022892080df01bc0128220847705cc44441bf810206fa110c28707d6211210dc179120d083e2e0873e83eb170439a41e5857e07020ecc8af0721062e4968165898a1fec0a0c7ad0992143a096c37903b103d60f6883f01ea047c1bc828702be21240ab81650779047e1bc8845050e057c42483b1077903d60aa837104d20534143815f107603d41de407b836a01ea076c04f01b7113c496408d803e000c0f2802101da0e8c046820306d61b7c1648251025a0b041b380db0ff6084c10c82ab0c020acc00a832d0f9103b604682030dca0de40c5871c811b02340a083a303ea047c10d80ec83eb0dec381414186f61c22082c379049103b61bc837b0e0d0086001801f004207d4082820f01da05041d0837906fa1bc437781730aca137c0a387ac8283011411d800506f20df405486f081db047c22c83a102820de40768718841f0de41be86e303be1b5a082c1f3011a047c1bd8379020a1c1a046c37b0db50086001836b003e07d412e822103e602341d0837906fa1bc43778021041e04e4373402185820da4010835d07ea05c4212408d83e60dac27783670f7e1fec1bc837d0de20b0425d82b1041e0234373422183ea007c001825d044211641bc811f02820e8438c88f502aa113c028865282830b0417d817d02820a02110c1f50006097408f822106f21c1c294849b0fae1f8a12ec37906fa0dec37186d70db6077e17d81de83eb079400186df03ea0822128c3790dc509261be86f084770df4373422186f6000a107c1490c0508261be86ec83eb0de44b1871483e70df41bd86e883cb0dc400141e180a219320acc2c307550466162856e8007009c001408d842a157411d85b68057097c2bd4023898a0a42001c023003e000c36b86f307460562001c46f004600ac00186e7003e0b6c3748215023206b420d82b303ea12e43fb808d055d046648986ee8057008c37680030232007c017802b0ddd046608c86e683b31ee43df8427022205e42198293077d008e01181e90336000a098c19904a203f208cc1e91065008e0118119003e0e6436c81310dfd067617e83a3112904660118003003e0e6437f83a306ce1eec3fd852b114a15bc15982bf0b6a0d7c20b8423023103fe3fb84f903b1008e001801f00460e6407f86fb0742067422c86f8833b0e841ea842707f20bc41af83ef0dea0afc0bc849081ff008c017801f0df203b60d682b301fe23d426f82df089e0934157408d85ee1032017c4270529008e00f86d9005e1b7c01186e104ba0e842bf855d0db500be00f80230dc200ae1d087bb06ce10c424a83a103e5008e0a3816f003d000e00f802f0056000c10486f30de20e8c3f087f700460dfc37440238dae1bb41d187e10fee139c402802308fe180a001c02b0de200bc00f846f0de60e8c00183750dd1000e11083a30fc222943fb82b3041e000c242402b805e007c104802b0e3a1b8c1d1808d08b21c52046c71d003e0e8c17e808d0c1a14040cc408d8e3a04741d1839c8057082401780ed003e0234015818b020a0bf408f87ff0e05062e384871702fa0b0417d811f0502135c48f84ee8057007c015818b0c160924307418b803e079400f871702fa062c1a88372811b0674046822305820782111c3a3075507861a282cd0c0d0236384817d05820d143078199056602320cec19d0442088c0f08173079e12ac3fd856f057e0b1445685f883c30bf408e81e10006139415f82b109ae0bce3dc852883c300a40f04223868a183a011c2230046083a02bc05709ba2292166c395033109261d1824883cb0e8c16640ed841200bc00f86e5074603b436f81e50c020bcc01586da85e70b0417d84d70add07960be812103c903b6372801f05fa03b43ff86da81db05f40ce82210896180417980510c9200a407642f389460bcc26d43ad8582136a104c46f005d00ae00a80230055050626b891e814f0504104402f803e029c1cc86ff0db21b9c01781318df20e8c22c402f8dfe1bf41d184e70fc2206c3fb81310c0a00bc1bf86f48733033400f4395856622921c5c3a306e90dfe160856e841f0dfc1074351803e0d440aa849d129a1952017c02f06ff0afc2b7437585820eaa0fbc21503ee) (q (ReplayFast.packedGroup 6 0x22e4228267003604d41b182890376022a042c3a301f1017e4148694800f00a40a88006806b01e400e828b01c9001e01a800700be1dfc33e808502a61e5415b81b71012007a042c05f000e00d43bf867d02a61e541cc808680bf054c003805f04ba120c340405f806a001c0a9867300a216743c04007812e017c1e98525000e1434087405f812e054c042805f017a030402783268183000422784bd09561f8c0b383cf059e095205ec6890d0e02f409685f4817b085409081110d1605f43f78319074e037204dc367092a049c04388dd0f49025e042803500be025c04d8153017a007c027868d0442255a05ec37100b2001c009810702120a6420080d28137054c04d801f009e08843f781b903b21a2a04dc0c1053205d441e82cf026e02f43f7809b037b038412141378f561a2c1ce82a10c6903061e880c10531025e0a98001089e12f425587e3026e059c02c80970d160e741034167800e004c41486350f56098c345413788a2093c15a4085806a017c042412d80260f3a042c085025a0ac4193412d889e110c25587e30f1220a409680070236052c28582e2810b054c10e84510562007c14c8175107a18a4042837100b2100409b800701a7034c1cd839706aa0bb411983e2810b1e143f7808506f21e2204bc829043606f202fc153019a00d402f867700a2000422784c709fe12ac04b87e3000e1e3c4838179037a1e340b381f50696052c1e4862a837b0db4003836b07f214341b183ee82cf0f9433b405f874209fc02f800706da059c33c82a701b605d414c81e082cf017c1b6845103c20a640db80c182ea0fec44d409790521f8c3c7405f90520c8a02cc50d053100d602c805f04f6054c02f805903d200d441487aa80bf054c02c805f0d02014400d81e910520e043cf405f82a601640608097006a07a441486d102ce017c0de82ef05fe02fa0dec01b03d207420b3c01b03d20c5c0e883aa818300d40f488290d21016606080590cfa0e9400d81e910521e5c1c087ef009e0c9c1cc40c180b209fc1d0801b03d20c5c0e781d10c9d016600d805906560f0404b803503d20302087c14b05c5030641485cd06421eba02cc32b00b20f0204bc01b012d016601a81e910520e9400d814b041a0dfc1e982e3036e05d428581af003e046c0b383dd12060304068804f00b2043c207836701860e9c0de855e86ff006c0f4839d0f5e1264190c32106fe1b2a1e7c14b079304d417143c183d200d4414868a865709fc0f48829065504d609a850a86570e8400d81e9006a126418b864703a2194a193c1b7003d0c8e3f7867884b3131410d42498492096202cc04f00b2017218ec1d10135042e00d8283021606bc44d420785be11444858051003d021604284ef0832081a116c39f01510836193832b0401081e3df820681a70dc410680d28117080441c822d011503fe18080fe828b106c0a281ac85df07a42e083aa824f0c7434340bb8bfa0744303409782f60b0c04b80bb024d0af6214821e828b0de420684270636051417782bc84ef09dc19142a18966098a12ac2b71191089612a822505420ef210ec1f5043a1e2a1cec05f07390a760bd83da8487090c14e81e283b30de421683bf0a460ee20e7c56d0c8504461ea821506f2109c088817908660fbc15f83f50fda1302088c111039e125c15f841903b10ede1a982930a110a9e0be863905820a9c159851511850ece0f485c0875b0e8405443ab806a1c621ccc39907420e8c3d042b5856a1e921a1c23706860a521cec7af073e1eaa1ccc795073e1e621bfc1d1003d0cf6277833d0fc10d2e1bc8206867b1fdc3df80b485130a141de4127893a12ac09340b3803a02ca0f7c1ef05110bee00e834a80cf004403342db8582257c17d42c781420dfa155c8290e8d04c617e813082570f240aa82ab02550aa611c82ff05b506160c283ee849f000425e88dc848f08bc19e40bb8ff602d204dc09b049d0256491824d012a091c05d41d5904e095415481d4817b0b1c05e851e872b069c3a4839f0e890cbe0008141898e050211ec23d065d0e461098268871f0e8c1f2432590460c942f7418d899a1fec00288c505fe063208ec2fd02390ac602982b081e70cdc079434b80f2004402342cf842a085c31840b786960d5416780b686ff036c39f42ef85de0fb21bac0510609008e011892c86e7039c0dc429d853a01fa1a8c053000a0d42173c80f030a0b9a1afc0ed0cb90d6e0b5835a865b1b8c05f86608283137c0a042078432081a190c301017d04fe1b387fb0586134c09f42078782081a18ec21512350c661db8506860b086422f42fb89be15ba17cc17f09450bc60a9876c856b0e7c3d44067863a0c8403342a788ae0c12152c25f0bc50a6e4b2872e807f07c401f81a503860642144c51912a5078602981e084ff01442ce40dd81ba141a128c65900a21cba0e6c25f0399093e366839f0d910886346839f0d1108761cf8786841f257c273410b880e042a0fac3a107461e420d3c3a107461d4204dc3a107461b4a02fc3a107461ed202cc469087d010615381a680530dec0f5809b05120fa401483bb00da0a94020805f00fd00ee1d0811c806f00ec07a8813006e0a6c39c4037902603d401d80450e5e003401b821c807700ec20f829b01ea083c18c8045001a204c22182fb03ea1f44240881301ea0164040802105fe) (ReplayFast.packedGroup 6 0x21cc255818d022d00f60858813002e01d4003837b06f20dc439f873b0e72184c090803d0d4602241c1811700a60a42044c37b00ea001c1b8873b0c2604841bc873f0e72196c028829080eb204c03a837d06e2022400b837b06f21c8439287290e4e0b04085872307420d9c26284bb01561842044c01704da02441be807506f202f439482c106e21c9404480170e4606b415d809505661b5c3d682ff09ae13643df84810976200430880d50cad02f606e8091011201d400b837906e20df41b481ad0576106c15c80950566087c15e819f05ee0c1c3b7876b004202f415784d90902200406a866881bb005c044823900ea06b41a38095835a0aec20d82b9043e0af4184819e8123055403a808906f60df43908667080a03740818173036e0acc21d87e90dd1022603a801706f60de41b8837d06d202543b187670e421da408f87610746139c1b388050ff6046435788a50122006400a861d0286048c044810081230e8c048811c820b11b43904095802e09b403a801706f20dc41be8369012a006400a81050ede1df41c7866e820b0b0408281250e4618441ba8656824b0b0405e81250446189a092c2c102490416160876b0eee19ac17e805109b5025600b837906e20df41b58105012a04dc093877707460c5c0ac8132824f0b040938627024b04941268304826f1dd4312877d04320bf41d1880d118225443e686b6812b041400b837906fa02543be83a3062e0cf44a8814882671acc0e886ec812b041403a801706fa0dac04a81270e5502561608127012a1ae40e8825711c1049e1d180a8820b01d400b837906fa1c8c3b788e3028102f6160861f0976130c278834c80eb005c1bc837d00ea041405e81270ede1dc4178801b0459049e00b837906fa049c05ec0bd026e041403a801700360de41b8837d0ede04cc3d682b3107208040d6819304520ca413c413389be115c099817102d904ce00b801b026e04d4141813305c504de0828075002e006c1bd837906e20df405e876f0ed6187c16084bb09861fdc3d682b31072080414f823506aa0b0425d84c30fee006c3d682b3040220e414f81ad04f102f605e8016824f054c045410586fa0dec03a810b0ec101d60a9807506fa0de41bd801700360da4082876507420c5c0f981bf06ce1fec3b386af044e05fc235854b1276161a082c07506fa0de400b801b06d604140938095075a1ad2093c01b024e06fc3778137074604b43bd413785820f1426c848100a60bfc23e827d103a1f32093c01b07420bcc18b82fd03a204b4379407586fa0de41bd801700360dc403a8153024e041409b83ad0c4504161b5877907420cf418b86b703a2041209bc2190472006c257850f09861fdc3d682b310720a7c11a835504f1049e00d8775075a1dca056c17f12a901d61be837b02a2199c028859d02a61d9200bc07506f2005c00380ad021f204c39a40ad80ea005c003837b015a0444409810e8223001c409872c821f04440878736822301d400b800702161cba056c0ad00ea005c085820f000e0a6a056c075002e001c1b888130e6101d608880ad002e001c1bc837100ea1d2c08587470302244c33081550e9d01d600b8111015a0de41b888e5024e0adc03a4127819a1e9a088c0ad002e0dec1bc800710261cfa056c37b002e02b4085817d000e11dc07ac2b702de1ce2056c0ad06ca131c4af8016815b005c00383710222204c07a80ad0e8504461b880170222001c093874d02160e8c3a1412792c6005a088c7ef002d043e00380ad85521ffa00bc37b06f20df400b87550ece042c3b0810f05fe0d843b280ad02aa037433382b30549043e0f981b70ed20e8c17e82dc815b0dec1be81cd0305005e085837906e20df400b80ad02220de41be8017015a043c1608105056e22940db877c821f02b415b82ad09aa1f3c3f3837906e20df410481b7021d02b61be86e70eae0de41be875d05820dc43ac836b024e19940a8871f02e60b341ae86ad015a186a093c37906fa1d7402881b70ebe0d5c17e827d086a0b84356401786f20df41b880170eba1d643ab82c105fe014c1e284d709b2137c3df848108ae12ec30d80c70a3e036435681e300f22004332401786d2005c088c76f02721daa00bc017021e23041d181390ef9043e0878774802f0d8400b877302721de200bc05305fe005c02281ad08360acc2c988350ad6135406c81710f9e0f741e582110222123c3594111808a22cc44e86b706ee1892087c38b0eed042e036810980de0a1c0af830f003a239a036c06f108a0a1c0af88f9003a104c1de806d076205a2083c01b01521ada07ec0290d5d03e635c80f904de190207cc0f904921a6207cc03901f2137c43080a1044d03e61808455100102ce0b080b281e700540df833d0d610246048805100a6199c2d6838281cb0acc06ec1ad0ed1035e00a80fd045e07e415140d3846e0b241dd40c191820232033c2fd0e9900d61888067006a0c2a05bc1c503c5025e01280e1016e035c079830a800f054c0608097000d02f61e9814b108a09ac133801b05c605d428581af07be0ae41ad81ba8117211413582670036022c28680bc81172114133808b06d2075414283030669022e42282670a12022c13581ed06de042c0ba840306c60a240dd83a88183061c00340bd86c60dc41df828502d606ec115409782be0a1c0a588490449))) (q (q (ReplayFast.packedGroup 6 0xcc0aa802f0046006401886ad0cca0b0c02884ea806307a4017802300321704018803b0d6d00c6282802f80fe008e02d8049004607a4003803700520054018806f003200cc3528739011e1d0c017829506860b5a02dc007006e00a400a803100de006406682b70d4a200c39c40498066001c01b8155002a00c4037810d0032094402e403780ee005200cc019006e017c01980071026000c01281550046016a00cc0490066051c00c807f806e009c0198153012d0066013801900be235c0b786e680eb00a43aa40738052060a024c05f00660054018815506e6090a020c041048a0052020c049002900660448015006200cc00c827304e2017c03f8074803300cc03981ad00e6017c100801903f6010403a4073802e07a415c82bb04ca01ca03ac0b7037101ce01980150062087c0aa87c10485017e0198155002a00c40de40438ed20e8c3b04033806600de00a803100dd00ce019804300be00dc00a80270eda00a40db81510ec201d4334804f087e1f3c131875700360ecc197876e80bf009c01b83a1008600cc02f807500a600a40a8876500e61d6c1d9803b0ef101ce00a81ef0409017e0db80328093085c11e82048087017c01bc033000e204c01180290e72005c01b874702fa0b040ef87e300921d0a019c0270066001c4098394806700cc1d183a10ef500ce3b8839f0ed9005600a8027006601cc02183a100461dea021c033021601cc01380430ee101ce1d1810b002a009c1cf80430ed9000e00b8002802b054c00a4043800e005201ec295038e053c09e803c802b010c01480730066027404a8813072a1ce4352815512120a74262811b002a1d0c1b880d303ce08fa00ac073013a00a4021809510261a9448486150e7213143fd80a70e5e005405a40a7813a01cc02188130d4a00a404a8909098a246439c403d8fbe0ff401e409d804e00cc1d183a100461cac3bd81550ce201b6028846c808700a403980270066009405381b3093e0b8404080e102c609f407b806d048602bc0f8809d057e05e402183a3004611dc395404388ee010c39c406d80aa01e403640a780e600cc0dc80e7014e01b402a8242814f00cc0dc80b7004a01cc03c80950046007c409805b80b6197204ac073004e02541d1809790261c8a04ac033004e0246409872a80e700cc084406d806601b41d183a10bee055431d406d806618dc2fa839f02aa18ca02dc0d1009e10fc061846901b2016c0398068806701b40194013802604d203ac6ef0742007a019c0270066001c0a9812d0c3e0e843114033806601d440981b7004202440aa80230cba025405f835305260bdc17a840c812b0d7c3a34091902600a401183b70e721d1c0ef874280eb01d4044c1e9002e20fa03ac07500be02241ea8144811306dc01481b5029e055420d83d30226005c41f800b036a24bc0d6827712da02241df8415066e0cea044c429076a077403881cb015e0e3202fc02700bd01d601388130c2100ce097803300ea187c1d0812b0c4501d6019881300461852019c12b0066109c1ea8371036e0d4c0da83cd05c6055c1fe8185078d00ce1b8803300ea204c01187390e8e05f43f182c1009101d6097812b00bf204c39383a10e45017638f89250d41012605384a6805b008c0164037800e005c0da83d5084e0d4c1db83bf079a09f40ab82e303820ff415f83ef04b2082a016c813000e08e40db80c08047008c016800710260e8411c8037009200a40aa83b3036e196c39f808d0fc6014406884ab0872111c02e8241018901260038813047200a40888155036e196c046825f05fe051c2f1403780521cf2017c33909a100b6011802d009200dc4098007047205540db808d05fe1ffc02f8735005e1cc202fc813000e0ecc1964037804600b44098007047205540db808d03be0bfc01b832c8093008c0168813000e08e40aa81b7036a023402982ff0ffe00dc330818104be1d2c1c88440806f06dc00b842706a60efc1d7828b081a0c3418d81ac805b204c0038017074208e40db81b5011a0bfc3ff874f084e0d4c1db83bf079a09f40ab81e5101d008e1d083a30472001c0148023006e069c1cc816f00760acc11d87b508e200b43d8403b849a0b042754037804600ec01b403d86860f0c14a403b8746001c01e803b0302014412f874d08820a5410981c704d100f60b983a3000e2214028847100770554331403780520e8c003874102e600dc3e5402380520e8c11c800700461d041cc878302e600dc47b8049117a00f4123862e806f01440aa868480470e841d18239006e014c028824b0076017c0be8023000e055423b8662804707a4349871b0046006418e405f87420e8c02f80a10f69017e1d181e902aa017a01dc21d02aa19ea01bc3a3000e036c01b846d0e6d00de21f87dd074608e400380a10ea60e740b988f711fe01243d9811b0c7a08bc11f4017902601d40038371002e00dc0858742806f01d401d81df006d00ee00b8075000e0de40858746802f01d4003803706f20dc400b874b05b61ffc154874c802f08e403a8007006e005c1bd837906d6077c01d81b701121d4c0ff86a8807708e4003808d05fe014c196801902aa00ec3a74089836e06fc0408383012d00de4098036807b1e741d18792806f042c00b803d002a01d4003837b06f20dc41b5873f0e761ce43e480370e820bf41d180070fc6) (ReplayFast.packedGroup 6 0xb42007c02501c206cc1218155093e0b840a6806102b60a2c07b8033001e0c7c185836d0069000600c8001009e00fc085801100a2054414c81530026199433680a50be500060a8810b0022000402881530cda00fc00d810b002202841d6866e8003013c08580110002011c26782b308ce096c0428044809f042c008801900a601f40a88002808f042c008888b05fa01160db8008807f00a40858011008a1d9401f800910261c840a884450ccd00fe01f808900e901160aa8667021600440288153020900fe085801109061d9402a8086800b00140a44039800a0e0a005c0050015003e002800e806700140674015800e0232006c027007d0026085801100120054338400982a20242002c029022a00e40198017009e00240068005107e1da2002c4050012013c0a88667008a1d5400283a5002e00340cd808b00fd00e60278009004e018a002c04f0012011401c8005004e1d543b2815504da199c008805100b20b14023805701c901660048027009e0162019c04f0012009c3904009804e002402d8011006600e2031c03902e601640bf8472801300c401c817b0012131421e84cb0312026202dc2cd0071016600688290ecd013e01780398052045401c8073000e204c02c810b00720114006804f0e5e0bfc3ff88290e69013e003881300b2042c01c800d000a062c02780530555013e0038059102600140c5810b0072003402d87470b82013a02dc0591026042c01c802d009d00e603180390216001c02d4063822a042c00880390102018c42b815100fa0062031c0fb021600e402dc0810005013e0038005051e1ffc03285810e92013c3a34059822a00e404080590dd2001c40986da80b3011408a805902221d5202cc10b00b201ac409873880b30454003801102a61d94003815104c2199a027c3d100f100e60478083009e002400283250072001c02c86b2807300e4004800501920d3c03483130516058c0ab806303760802027c385002e002401c8005036e06cc064834f00d20c4c145816310760ee405083c28073054c027803900521a8a01cc04f004e03f40148083011202e401c800d000a1af4094823b0d7e016c05d834510521b0a02dc35900de0144321404f82aa013c409863e809f00344148039009e1b2c03686a88073045404781870072001c03d80fc8073023c01c808901f100e60c3805b007205f404984770d45024e018808f000a0592047c045004e1ab400388130d41013e002804e80e7042c011801080ab0154039408784ba199a03fc445002101f6029864a802b00541f2407b802a041a03cc01501fd01de00a81f680df0054098406b802a0d42032c015062d017e00a8572809f0054054404d802a07f2025c01504e9012600a88c4808f00542314043802a0e1a020c01504a500de00a87d88067005409f401f802a081a008c037002a1dac019875705be201400f80110c3e11fc3914033806600de01b809680670adc0198015119a1daa01bc1510cd2054c01b803280230104008401f8082007c019404180aa204c025401f802a19a4079801e8077005416f40118ed6004400c4037802a1db401d875700aa00dc0cc80d7056622fc3b7403b802a021a01bc0550c3e00dc30f801f040601540f48829007606f43b78227094e1ac423c80ac807720a40de876f0a3e1ac201bc0150eda19a41508756803f007c02780188017002c43f4011802a0e14334804f003e004430f815300521d8404d80f30ead004600a8669009e007c008875703d2006c0e886b1067a00ce014876080230054077400b82a2002c0ed801106da00ec02f81551135002e0a6800b00920e22008c011004e07ac02081d3006e017c0218033081201bc16982270a72011c17d80650a5e04f4049885d0a6a06dc075404783d202c420e4041829a0b8a008c011009a00ce0a682e3008202bc02f80330596011a026c079052e078a023c2fb00ca07a41b681eb06d6109c078839307dd00ce03c80270016003417d8065009a217c051804700660642026c00b01d2027c0354049838a03da023c00b001a02bc0d180a2806b0c6c4404011802200d4024807b001601dc0d081a503460134023836d05da0f7a023c01100ee069400581a3008e01f402681a103d207ac11881e9129501de03b807b801607a40f581af03620ffc1fe82d480ef076c0e9800b06da07ac1b583f1067e234416882eb05ca065c0c7406f86da07ac1b5805f00860fc419f82d10196117202fc1af03620bea024c05d0092016e40986a88093009c0ca81eb05a600d4037873f02f600dc0b98536806b009c0f5804905a6065402d805d00be07ac0f6806f0f461e5c0bd82fd006a14ea037c2c302f614e202fc1e903da1b5435d819d0d95017600a87ee80b701ec03c800b00b6038c034405b816603da024c049001601e403480e305010126005836d03d60dac03c83c700d200cc0e5834080830104021c1a503460bea020c1c301ed00ee03c800b006e113407b4037835606a417d4033801607240344031802a0d9a015c015005500be00a856c80470054460401988a20056013803702ee00ec01b8031005e008c00c8033002a1abc3aa81e902aa1704333876700a20be201dc031005e0e8c0118033007603940b7403b82ee00de013802f004608e40188029008500c60178041004e00bc1d18023003200c428286b88063)) (q (ReplayFast.packedGroup 4 0xbf443586a1093e0b840b1827d05ce03da002c8130052000c009800b0002001c371810b000a06dc3a3875305fa21ac35480390019002e00980010012001c08740098012204c00080070052042c001800f0c2a002c32e8017002200540db8427004203b43a34017800e1d0c017801f009a13a435240158002001c005801701a6004401e828b038e0062007c001000e00b401480030216008c00a801b0c320bf4435800f0bf5006e00080070052000c005801b003a097c02888fd00ce00aa00ec0770cbd006e00080070016042c01180150366005c0698011007a0a2c00cc01b0785002600480290005002610b82b700bd000e409801901420004003810b003a000c39c802d0e820bf439f817d10e61fd400486a2803b0004003801902161ce402982c680330064000801d1026001c07a401d897e0066088800080270174000401186e20a5416483b8801b0a5c1214009857e0032000c0270216004401f804f0002004c00c8051001600143328077036e19ac004838b007a19bc00dc13b02ad0066009804f007e042c008801904fa00740db801700120b8403883bf05fa220c414843508110066027810b0022075c02240138002013c01f8203021600444098017036e002400782fd0d3e0b0c43980430fea1ca449a842302f20fcc1f7833305d2) (ReplayFast.packedGroup 2 0xc0118001000e204c002810b014201743a340058216204c0048001000e1cbc0048001000e204c2de85bb00621fec266803b08aa000c016805305fe012402083c50b261cdc146831506620b641a480370096031c0ae817b01bd000e409800501420004003800500121b64014810b036e000c39787370366)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16148 : (runProg 6 (evenMask 217) (s16148,get4 s16148 0) p16148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h41 h50 h51 h57 h69 h71 h74 h85 h89 h105 h114 h117 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u87 := (R u119 (R u85 (R u71 Z1190 71) 85) 119)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1091 u69 69) u81 81) 85) u87 87) u117 117)
  have u93 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u87 87) u117 117)
  have u22 := (R u86 Z1095 86)
  have u29 := (R u93 Z1466 93)
  have u94 := (R u96 (R u93 (R u86 Z1547 86) 93) 96)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s16148 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R Z1763 u114 114),(R u122 Z3093 122),Z6779⟩,⟨(R u65 Z443 65),(R u71 Z2007 71),Z3445,Z7004⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u41 Z2314 41),Z3810,Z7453⟩,⟨Z1380,(R u113 Z2616 113),Z5702,Z7736⟩⟩,⟨⟨(R u65 Z117 65),Z1847,(R Z3208 u94 94),Z6812⟩,⟨Z561,(R u112 Z2070 112),Z3512,Z7310⟩,⟨Z999,(R u112 Z2378 112),Z3869,Z7492⟩,⟨(R u96 Z1440 96),(R u49 Z2687 49),Z6242,Z7790⟩⟩,⟨⟨Z180,Z1879,Z3318,Z6919⟩,⟨Z633,(R u41 Z2203 41),Z3644,Z7365⟩,⟨Z1037,(R u112 Z2434 112),Z4572,Z7538⟩,⟨(R u32 Z1582 32),Z2840,Z6380,(R u32 Z1582 32)⟩⟩,⟨⟨(R u86 Z287 86),Z1934,Z3351,Z6957⟩,⟨(R u71 Z761 71),(R u48 Z2259 48),Z3716,Z7406⟩,⟨(R u96 (R u86 Z1238 86) 96),(R u112 Z2484 112),Z5252,Z7597⟩,⟨(R u96 Z1655 96),(R u122 (R Z2997 u114 114) 122),Z6580,(R u96 Z1655 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z3130 u29 29) u57 57),Z6785⟩,⟨(R u10 Z475 10),(R u119 (R u71 Z2022 71) 119),Z3465,Z7011⟩,⟨(R u86 Z926 86),Z2337,Z3828,Z7460⟩,⟨Z1404,Z2646,Z5966,Z7746⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1857,(R u119 Z3251 119),Z6840⟩,⟨Z565,(R u112 Z2076 112),Z3559,Z7318⟩,⟨Z1018,(R u112 Z2388 112),Z3877,Z7499⟩,⟨(R u96 Z1450 96),Z2748,Z6272,Z7807⟩⟩,⟨⟨Z189,Z1886,Z3322,Z6932⟩,⟨(R u93 Z656 93),Z2214,Z3656,Z7372⟩,⟨Z1041,(R u48 Z2471 48),Z4843,Z7545⟩,⟨(R u96 Z1604 96),(R u119 Z2867 119),Z6428,(R u96 Z1604 96)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u87 87),Z1954,Z3372,Z6963⟩,⟨(R u71 Z768 71),(R u112 Z2274 112),Z3763,Z7414⟩,⟨(R u96 Z1247 96),(R u113 Z2512 113),Z5360,Z7604⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3044,Z6608,(R u113 (R u65 Z1695 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1817,(R u93 Z3144 93),Z6793⟩,⟨Z512,(R u48 Z2044 48),Z3493,Z7029⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z2346 u105 105),Z3852,Z7467⟩,⟨(R Z1408 u89 89),(R (R Z2652 u50 50) u51 51),Z6006,Z7762⟩⟩,⟨⟨Z141,Z1865,Z3264,Z6857⟩,⟨Z611,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z3617,Z7324⟩,⟨Z1025,(R u48 Z2406 48),Z4152,Z7525⟩,⟨(R u96 Z1458 96),(R u86 Z2776 86),Z6310,Z7836⟩⟩,⟨⟨(R u1 Z201 1),(R Z1896 u33 33),Z3326,Z6938⟩,⟨(R u10 Z676 10),(R Z2237 u105 105),Z3672,Z7390⟩,⟨(R u86 (R u85 Z1127 85) 86),(R u112 Z2475 112),Z4931,Z7560⟩,⟨(R u32 Z1642 32),(R u122 (R u113 Z2921 113) 122),Z6546,(R u32 Z1642 32)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u87 87),Z1962,Z3395,Z6970⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2285 112),Z3769,Z7421⟩,⟨Z1307,(R u119 (R u113 Z2602 113) 119),Z5668,Z7611⟩,⟨Z1723,Z3049,Z6672,Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1828,(R Z3184 u58 58),Z6805⟩,⟨(R (R Z538 u3 3) u9 9),(R u112 Z2061 112),Z3500,Z7294⟩,⟨(R (R Z988 u81 81) u87 87),(R u48 Z2364 48),Z3860,Z7481⟩,⟨(R Z1412 u89 89),(R Z2677 u114 114),Z6042,Z7775⟩⟩,⟨⟨Z161,Z1871,(R u112 (R u96 Z3306 96) 112),Z6876⟩,⟨Z618,(R u122 Z2176 122),Z3637,Z7331⟩,⟨Z1031,(R u112 Z2430 112),Z4492,Z7531⟩,⟨(R (R u93 (R Z1515 u89 89) 93) u94 94),(R u119 (R (R Z2835 u87 87) u117 117) 119),Z6330,(R (R u93 (R Z1515 u89 89) 93) u94 94)⟩⟩,⟨⟨Z262,(R (R Z1923 u69 69) u117 117),Z3333,Z6949⟩,⟨Z724,(R u48 Z2243 48),Z3701,Z7401⟩,⟨(R (R (R Z1172 u7 7) u21 21) u55 55),(R u112 Z2480 112),Z5001,Z7591⟩,⟨(R u96 Z1647 96),(R u122 Z2988 122),Z6569,(R u96 Z1647 96)⟩⟩,⟨⟨(R u71 Z380 71),Z1974,Z3424,Z6999⟩,⟨(R u112 (R u96 Z823 96) 112),(R u41 Z2302 41),Z3793,Z7447⟩,⟨Z1360,(R u119 (R u113 Z2612 113) 119),Z5692,Z7625⟩,⟨Z1749,(R u122 Z3080 122),Z6764,Z1749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1765,Z3103,Z6780⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R u71 Z2016 71),Z3447,Z7007⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50),Z2315,Z3813,Z7455⟩,⟨Z1395,(R u113 Z2617 113),Z5704,Z7740⟩⟩,⟨⟨(R u65 Z118 65),Z1848,Z3211,Z6813⟩,⟨Z562,(R u112 Z2071 112),Z3542,Z7311⟩,⟨Z1005,(R u112 Z2385 112),Z3870,Z7493⟩,⟨(R u96 Z1444 96),(R u49 Z2698 49),Z6244,Z7796⟩⟩,⟨⟨Z186,Z1880,Z3319,Z6923⟩,⟨(R (R Z639 u9 9) u29 29),(R u41 Z2204 41),Z3647,Z7368⟩,⟨Z1038,(R u112 Z2435 112),Z4745,Z7540⟩,⟨(R u96 (R u93 Z1599 93) 96),(R Z2862 u55 55),Z6382,(R u96 (R u93 Z1599 93) 96)⟩⟩,⟨⟨(R u86 Z289 86),Z1943,Z3352,Z6958⟩,⟨(R u71 Z764 71),(R u48 Z2261 48),Z3756,Z7409⟩,⟨(R u96 (R u86 Z1241 86) 96),(R u112 Z2485 112),Z5257,Z7599⟩,⟨(R u96 Z1656 96),(R u122 (R Z2998 u114 114) 122),Z6584,(R u96 Z1656 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z3131 u29 29) u57 57),Z6787⟩,⟨(R u10 Z478 10),(R u119 (R u71 Z2023 71) 119),Z3467,Z7014⟩,⟨(R (R Z933 u81 81) u114 114),(R Z2342 u105 105),Z3829,Z7462⟩,⟨Z1405,Z2647,Z5978,Z7747⟩⟩,⟨⟨(R u65 Z128 65),Z1858,(R u119 Z3252 119),Z6843⟩,⟨(R u10 Z567 10),(R u41 (R (R Z2105 u9 9) u33 33) 41),Z3560,Z7319⟩,⟨Z1019,(R u112 Z2389 112),Z3881,Z7500⟩,⟨(R u96 Z1451 96),(R Z2755 u50 50),Z6286,Z7810⟩⟩,⟨⟨Z190,Z1887,Z3323,Z6933⟩,⟨(R u93 Z660 93),Z2225,Z3665,Z7375⟩,⟨(R u86 (R u85 Z1122 85) 86),(R u112 Z2472 112),Z4848,Z7555⟩,⟨(R u96 Z1608 96),(R u119 Z2869 119),Z6442,(R u96 Z1608 96)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z1955,Z3378,Z6965⟩,⟨Z773,(R u112 Z2275 112),Z3764,Z7415⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R u113 Z2513 113),Z5362,Z7606⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3045,Z6656,(R u113 (R u65 Z1701 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1818,(R u93 Z3147 93),Z6797⟩,⟨Z518,(R u48 Z2047 48),Z3495,Z7030⟩,⟨(R (R Z983 u81 81) u87 87),(R Z2347 u105 105),Z3854,Z7474⟩,⟨(R Z1409 u89 89),Z2674,Z6008,Z7770⟩⟩,⟨⟨Z158,Z1866,(R u48 (R u32 Z3274 32) 48),Z6858⟩,⟨(R Z612 u74 74),Z2136,Z3632,Z7326⟩,⟨Z1027,(R u48 Z2411 48),Z4216,Z7526⟩,⟨(R u93 (R u85 Z1506 85) 93),(R (R Z2781 u114 114) u117 117),Z6314,Z7842⟩⟩,⟨⟨(R u1 Z212 1),(R Z1897 u33 33),Z3327,Z6944⟩,⟨Z695,(R Z2239 u105 105),Z3675,Z7391⟩,⟨(R u86 (R u85 Z1128 85) 86),(R u112 Z2476 112),Z4946,Z7566⟩,⟨(R u96 Z1644 96),(R u122 (R u113 Z2924 113) 122),Z6548,(R u96 Z1644 96)⟩⟩,⟨⟨Z353,Z1969,Z3397,Z6992⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2286 112),Z3771,Z7422⟩,⟨(R u25 (R u10 Z1315 10) 25),(R u113 Z2603 113),Z5669,Z7618⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3051,Z6718,(R (R (R Z1735 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1834,(R u122 Z3189 122),Z6808⟩,⟨Z551,(R u112 Z2064 112),Z3503,Z7298⟩,⟨Z989,(R u112 Z2375 112),Z3862,Z7482⟩,⟨(R u32 Z1426 32),(R Z2678 u114 114),Z6066,Z7785⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),Z1873,(R u112 (R u96 Z3309 96) 112),Z6877⟩,⟨Z620,(R u122 Z2179 122),Z3639,Z7360⟩,⟨Z1034,(R u112 Z2431 112),Z4496,Z7533⟩,⟨(R u32 Z1535 32),(R u119 (R (R Z2836 u87 87) u117 117) 119),Z6361,(R u32 Z1535 32)⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),Z1924,Z3335,Z6950⟩,⟨Z743,(R u48 Z2247 48),Z3703,Z7402⟩,⟨(R u32 Z1210 32),(R u112 Z2481 112),Z5067,Z7592⟩,⟨(R u96 Z1652 96),(R u122 (R Z2993 u114 114) 122),Z6570,(R u96 Z1652 96)⟩⟩,⟨⟨(R u71 Z385 71),Z1976,Z3427,Z7000⟩,⟨Z883,(R u41 Z2308 41),Z3794,Z7448⟩,⟨(R u25 Z1374 25),(R u119 (R u113 Z2613 113) 119),Z5693,Z7626⟩,⟨(R Z1759 u114 114),(R u122 Z3082 122),Z6765,(R Z1759 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1787 u3 3) u33 33),Z3105,Z6783⟩,⟨(R u10 Z471 10),(R u119 Z2017 119),Z3449,Z7008⟩,⟨(R u86 Z920 86),Z2329,Z3823,Z7456⟩,⟨Z1396,Z2628,Z5706,Z7742⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1854,(R Z3236 u55 55),Z6816⟩,⟨Z563,(R u112 Z2073 112),Z3553,Z7312⟩,⟨Z1015,(R u112 Z2386 112),Z3874,Z7495⟩,⟨(R u96 Z1445 96),Z2734,Z6258,Z7803⟩⟩,⟨⟨Z187,Z1881,Z3320,Z6924⟩,⟨(R (R Z643 u9 9) u29 29),(R u41 Z2205 41),Z3649,Z7369⟩,⟨Z1039,(R u112 Z2436 112),Z4778,Z7541⟩,⟨(R u96 (R u93 Z1601 93) 96),(R Z2864 u55 55),Z6414,(R u96 (R u93 Z1601 93) 96)⟩⟩,⟨⟨(R u86 Z293 86),Z1950,Z3357,Z6961⟩,⟨(R u71 Z765 71),(R u112 Z2269 112),Z3758,Z7410⟩,⟨(R u96 (R u86 Z1242 86) 96),(R u112 Z2487 112),Z5353,Z7600⟩,⟨(R u96 Z1657 96),Z3018,Z6594,(R u96 Z1657 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1814,Z3132,Z6791⟩,⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R u48 Z2032 48),Z3488,Z7015⟩,⟨Z936,(R Z2343 u105 105),Z3830,Z7463⟩,⟨Z1406,Z2648,Z5990,Z7754⟩⟩,⟨⟨(R u65 Z129 65),Z1859,(R u119 Z3255 119),Z6850⟩,⟨Z590,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z3561,Z7322⟩,⟨Z1022,(R u112 Z2390 112),Z3886,Z7522⟩,⟨(R u96 Z1452 96),(R (R Z2759 u22 22) u50 50),Z6288,Z7811⟩⟩,⟨⟨Z191,Z1891,Z3324,Z6936⟩,⟨(R u93 Z663 93),Z2235,Z3668,Z7376⟩,⟨(R u86 (R u85 Z1124 85) 86),(R u112 Z2473 112),Z4905,Z7556⟩,⟨(R u32 Z1633 32),(R u119 Z2873 119),Z6444,(R u32 Z1633 32)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u87 87),Z1956,Z3393,Z6966⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2279 112),Z3765,Z7417⟩,⟨(R (R (R u25 (R (R Z1279 u9 9) u17 17) 25) u29 29) u57 57),(R u113 Z2518 113),(R Z5526 u87 87),Z7607⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3046,Z6666,(R u113 (R u65 Z1704 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1821,(R Z3152 u117 117),Z6798⟩,⟨Z531,(R u48 Z2050 48),Z3496,Z7036⟩,⟨(R (R Z985 u81 81) u87 87),(R u48 Z2359 48),Z3857,Z7477⟩,⟨(R Z1410 u89 89),(R Z2675 u114 114),Z6012,Z7771⟩⟩,⟨⟨Z159,Z1869,(R u48 (R u32 Z3284 32) 48),Z6861⟩,⟨(R Z614 u74 74),(R u41 (R u10 Z2143 10) 41),Z3633,Z7327⟩,⟨Z1029,(R u112 Z2428 112),Z4232,Z7529⟩,⟨(R u93 (R u85 Z1507 85) 93),(R u119 Z2821 119),Z6318,Z7848⟩⟩,⟨⟨Z247,(R (R Z1920 u69 69) u117 117),Z3328,Z6945⟩,⟨(R (R Z720 u74 74) u94 94),Z2240,Z3697,Z7397⟩,⟨(R u86 (R u85 Z1131 85) 86),(R u112 Z2477 112),Z4992,Z7588⟩,⟨(R u96 Z1645 96),(R u113 Z2930 113),Z6552,(R u96 Z1645 96)⟩⟩,⟨⟨(R Z377 u7 7),Z1971,Z3418,Z6993⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2287 112),Z3773,Z7444⟩,⟨(R u122 Z1348 122),(R u113 Z2604 113),Z5671,Z7621⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3052,Z6723,(R (R (R Z1736 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1843,(R u122 Z3190 122),Z6809⟩,⟨Z559,(R u112 Z2065 112),Z3505,Z7299⟩,⟨Z992,(R u112 Z2376 112),Z3866,Z7488⟩,⟨(R u32 Z1431 32),(R Z2680 u114 114),Z6080,Z7786⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),Z1874,(R u112 (R u96 Z3310 96) 112),Z6883⟩,⟨Z622,(R (R Z2184 u74 74) u105 105),Z3641,Z7362⟩,⟨Z1035,(R u112 Z2432 112),Z4512,Z7534⟩,⟨(R u32 Z1580 32),(R u119 (R (R Z2837 u87 87) u117 117) 119),Z6363,(R u32 Z1580 32)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),Z1930,Z3337,Z6951⟩,⟨(R Z748 u7 7),(R u48 Z2248 48),Z3704,Z7403⟩,⟨(R u32 Z1219 32),(R u112 Z2482 112),Z5137,Z7595⟩,⟨(R u96 Z1653 96),(R u122 (R Z2994 u114 114) 122),Z6571,(R u96 Z1653 96)⟩⟩,⟨⟨Z392,Z1977,Z3428,Z7001⟩,⟨(R (R (R Z904 u2 2) u17 17) u22 22),(R u41 Z2312 41),Z3799,Z7451⟩,⟨(R u25 Z1375 25),(R u119 (R u113 Z2614 113) 119),Z5694,Z7632⟩,⟨(R Z1761 u114 114),Z3087,Z6770,(R Z1761 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z3126 u57 57),Z6784⟩,⟨(R u10 Z472 10),(R u119 (R u71 Z2019 71) 119),Z3452,Z7010⟩,⟨(R u86 Z921 86),Z2335,Z3827,Z7459⟩,⟨Z1403,Z2645,Z5707,Z7743⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1856,(R u119 Z3248 119),Z6817⟩,⟨Z564,(R u112 Z2074 112),Z3555,Z7314⟩,⟨Z1017,(R u112 Z2387 112),Z3875,Z7496⟩,⟨(R u96 Z1446 96),Z2737,Z6260,Z7806⟩⟩,⟨⟨Z188,Z1885,Z3321,Z6930⟩,⟨(R (R Z644 u9 9) u29 29),Z2209,Z3651,Z7371⟩,⟨Z1040,(R u112 Z2437 112),Z4839,Z7544⟩,⟨(R u96 (R u93 Z1602 93) 96),Z2866,Z6418,(R u96 (R u93 Z1602 93) 96)⟩⟩,⟨⟨(R Z295 u69 69),Z1951,Z3359,Z6962⟩,⟨(R u71 Z767 71),(R u112 Z2273 112),Z3761,Z7413⟩,⟨(R u96 Z1245 96),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5359,Z7603⟩,⟨(R u96 (R Z1658 u94 94) 96),(R (R Z3023 u51 51) u57 57),Z6596,(R u96 (R Z1658 u94 94) 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1815,(R u93 Z3135 93),Z6792⟩,⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R u48 Z2041 48),Z3489,Z7025⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z2344 u105 105),Z3831,Z7466⟩,⟨(R Z1407 u89 89),(R (R Z2651 u50 50) u51 51),Z5994,Z7761⟩⟩,⟨⟨(R u65 Z130 65),Z1860,Z3260,Z6855⟩,⟨Z599,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z3613,Z7323⟩,⟨Z1024,(R u48 Z2405 48),Z4100,Z7523⟩,⟨(R u96 Z1457 96),(R u86 Z2775 86),Z6298,Z7817⟩⟩,⟨⟨(R u1 Z199 1),(R Z1893 u33 33),Z3325,Z6937⟩,⟨(R Z666 u69 69),(R Z2236 u105 105),Z3670,Z7387⟩,⟨(R u86 (R u85 Z1125 85) 86),(R u112 Z2474 112),Z4915,Z7559⟩,⟨(R u32 Z1636 32),Z2892,Z6534,(R u32 Z1636 32)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u87 87),Z1957,Z3394,Z6969⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2280 112),Z3767,Z7418⟩,⟨(R (R (R u25 (R (R Z1280 u9 9) u17 17) 25) u29 29) u57 57),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z5597,Z7610⟩,⟨Z1712,Z3047,Z6668,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1822,Z3158,Z6804⟩,⟨(R (R Z536 u3 3) u9 9),(R u112 Z2058 112),Z3498,Z7293⟩,⟨(R Z986 u81 81),(R u48 Z2362 48),Z3859,Z7478⟩,⟨Z1411,(R Z2676 u114 114),Z6022,Z7774⟩⟩,⟨⟨Z160,Z1870,(R u112 (R u96 Z3300 96) 112),Z6862⟩,⟨(R Z617 u74 74),(R u41 (R u10 Z2145 10) 41),Z3635,Z7330⟩,⟨Z1030,(R u112 Z2429 112),Z4424,Z7530⟩,⟨(R u93 (R u85 Z1512 85) 93),(R u119 (R Z2834 u117 117) 119),Z6328,(R u93 (R u85 Z1512 85) 93)⟩⟩,⟨⟨Z249,(R (R Z1922 u69 69) u117 117),Z3331,Z6946⟩,⟨(R (R Z723 u74 74) u94 94),(R Z2241 u105 105),Z3699,Z7398⟩,⟨(R (R u86 Z1147 86) u94 94),(R u112 Z2479 112),Z4996,Z7589⟩,⟨(R u96 Z1646 96),(R u122 Z2978 122),Z6562,(R u96 Z1646 96)⟩⟩,⟨⟨Z379,Z1972,Z3420,Z6996⟩,⟨(R u112 (R u96 Z822 96) 112),Z2295,Z3774,Z7445⟩,⟨(R (R (R Z1354 u74 74) u89 89) u94 94),(R u113 Z2605 113),Z5679,Z7622⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z3078 u58 58),Z6730,(R (R (R Z1737 u2 2) u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1845,(R u122 Z3201 122),Z6810⟩,⟨Z560,(R u112 Z2067 112),Z3506,Z7307⟩,⟨Z993,(R u112 Z2377 112),Z3868,Z7491⟩,⟨(R u32 Z1432 32),(R u49 Z2686 49),Z6084,Z7789⟩⟩,⟨⟨Z178,Z1875,Z3317,Z6918⟩,⟨Z627,Z2189,Z3642,Z7364⟩,⟨Z1036,(R u112 Z2433 112),Z4556,Z7537⟩,⟨(R u32 Z1581 32),(R u119 (R (R Z2839 u87 87) u117 117) 119),Z6366,(R u32 Z1581 32)⟩⟩,⟨⟨(R u86 Z285 86),Z1931,Z3339,Z6953⟩,⟨(R Z749 u7 7),(R u48 Z2254 48),Z3706,Z7405⟩,⟨(R u32 Z1221 32),(R u112 Z2483 112),Z5189,Z7596⟩,⟨(R u96 Z1654 96),(R u122 (R Z2996 u114 114) 122),Z6578,(R u96 Z1654 96)⟩⟩,⟨⟨Z405,(R u119 Z2006 119),Z3434,Z7003⟩,⟨(R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50),(R u41 Z2313 41),Z3800,Z7452⟩,⟨(R u25 Z1376 25),(R u113 Z2615 113),Z5701,Z7733⟩,⟨(R Z1762 u114 114),Z3088,Z6778,(R Z1762 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16148 ok16148)
