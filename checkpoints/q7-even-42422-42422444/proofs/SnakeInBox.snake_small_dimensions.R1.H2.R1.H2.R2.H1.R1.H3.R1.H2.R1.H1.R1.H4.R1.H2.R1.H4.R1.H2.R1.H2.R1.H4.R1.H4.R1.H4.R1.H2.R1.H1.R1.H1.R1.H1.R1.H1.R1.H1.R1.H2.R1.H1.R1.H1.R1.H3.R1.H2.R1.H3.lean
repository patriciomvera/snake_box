import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31538 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 783705504496336912) (lf 548875) (lf 548875)) (node (lf 105015105872015) (lf 7600842268271616311320) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712333) (lf 90169080578056) (lf 1712333) (lf 1712333)) (node (lf 113643749955258445145505848) (lf 1107996566926999574) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9961593105863934074890) (lf 1134996726765027356) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 3825655833) (lf 7896017198347805163550) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 8707601870102859120652) (lf 5973385241) (lf 5973385241)) (node (lf 3285391) (lf 134151425392676) (lf 3285391) (lf 3285391))) (node (node (lf 50031738724379) (lf 981880387217866798) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 10805641224) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 9530359822) (lf 1827023) (lf 1827023)) (node (lf 3457321) (lf 134156257230956) (lf 3457321) (lf 3457321))) (node (node (lf 99517413531813) (lf 1080983768276009050) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291233317385788735498) (lf 15838748780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080994218401956012) (lf 16778215444) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3195235))) (node (node (node (lf 92369178460297) (lf 1134986279256612880) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879702701) (lf 7526983236581629083676) (lf 11879702701) (lf 11879702701)) (node (lf 120410953375891) (lf 115457848393736) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727731871803) (lf 9002749782979330211866) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 44531361882121) (lf 1116982328389730334) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 7896134291938117009438) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 8560181039900245147660) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 9003074047650059616292) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539944263818) (lf 1116991674574110772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564833) (lf 891801246435426318) (lf 1564833) (lf 1564833)) (node (lf 1990891) (lf 8560235084195285319694) (lf 1990891) (lf 1990891)) (node (lf 3473723) (lf 8707809067571555745862) (lf 3473723) (lf 3473723))) (node (node (lf 31338833174565) (lf 5829873768000938803216) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285802504266) (lf 111058056986657) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 111225898279994892218925104) (lf 127550731649044) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3285391))) (node (node (node (lf 15944059559947) (lf 927831143637172248) (lf 15944059559947) (lf 15944059559947)) (node (lf 3825639461) (lf 7600842270470639566876) (lf 3825639461) (lf 3825639461)) (node (lf 14564368595) (lf 9002920909869565952008) (lf 14564368595) (lf 14564368595)) (node (lf 68727329366077) (lf 8560181047596826542106) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14094123155) (lf 1080956280485314600) (lf 14094123155) (lf 14094123155)) (node (lf 1126004373065261210) (lf 7600869300864496861228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 120410684874907) (lf 945833992576466958) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375385) (lf 7748542329347709157414) (lf 3375385) (lf 3375385))) (node (node (lf 34636696870935) (lf 954865386523361338) (lf 34636696870935) (lf 34636696870935)) (node (lf 1468220762757849154) (lf 127554154201110) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7449976939) (lf 7382155284) (lf 7449976939) (lf 7449976939)) (node (lf 3195211) (lf 9076861044835752968266) (lf 3195211) (lf 3195211))) (node (node (lf 97318121808009) (lf 7600833256674315042832) (lf 97318121808009) (lf 97318121808009)) (node (lf 52232104534087) (lf 8559928836122088685576) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727329169461) (lf 891802890870751254) (lf 68727329169461) (lf 68727329169461)) (lf 3342711))) (node (node (node (lf 918820095555379338) (lf 774708756574732316) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1098981675520925860) (lf 9150566931048665137180) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804250415315) (lf 7305550241306580729868) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846348479) (lf 9224416956638909235226) (lf 16846348479) (lf 16846348479))) (node (node (lf 1252047979033067543) (lf 1080958479508570156) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107357) (lf 8043618184630142189620) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 693632415322816526) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 129755928952906) (lf 3408159) (lf 3408159))) (node (node (lf 1318945) (lf 963883580894396494) (lf 1318945) (lf 1318945)) (node (lf 1908873) (lf 11140382753) (lf 1908873) (lf 1908873)) (node (lf 62129722466349) (lf 945846087204503572) (lf 62129722466349) (lf 62129722466349)) (lf 3391829)) (node (node (lf 130304007577741) (lf 6346391613663047041048) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 909801896485765128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440148023) (lf 13556596758) (lf 66528440148023) (lf 66528440148023)) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 837748700024881168) (lf 1335443) (lf 1335443)) (node (lf 104465417232526) (lf 7600878297068635340824) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712273) (lf 9002749773083725561864) (lf 1712273) (lf 1712273)) (node (lf 136905775554745) (lf 1108000964973576214) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 113810124972175) (lf 783715955963707422) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 8043600158137004769310) (lf 8120639541) (lf 8120639541)) (node (lf 1777879) (lf 8707610877302113878028) (lf 1777879) (lf 1777879)) (node (lf 3350935) (lf 7748524313849688014884) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707979) (lf 1116988373153112110) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819292335) (lf 88520081440780) (lf 12819292335) (lf 12819292335)) (node (lf 1056863) (lf 7453376396575170412558) (lf 1056863) (lf 1056863)) (node (lf 3457325) (lf 16509747310) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 1117024659922944112) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 16375881844) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129856700463) (lf 1062958370958917652) (lf 62129856700463) (lf 62129856700463)) (lf 3342691))) (node (node (node (lf 5033271307) (lf 711652308504789016) (lf 5033271307) (lf 5033271307)) (node (lf 11879686313) (lf 8855148809891132719132) (lf 11879686313) (lf 11879686313)) (node (lf 981902380739747986) (lf 134149546344456) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1702428286225432634) (lf 7305658335394219212826) (lf 1702428286225432634) (lf 1702428286225432634))) (node (node (lf 82209907429036952849055752) (lf 774711499381112872) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124059) (lf 8855419026968287068190) (lf 4094124059) (lf 4094124059)) (node (lf 67626072694811) (lf 8707773006888699510796) (lf 67626072694811) (lf 67626072694811)) (node (lf 3490065) (lf 115459861659686) (lf 3490065) (lf 3490065))) (node (node (lf 15944730714125) (lf 837769590745808950) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 91270269943828) (lf 1515697) (lf 1515697)) (node (lf 1908841) (lf 9003056021156922195982) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 1062958371093446726) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241161) (lf 7895909104260166680592) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082829) (lf 115459526344786) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506722107568) (lf 1099008059235991572) (lf 132506722107568) (lf 132506722107568)) (lf 3457393))) (node (node (node (lf 42333143965709) (lf 963859940656201752) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171301) (lf 8043600157037493141532) (lf 7852171301) (lf 7852171301)) (node (lf 134154915848402) (lf 8707809033486695284744) (lf 134154915848402) (lf 134154915848402)) (node (lf 114852675792889672121417788) (lf 9076689881661633511450) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801187861) (lf 783720904101576748) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 8855247897879028072492) (lf 4094124085) (lf 4094124085)) (node (lf 999919527894007962) (lf 693632409685639182) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 1107976775717994534) (lf 3490073) (lf 3490073))) (node (node (lf 52231030431771) (lf 981886979388497978) (lf 52231030431771) (lf 52231030431771)) (node (lf 1777863) (lf 747686059164614682) (lf 1777863) (lf 1777863)) (node (lf 7449960523) (lf 738675003700232212) (lf 7449960523) (lf 7449960523)) (node (lf 3342667) (lf 9224480033421971603530) (lf 3342667) (lf 3342667))) (node (node (lf 6789194545579406164104) (lf 7600842263873569800208) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197556239) (lf 747672307484491784) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028083) (lf 90167335747606) (lf 139104933028083) (lf 139104933028083)) (lf 3506553))) (node (node (node (lf 1171471) (lf 819744752848519196) (lf 1171471) (lf 1171471)) (node (lf 3691307031) (lf 6862945487022662680606) (lf 3691307031) (lf 3691307031)) (node (lf 135804116164807) (lf 1098955282677137420) (lf 135804116164807) (lf 135804116164807)) (node (lf 137455464071358) (lf 9224480007033692536858) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 84626873552489231146975240) (lf 1135001675037114412) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091061) (lf 8043735281518988918842) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 738668411596603406) (lf 6376087631) (lf 6376087631)) (node (lf 3195173) (lf 137452510462026) (lf 3195173) (lf 3195173))) (node (node (lf 270353) (lf 1117005968225271886) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 13288128545) (lf 1663051) (lf 1663051)) (node (lf 13429734148749316948012) (lf 11140382740) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3211609)) (node (node (lf 130304812884109) (lf 7600770210677578252312) (lf 130304812884109) (lf 130304812884109)) (node (lf 999912930287337614) (lf 6051225685288554807304) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130803) (lf 901142) (lf 16712130803) (lf 16712130803)) (lf 117658683621443)))) (node (node (node (node (lf 1188972293469110281) (lf 954852740864573456) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3288719401) (lf 7896125281440327368728) (lf 3288719401) (lf 3288719401)) (node (lf 1522263958689046594) (lf 7305658325498614562824) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905641238713) (lf 137447141654550) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 927828394321764490) (lf 837759151492251678) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639157) (lf 7896044219945569435678) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 127552744914956) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 7748542328248197529636) (lf 3547567) (lf 3547567))) (node (node (lf 120407194837147) (lf 837768497676632116) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564847) (lf 891801246301208588) (lf 1564847) (lf 1564847)) (node (lf 1827033) (lf 9002902898769591320590) (lf 1827033) (lf 1827033)) (node (lf 3162419) (lf 137455463252086) (lf 3162419) (lf 3162419))) (node (node (lf 161631833538599) (lf 1135043456478969976) (lf 161631833538599) (lf 161631833538599)) (node (lf 1053962173398221003) (lf 16778535034) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13503521126143666798638) (lf 1062960569982205972) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3309929))) (node (node (node (lf 9597722763) (lf 783709902542848024) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 8043537106642709839900) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 7748524298456525225992) (lf 1744981) (lf 1744981)) (node (lf 16980598971) (lf 115459056353306) (lf 16980598971) (lf 16980598971))) (node (node (lf 97316511015049) (lf 819747502097350696) (lf 97316511015049) (lf 97316511015049)) (node (lf 67624193450011) (lf 7600842277067709333544) (lf 67624193450011) (lf 67624193450011)) (node (lf 104576584825608357357895706) (lf 1062926485256241164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 134151559610406) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 963870386754863158) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 111061479538708) (lf 581699) (lf 581699)) (node (lf 197920146923560) (lf 1107963581578461198) (lf 197920146923560) (lf 197920146923560)) (node (lf 3522881) (lf 8560235117180634153034) (lf 3522881) (lf 3522881))) (node (node (lf 89464347826477860678582280) (lf 6862900443329807499280) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 15906513101) (lf 630578722004631560) (lf 15906513101) (lf 15906513101)) (node (lf 16443662547) (lf 10334978070) (lf 16443662547) (lf 16443662547)) (lf 3178869))) (node (node (node (lf 9887797112474236461066) (lf 1080947480969371672) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 93091568025198314593222676) (lf 8043618171436002656284) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65427317907539) (lf 9003074032256896827400) (lf 65427317907539) (lf 65427317907539)) (node (lf 139105067180221) (lf 9076707896060143026202) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1243039680132513813) (lf 837764093187670060) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094074925) (lf 8855256905078282829868) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 945833992576483342) (lf 6241869909) (lf 6241869909)) (node (lf 3293467) (lf 127556637229126) (lf 3293467) (lf 3293467))) (node (node (lf 105014032031887) (lf 1135009369000796218) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027382921) (lf 1044919782924886042) (lf 14027382921) (lf 14027382921)) (node (lf 15906726091) (lf 945840589646282772) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 1126027458379628648) (lf 3490125) (lf 3490125))) (node (node (lf 8560118009301034123400) (lf 5829873772398985314328) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858300615) (lf 1062924286098046984) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641074869) (lf 11140382742) (lf 136905641074869) (lf 136905641074869)) (lf 3277179))) (node (node (node (lf 43432789811215) (lf 918820090991370268) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669479) (lf 6641602572536254922782) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568621101266) (lf 6051225687487578062860) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1056889) (lf 8707610890496253411364) (lf 1056889) (lf 1056889))) (node (node (lf 118757994471560) (lf 819750800632234030) (lf 118757994471560) (lf 118757994471560)) (node (lf 9298010295745849426076) (lf 9298276037806919712880) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6375989279) (lf 7748380186566983991310) (lf 6375989279) (lf 6375989279)) (node (lf 3326245) (lf 134154512400466) (lf 3326245) (lf 3326245))) (node (node (lf 1319057) (lf 981901277938794580) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 13557047370) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127639757) (lf 13288128532) (lf 139104127639757) (lf 139104127639757)) (lf 3375457)) (node (node (lf 1062952877965025420) (lf 8855148807692109463576) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465169) (lf 7748326140072920563720) (lf 5436465169) (lf 5436465169)) (node (lf 16577650871) (lf 909835981346619414) (lf 16577650871) (lf 16577650871)) (lf 702640711203520528)))) (node (node (node (node (lf 1188972293469110281) (lf 1080943082922860560) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7583703085) (lf 6420178592157042720796) (lf 7583703085) (lf 7583703085)) (node (lf 118211795902611) (lf 9002758780282980319240) (lf 118211795902611) (lf 118211795902611)) (node (lf 1121531563521802424) (lf 7305649328194964455450) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1187857) (lf 963859941058854942) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 9297996769550045495326) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 135249326424076) (lf 16711884953) (lf 16711884953)) (node (lf 3293449) (lf 9224317882944665042980) (lf 3293449) (lf 3293449))) (node (node (lf 120409073901723) (lf 954862087988478004) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 725164211931660302) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 909805197436993550) (lf 1777825) (lf 1777825)) (node (lf 3326259) (lf 909835983762571334) (lf 3326259) (lf 3326259))) (node (node (lf 100066833784994) (lf 6346364587667236257808) (lf 100066833784994) (lf 100066833784994)) (node (lf 1053962173398212746) (lf 909835985037639750) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129722695761) (lf 1126010965704917012) (lf 62129722695761) (lf 62129722695761)) (lf 3244397))) (node (node (node (lf 13624270987) (lf 837759151089598488) (lf 13624270987) (lf 13624270987)) (node (lf 20535754804) (lf 8043555121041219354652) (lf 20535754804) (lf 20535754804)) (node (lf 64327403610133) (lf 7748542312855034740744) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846119099) (lf 134150754304026) (lf 16846119099) (lf 16846119099))) (node (node (lf 7674638256168252850316) (lf 927833893154439208) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 138001528610971) (lf 7527055302971760164908) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003676356811) (lf 78066802130958) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211543) (lf 8707755006783841157158) (lf 3211543) (lf 3211543))) (node (node (lf 846764701413228684) (lf 1135007172595253302) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1736908) (lf 135250735710228) (lf 1736908) (lf 1736908)) (node (lf 16175145129) (lf 91262015422484) (lf 16175145129) (lf 16175145129)) (node (lf 3227975) (lf 1044946171607187530) (lf 3227975) (lf 3227975))) (node (node (lf 92919941079177) (lf 6420223621556246741008) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062963875027697804) (lf 6124958618387998687240) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007157) (lf 1098962979258581014) (lf 2007157) (lf 2007157)) (lf 3211639))) (node (node (node (lf 112710479126669) (lf 1134990677303123992) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098981675520925860) (lf 7600977378459460927516) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426781003799) (lf 5682236762817187397644) (lf 65426781003799) (lf 65426781003799)) (node (lf 139105000128700) (lf 9002956948562189631514) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 47832447000599) (lf 927836086473351212) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107757) (lf 9298113870836938735660) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 6125012664882062114830) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 135253218738246) (lf 3473693) (lf 3473693))) (node (node (lf 999887088878043278) (lf 1080976068271767619) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1908945) (lf 11007172644) (lf 1908945) (lf 1908945)) (node (lf 68727060930667) (lf 1107970178647539732) (lf 68727060930667) (lf 68727060930667)) (lf 3227987)) (node (node (lf 11068532865974057410572) (lf 7526974227183351070744) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 113813078204559) (lf 1125974681820758024) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117027414004367540) (lf 1044926379994693654) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3441021))) (node (node (node (lf 43433863536651) (lf 981874339434151964) (lf 43433863536651) (lf 43433863536651)) (node (lf 135252279746726) (lf 7600842271570151194654) (lf 135252279746726) (lf 135252279746726)) (node (lf 1777753) (lf 9002704739286475030540) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 115459727441956) (lf 3219847) (lf 3219847))) (node (node (lf 32437673631771) (lf 918829986596020270) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 725157614459142152) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 111060204470286) (lf 14967070879) (lf 14967070879)) (node (lf 3260711) (lf 15570157672) (lf 3260711) (lf 3260711))) (node (node (lf 29140078370853) (lf 1080981569252753494) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918146) (lf 15570575464) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132507057627309) (lf 15838576660) (lf 132507057627309) (lf 132507057627309)) (lf 3490145)) (node (node (lf 34637770711055) (lf 7527046284777389129752) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448525) (lf 9002704737087451774984) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393817) (lf 945866977925742614) (lf 66528440393817) (lf 66528440393817)) (lf 756683906732064784))))) (node (node (node (node (node (lf 17314627594) (lf 810737552788455440) (lf 17314627594) (lf 17314627594)) (node (lf 855780697969049742) (lf 8043564126041450856472) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948557) (lf 7305649318299359805448) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955257345633878072) (lf 1126010965704917014) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9961593105864873598986) (lf 756694358199435294) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120639543) (lf 8043591150937750011934) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 9002749775282748817420) (lf 8120901657) (lf 8120901657)) (node (lf 3293443) (lf 135250937036836) (lf 3293443) (lf 3293443))) (node (node (lf 32437673615371) (lf 1080959579020197934) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819325103) (lf 909815644542287880) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 134149948997646) (lf 14966972575) (lf 14966972575)) (node (lf 3506473) (lf 135255768875116) (lf 3506473) (lf 3506473))) (node (node (lf 94569275629730) (lf 1080983764853276739) (lf 94569275629730) (lf 94569275629730)) (node (lf 120410416455883) (lf 901153) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135037413930401964) (lf 909835981346619412) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3228003))) (node (node (node (lf 1138699) (lf 734172511369134104) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 7600770212876601507868) (lf 11879702697) (lf 11879702697)) (node (lf 133605092909203) (lf 127552476479496) (lf 133605092909203) (lf 133605092909203)) (node (lf 67627146502203) (lf 9076536759274302636058) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 82208726765350394861289480) (lf 1116979577060089886) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622809) (lf 8043708244528061857822) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 8707754992490189996044) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408145) (lf 1125990074984284196) (lf 3408145) (lf 3408145))) (node (node (lf 8043618171440365453450) (lf 1116991671687995444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 945844441963970574) (lf 1548473) (lf 1548473)) (node (lf 1925283) (lf 9076743918260092289038) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 1044943972583931974) (lf 3506491) (lf 3506491))) (node (node (lf 22542605918217) (lf 6420169578360718196752) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 111061479833674) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057856689) (lf 1099005860212703252) (lf 132507057856689) (lf 132507057856689)) (lf 3309935))) (node (node (node (lf 42332338626571) (lf 927825091357073432) (lf 42332338626571) (lf 42332338626571)) (node (lf 4094074917) (lf 6862999529118679597084) (lf 4094074917) (lf 4094074917)) (node (lf 134704738771155) (lf 9076707886164538376200) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792889672658419804) (lf 8707755000186771390490) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139004497941) (lf 1080956277062393896) (lf 29139004497941) (lf 29139004497941)) (node (lf 137451571470490) (lf 7822230229749414133804) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003407855771) (lf 1044913185855012878) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408153) (lf 9076743931454231822374) (lf 3408153) (lf 3408153))) (node (node (lf 52228882915351) (lf 954865381221621818) (lf 52228882915351) (lf 52228882915351)) (node (lf 14430101703) (lf 129753177489430) (lf 14430101703) (lf 14430101703)) (node (lf 8255283307) (lf 134148203397140) (lf 8255283307) (lf 8255283307)) (node (lf 3244363) (lf 9224434997425697816650) (lf 3244363) (lf 3244363))) (node (node (lf 128104984289445) (lf 7895981161854204739600) (lf 128104984289445) (lf 128104984289445)) (node (lf 61028197556295) (lf 9002650693891923230728) (lf 61028197556295) (lf 61028197556295)) (node (lf 1675407239156768820) (lf 909817289648668694) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3408249))) (node (node (node (lf 918828891648401546) (lf 774704902311346204) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 693631310173995020) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846151871) (lf 9003074042152501477402) (lf 16846151871) (lf 16846151871))) (node (node (lf 1252047979033116695) (lf 1080958476085649452) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16980091067) (lf 8043618185729653817398) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 6125057700878335901710) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 13556891722) (lf 3473695) (lf 3473695))) (node (node (lf 270367) (lf 981897979403911246) (lf 270367) (lf 270367)) (node (lf 15638077577) (lf 11141390374) (lf 15638077577) (lf 15638077577)) (node (lf 68726792233005) (lf 1062939679260966932) (lf 68726792233005) (lf 68726792233005)) (lf 3424597)) (node (node (lf 103915460010125) (lf 6641539518842936737816) (lf 103915460010125) (lf 103915460010125)) (node (lf 936862535504150670) (lf 1044909887320145928) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 205616728432694) (lf 14093533206) (lf 205616728432694) (lf 205616728432694)) (lf 94568939282476)))) (node (node (node (node (lf 10872832138) (lf 918823943845543952) (lf 10872832138) (lf 10872832138)) (node (lf 855780697969049742) (lf 7896026202248525037592) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 9076536749378697986056) (lf 16174948497) (lf 16174948497)) (node (lf 136905775456473) (lf 1108013059601661974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 113811198713999) (lf 783713201077731358) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 7527109338470707314718) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 108861046964236) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 8560181053094384680996) (lf 3449251) (lf 3449251))) (node (node (lf 10404369013426366930954) (lf 1135002774548742190) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819292319) (lf 76974471151628) (lf 12819292319) (lf 12819292319)) (node (lf 778273) (lf 7748524301755060109326) (lf 778273) (lf 778273)) (node (lf 3506477) (lf 16778215534) (lf 3506477) (lf 3506477))) (node (node (lf 30239724216359) (lf 1117024657037197379) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 16509747233) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076637231) (lf 1098987168514752532) (lf 61030076637231) (lf 61030076637231)) (lf 3178857))) (node (node (node (lf 1812062219) (lf 756694357796782104) (lf 1812062219) (lf 1812062219)) (node (lf 11879686289) (lf 9150296715071022415900) (lf 11879686289) (lf 11879686289)) (node (lf 1089988771796639890) (lf 135249057988616) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16980599027) (lf 9076545766473557393434) (lf 16980599027) (lf 16980599027))) (node (node (lf 79724190736521) (lf 783718705078321192) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254890043) (lf 9150566932148176764958) (lf 8254890043) (lf 8254890043)) (node (lf 67626072629275) (lf 909804097925365772) (lf 67626072629275) (lf 67626072629275)) (node (lf 3522833) (lf 127554489745446) (lf 3522833) (lf 3522833))) (node (node (lf 51129237069837) (lf 918834390481076278) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 270356) (lf 1515681) (lf 1515681)) (node (lf 66528037642281) (lf 1062927584767868942) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440961) (lf 9076861042636729712710) (lf 3440961) (lf 3440961))) (node (node (lf 26940786647049) (lf 8043483056850111528976) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480331) (lf 76974940848136) (lf 15906480331) (lf 15906480331)) (node (lf 1085497268139327664) (lf 1126029657402867732) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3482023))) (node (node (node (lf 42334217707533) (lf 981874339165716504) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852171285) (lf 7527109337371195686940) (lf 7852171285) (lf 7852171285)) (node (lf 1761367) (lf 945830695921139720) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 9224263834251578359834) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1243022086335823893) (lf 783720897659125804) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 4094124077) (lf 9150395803058917769260) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967331868826) (lf 9529638926) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522841) (lf 1125991174495911974) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572614550798358) (lf 1080966172667043898) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1908935) (lf 10335035418) (lf 1908935) (lf 1908935)) (node (lf 8255266891) (lf 747682203089190932) (lf 8255266891) (lf 8255266891)) (node (lf 3375437) (lf 9003056058540317540434) (lf 3375437) (lf 3375437))) (node (node (lf 8560118009301034123428) (lf 8043618164838932889616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 61028197523471) (lf 9126969352) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104664576213) (lf 1098968476816801814) (lf 139104664576213) (lf 139104664576213)) (lf 3539321))) (node (node (node (lf 17043571204107) (lf 837759151358033948) (lf 17043571204107) (lf 17043571204107)) (node (lf 7986405415) (lf 7600815249972386922526) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068487) (lf 9395421196) (lf 135804653068487) (lf 135804653068487)) (node (lf 16779034814) (lf 91270471270436) (lf 16779034814) (lf 16779034814))) (node (node (lf 84628054252200188107210772) (lf 1135001672419401772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 8855419042361449857082) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 91268994875406) (lf 6376087583) (lf 6376087583)) (node (lf 3227941) (lf 127557442535506) (lf 3227941) (lf 3227941))) (node (node (lf 1319071) (lf 1135020366734786638) (lf 1319071) (lf 1319071)) (node (lf 50033081294923) (lf 13288874054) (lf 50033081294923) (lf 50033081294923)) (node (lf 13429788191944845393964) (lf 945847186716147732) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3359067)) (node (node (lf 846773498580074636) (lf 7822131139562495524888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 6125012661583527231496) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 16375513110) (lf 16712130775) (lf 16712130775)) (lf 734170311808974864)))) (node (node (node (node (lf 145137145610249) (lf 963859940119330832) (lf 145137145610249) (lf 145137145610249)) (node (lf 7583703087) (lf 7896134288639582126104) (lf 7583703087) (lf 7583703087)) (node (lf 1522266157712302146) (lf 7748380183268449107976) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905641107641) (lf 1108019656671526934) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 927837190414786698) (lf 837756396606275614) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639145) (lf 8043618172535514284062) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 129751768203276) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 909817292064899108) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 837768491234181172) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564831) (lf 909815644810723340) (lf 1564831) (lf 1564831)) (node (lf 1827025) (lf 9076689875064563744782) (lf 1827025) (lf 1827025)) (node (lf 3195187) (lf 7748542346939895201862) (lf 3195187) (lf 3195187))) (node (node (lf 100617059377319) (lf 1135043453861691459) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982156300426) (lf 16778272890) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1648378493627121710) (lf 111058056986644) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 3342697))) (node (node (node (lf 10403029131) (lf 810737553325326360) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 6641602571436743295004) (lf 16174686353) (lf 16174686353)) (node (lf 48933972369429) (lf 8707754990291166740488) (lf 48933972369429) (lf 48933972369429)) (node (lf 139105067229403) (lf 127553684439066) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 114908697059465) (lf 837761900606865448) (lf 114908697059465) (lf 114908697059465)) (node (lf 8254873627) (lf 7896026211044618059816) (lf 8254873627) (lf 8254873627)) (node (lf 122610245066955) (lf 9076861010750892507148) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 135251071254566) (lf 3293461) (lf 3293461))) (node (node (lf 85837127663781805736230924) (lf 981884785264377910) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 115459526115348) (lf 614467) (lf 614467)) (node (lf 1621361844068098088) (lf 9224480000436622770190) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3547567) (lf 8707809069770579001418) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678565896) (lf 7526983229984559317008) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14027432077) (lf 639585915219591176) (lf 14027432077) (lf 14027432077)) (node (lf 16846348531) (lf 891797393312530454) (lf 16846348531) (lf 16846348531)) (lf 3277173))) (node (node (node (lf 9887797121270329483274) (lf 1116982327987077144) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 134702591025317) (lf 8855274910680699322396) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 9224434961141814099976) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104664527037) (lf 9224281848650087874586) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182981059645553180693) (lf 918828892922937388) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4094074909) (lf 8043618180232095678508) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 1044913185855029262) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 129755660517446) (lf 3375389) (lf 3375389))) (node (node (lf 122606218076303) (lf 927853684363739212) (lf 122606218076303) (lf 122606218076303)) (node (lf 15638143175) (lf 1044919784603189274) (lf 15638143175) (lf 15638143175)) (node (lf 16846250187) (lf 1044919782924828692) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 1126029657402884204) (lf 3359055) (lf 3359055))) (node (node (lf 8560118009301034107016) (lf 6346382606463792283672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858300559) (lf 74774172827656) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664330421) (lf 891803990382395414) (lf 139104664330421) (lf 139104664330421)) (lf 3309947))) (node (node (node (lf 43433863553039) (lf 927831143905607708) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802505322663) (lf 6862963501421172195358) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068102) (lf 6125012663782550487052) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056881) (lf 747687705479266340) (lf 1056881) (lf 1056881))) (node (node (lf 118759605141657) (lf 837765199141748782) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564735) (lf 88520082333708) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 8560036925811680657422) (lf 14967070935) (lf 14967070935)) (node (lf 3162407) (lf 135254024044626) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 1117009266760155220) (lf 1351843) (lf 1351843)) (node (lf 50033081278475) (lf 14093533217) (lf 50033081278475) (lf 50033081278475)) (node (lf 130307900154029) (lf 13556596756) (lf 130307900154029) (lf 130307900154029)) (lf 3408225)) (node (node (lf 1062952877763625100) (lf 6715371531134182948888) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583965261) (lf 8559982879317617229832) (lf 7583965261) (lf 7583965261)) (node (lf 1117028513516011702) (lf 1044943972181000214) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 734173610343907344)))) (node (node (node (node (lf 10268844169) (lf 1116982327450206224) (lf 10268844169) (lf 10268844169)) (node (lf 3288670225) (lf 6641539521041959993372) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 9076545756577952743432) (lf 133605361361107) (lf 133605361361107)) (node (lf 1121531562716496056) (lf 7453223280784909303834) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 9346855575561) (lf 981874339568369694) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 7600977379558972555294) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 137448349712396) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 8707908128071660404772) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 963869287243235380) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564861) (lf 747686058359308302) (lf 1564861) (lf 1564861)) (node (lf 1712289) (lf 9002920913168100835342) (lf 1712289) (lf 1712289)) (node (lf 3424565) (lf 9002920943954426413126) (lf 3424565) (lf 3424565))) (node (node (lf 100067236438178) (lf 7526956208386795044880) (lf 100067236438178) (lf 100067236438178)) (node (lf 1679437) (lf 945864784204152902) (lf 1679437) (lf 1679437)) (node (lf 62129722695729) (lf 1044950569250865172) (lf 62129722695729) (lf 62129722695729)) (lf 3309933))) (node (node (node (lf 13624369291) (lf 837753098071392280) (lf 13624369291) (lf 13624369291)) (node (lf 20535787572) (lf 9297933718055750565916) (lf 20535787572) (lf 20535787572)) (node (lf 64327672045589) (lf 8560199052099731406856) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298289549712696230074) (lf 135250265948186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7674638256168252850312) (lf 954855490918711336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104466222637210) (lf 6715425585324827770924) (lf 104466222637210) (lf 104466222637210)) (node (lf 122610245001371) (lf 9529622542) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 891803993067012134) (lf 3277079) (lf 3277079))) (node (node (lf 103364831715468) (lf 918836589504331834) (lf 103364831715468) (lf 103364831715468)) (node (lf 1630279) (lf 270358) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 180244) (lf 16712016041) (lf 16712016041)) (node (lf 3260743) (lf 9224416983027188301898) (lf 3260743) (lf 3260743))) (node (node (lf 128104447402149) (lf 7600815242275805528080) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 78074452492296) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 1107970178647539734) (lf 68727597867093) (lf 68727597867093)) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 734173611149213724) (lf 112711552868493) (lf 112711552868493)) (node (lf 134153036562613) (lf 8043699236229295472668) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426780905495) (lf 6051171644292049518604) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105000063164) (lf 9224317877447106904090) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 47832447049751) (lf 954857689941966892) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107741) (lf 8855401020266358947884) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 84671925010446) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 137452242026566) (lf 3490077) (lf 3490077))) (node (node (lf 999903581619609754) (lf 1117004868713644108) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1712265) (lf 945846092506480676) (lf 1712265) (lf 1712265)) (node (lf 68726792478765) (lf 1125984577425457172) (lf 68726792478765) (lf 68726792478765)) (lf 3277139)) (node (node (lf 90673421238059478307602444) (lf 7895909108658213191704) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439694991) (lf 738665108095549448) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135041812513849524) (lf 91266847391766) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3473789))) (node (node (node (lf 43433863667727) (lf 981870486714081308) (lf 43433863667727) (lf 43433863667727)) (node (lf 135252682399910) (lf 8043564129339985739806) (lf 135252682399910) (lf 135252682399910)) (node (lf 5973401685) (lf 6125057699778824273932) (lf 5973401685) (lf 5973401685)) (node (lf 3227907) (lf 127554355527716) (lf 3227907) (lf 3227907))) (node (node (lf 50029859676187) (lf 927837191689322542) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 88519813005320) (lf 4228309039) (lf 4228309039)) (node (lf 14967038159) (lf 115458251046926) (lf 14967038159) (lf 14967038159)) (node (lf 3309863) (lf 134155988795496) (lf 3309863) (lf 3309863))) (node (node (lf 160531650773029) (lf 1117010366271782998) (lf 160531650773029) (lf 160531650773029)) (node (lf 99739700883462732043010058) (lf 15570313320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104127393965) (lf 901140) (lf 139104127393965) (lf 139104127393965)) (lf 3514795)) (node (node (lf 61026049777679) (lf 7822194189957278826520) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712335) (lf 9076491713382424199176) (lf 1712335) (lf 1712335)) (node (lf 66528440295513) (lf 1044946171204288534) (lf 66528440295513) (lf 66528440295513)) (lf 774708755769425936))))) (node (node (node (node (node (lf 1204363) (lf 819744752043212816) (lf 1204363) (lf 1204363)) (node (lf 104465417232550) (lf 6715425574329711493144) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027432081) (lf 7748371176069194350600) (lf 14027432081) (lf 14027432081)) (node (lf 136905775554793) (lf 1044950569250865174) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 113809185431691) (lf 774708756708950046) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825639465) (lf 6863008537417445982238) (lf 3825639465) (lf 3825639465)) (node (lf 12691900403601495457816) (lf 91268860657676) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3318163) (lf 137449960325156) (lf 3318163) (lf 3318163))) (node (node (lf 50029859659787) (lf 1080959575597277230) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325087) (lf 945844441561317384) (lf 12819325087) (lf 12819325087)) (node (lf 1826975) (lf 135249460641806) (lf 1826975) (lf 1826975)) (node (lf 3522857) (lf 137454792163436) (lf 3522857) (lf 3522857))) (node (node (lf 98967322140834) (lf 1117012562409111619) (lf 98967322140834) (lf 98967322140834)) (node (lf 129206509478091) (lf 1319022) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135039063399170220) (lf 945864778902454292) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3260771))) (node (node (node (lf 1006739467) (lf 702645109250031640) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 7895918118056491204636) (lf 11879702673) (lf 11879702673)) (node (lf 133605361344659) (lf 129751499767816) (lf 133605361344659) (lf 133605361344659)) (node (lf 1702428837122228314) (lf 9224110711864247484442) (lf 1702428837122228314) (lf 1702428837122228314))) (node (node (lf 82209907429036952849072140) (lf 1134996726899245086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9150418326558640242840) (lf 8043735266125826129950) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 67626072694859) (lf 891789699415851020) (lf 67626072694859) (lf 67626072694859)) (node (lf 3440913) (lf 108862791794726) (lf 3440913) (lf 3440913))) (node (node (lf 8043618172539877081226) (lf 1135006073083625524) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548465) (lf 1098966829294845966) (lf 1548465) (lf 1548465)) (node (lf 1990819) (lf 9224317870850037137422) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 9003056051943247773766) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 6862891436130552741904) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802504204) (lf 111059332350026) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 132506990739664) (lf 1108013059601661972) (lf 132506990739664) (lf 132506990739664)) (lf 3408241))) (node (node (node (lf 24740957888523) (lf 954852741401444376) (lf 24740957888523) (lf 24740957888523)) (node (lf 4094074901) (lf 8043591149838238384156) (lf 4094074901) (lf 4094074901)) (node (lf 16443416787) (lf 9224281838754483224584) (lf 16443416787) (lf 16443416787)) (node (lf 114852675792889672658419772) (lf 891797395997245466) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46731190542357) (lf 1116985077504344104) (lf 46731190542357) (lf 46731190542357)) (node (lf 137451705688218) (lf 7896017206044386557996) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003407790235) (lf 78072707710990) (lf 138003407790235) (lf 138003407790235)) (node (lf 3424537) (lf 1044926380397887526) (lf 3424537) (lf 3424537))) (node (node (lf 34636696870927) (lf 963872585778118714) (lf 34636696870927) (lf 34636696870927)) (node (lf 14362984647) (lf 10805428246) (lf 14362984647) (lf 14362984647)) (node (lf 7315742795) (lf 135247849242644) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 1098989367538335818) (lf 3260747) (lf 3260747))) (node (node (lf 101716168319113) (lf 9297933711458680799248) (lf 101716168319113) (lf 101716168319113)) (node (lf 43435743043599) (lf 74768267247624) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675405039931916340) (lf 945846087204503574) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3424633))) (node (node (node (lf 918828892453707914) (lf 783715955829489692) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655847) (lf 6420223629252828135454) (lf 3825655847) (lf 3825655847)) (node (lf 122609976631495) (lf 738667307118788620) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577716415) (lf 1125984577426145306) (lf 16577716415) (lf 16577716415))) (node (node (lf 13745439023113) (lf 1116987276527599660) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 7896134305132256542774) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 90169483231246) (lf 1826911) (lf 1826911)) (node (lf 3490079) (lf 134153975529546) (lf 3490079) (lf 3490079))) (node (node (lf 270365) (lf 1080977171206242382) (lf 270365) (lf 270365)) (node (lf 15638143113) (lf 891803996489564198) (lf 15638143113) (lf 15638143113)) (node (lf 13429788193594314408012) (lf 1098968476816801812) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3539285)) (node (node (lf 130304812884133) (lf 6862900447727854010392) (lf 130304812884133) (lf 130304812884133)) (node (lf 999913480378728590) (lf 1107960283042856968) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1684412239320891446) (lf 15570108438) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 100066497421366)))) (node (node (node (node (lf 1122313) (lf 918813493921603600) (lf 1122313) (lf 1122313)) (node (lf 104465350049934) (lf 8043618169236979400728) (lf 104465350049934) (lf 104465350049934)) (node (lf 1728595) (lf 9224110701968642834440) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 1126027458379579414) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 113811198828687) (lf 810737553727979550) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639529) (lf 7600896314765679738910) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 111060070252556) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 891802893555384356) (lf 3482023) (lf 3482023))) (node (node (lf 87421711769747) (lf 1135002771931029550) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564855) (lf 9395511308) (lf 1564855) (lf 1564855)) (node (lf 761937) (lf 8560181040999756775438) (lf 761937) (lf 761937)) (node (lf 3457327) (lf 135256305746036) (lf 3457327) (lf 3457327))) (node (node (lf 161631296618535) (lf 1135039058432458864) (lf 161631296618535) (lf 161631296618535)) (node (lf 120410416439435) (lf 16510099574) (lf 120410416439435) (lf 120410416439435)) (node (lf 1648379043718709326) (lf 945866977925742612) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 3211625))) (node (node (node (lf 5033287691) (lf 774708756306296856) (lf 5033287691) (lf 5033287691)) (node (lf 16174686381) (lf 9297870667660967264284) (lf 16174686381) (lf 16174686381)) (node (lf 1089990970819895442) (lf 137448081276936) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16980599019) (lf 108861986488346) (lf 16980599019) (lf 16980599019))) (node (node (lf 97316511015053) (lf 783718698635870248) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341787) (lf 9298140884738121613342) (lf 4228341787) (lf 4228341787)) (node (lf 104575551798932480008470554) (lf 8560235083095773691916) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3178773) (lf 129753513033766) (lf 3178773) (lf 3178773))) (node (node (lf 85835946946058649289785356) (lf 927841589735833654) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1450145) (lf 1318932) (lf 1450145) (lf 1450145)) (node (lf 1621361844068098088) (lf 9224434964440348983310) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3473729) (lf 1098987168515080262) (lf 3473729) (lf 3473729))) (node (node (lf 57727649128485) (lf 6346391609265000529936) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980237) (lf 7748263089678137262088) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 738675003700232214) (lf 16577896691) (lf 16577896691)) (lf 3506545))) (node (node (node (lf 42334217805837) (lf 981868287690825752) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661720085) (lf 7822257242551085383708) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587159) (lf 1044909887723470856) (lf 48934106587159) (lf 48934106587159)) (node (lf 139105067245805) (lf 8560199061995336056858) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1243039678521868309) (lf 810742501865848876) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094124061) (lf 9297969755648862617644) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967331803290) (lf 891790796242731022) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244315) (lf 111063962566726) (lf 3244315) (lf 3244315))) (node (node (lf 86441664369572614550798350) (lf 1116994970222878778) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630345) (lf 10805788698) (lf 1630345) (lf 1630345)) (node (lf 13355992209000642732106) (lf 10334978068) (lf 13355992209000642732106) (lf 13355992209000642732106)) (node (lf 3391821) (lf 9076843034835289964626) (lf 3391821) (lf 3391821))) (node (node (lf 8560081976655523119240) (lf 7600977371862391160848) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61029271330831) (lf 891787497707831304) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104933028053) (lf 1107975676205760534) (lf 139104933028053) (lf 139104933028053)) (lf 3187075))) (node (node (node (lf 43431850270731) (lf 837755297094647836) (lf 43431850270731) (lf 43431850270731)) (node (lf 7986405399) (lf 7895963155152276619294) (lf 7986405399) (lf 7986405399)) (node (lf 9076798002144061571270) (lf 909804095509020684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16510599358) (lf 7748380198661611896868) (lf 16510599358) (lf 16510599358))) (node (node (lf 84628054252200188107210760) (lf 810743601377476654) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091053) (lf 9150566947541339553850) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 7305658328797149446158) (lf 6376054863) (lf 6376054863)) (node (lf 3260709) (lf 129756465823826) (lf 3260709) (lf 3260709))) (node (node (lf 1319069) (lf 1135020364117164099) (lf 1319069) (lf 1319069)) (node (lf 43435877294091) (lf 13556596769) (lf 43435877294091) (lf 43435877294091)) (node (lf 139104396091627) (lf 1044926379994693652) (lf 139104396091627) (lf 139104396091627)) (lf 3391835)) (node (node (lf 1062952877965025444) (lf 7895918115857467949080) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5436465229) (lf 84671522357256) (lf 5436465229) (lf 5436465229)) (node (lf 16712130743) (lf 16509747222) (lf 16712130743) (lf 16712130743)) (lf 684626312694005776)))) (node (node (node (node (lf 145138219352073) (lf 981874338628845584) (lf 145138219352073) (lf 145138219352073)) (node (lf 3288703017) (lf 6198817663272125448220) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846519874) (lf 8560036922513145774088) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1121531563521933528) (lf 1126035154961088534) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 927837191354318991) (lf 927831144039825438) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639129) (lf 8855274911780210950174) (lf 12416639129) (lf 12416639129)) (node (lf 2040025) (lf 9396142092) (lf 2040025) (lf 2040025)) (node (lf 3211529) (lf 9224281854147646013476) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603019) (lf 918833290969448500) (lf 120407060603019) (lf 120407060603019)) (node (lf 516153) (lf 88520215658510) (lf 516153) (lf 516153)) (node (lf 1826977) (lf 7748542316153569624078) (lf 1826977) (lf 1826977)) (node (lf 3277107) (lf 8560199086184591867974) (lf 3277107) (lf 3277107))) (node (node (lf 819750800968704162) (lf 5756068777307456864272) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1053955576194228362) (lf 909835981346619425) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 62129856946281) (lf 1098989367538040852) (lf 62129856946281) (lf 62129856946281)) (lf 3457387))) (node (node (node (lf 13624254603) (lf 810731500307120152) (lf 13624254603) (lf 13624254603)) (node (lf 8855234388183685070992) (lf 6862963500321660567580) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51132995624981) (lf 891787500392595464) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105067163867) (lf 129752707727386) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 6493974569610265067656) (lf 918826693899681832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11585104751533025091610) (lf 8043618178033072422952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356819) (lf 1125976880844750860) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326229) (lf 137450094542886) (lf 3326229) (lf 3326229))) (node (node (lf 87971467575436) (lf 1080963977066709046) (lf 87971467575436) (lf 87971467575436)) (node (lf 680003) (lf 129753177489428) (lf 680003) (lf 680003)) (node (lf 16712081641) (lf 84664140349460) (lf 16712081641) (lf 16712081641)) (node (lf 3162439) (lf 945866979804856394) (lf 3162439) (lf 3162439))) (node (node (lf 97318121824421) (lf 7895918111459421437968) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323533) (lf 639585915353808904) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 909811792090447894) (lf 16577880275) (lf 16577880275)) (lf 3309941))) (node (node (node (lf 9887797121271134789642) (lf 1116976278525206552) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134702859460773) (lf 9150422815860589019164) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 1107960283043577864) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105000128748) (lf 8560235090792355086362) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 30238650343447) (lf 918828887084392492) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107765) (lf 7600977387255553949740) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 78072707727374) (lf 8389369947) (lf 8389369947)) (node (lf 3391773) (lf 13288456262) (lf 3391773) (lf 3391773))) (node (node (lf 122608365592731) (lf 963882481382768716) (lf 122608365592731) (lf 122608365592731)) (node (lf 14564253833) (lf 747687708901818404) (lf 14564253833) (lf 14564253833)) (node (lf 137454793089226) (lf 84669777526804) (lf 137454793089226) (lf 137454793089226)) (node (lf 3162451) (lf 9224471044914414518380) (lf 3162451) (lf 3162451))) (node (node (lf 1417261) (lf 6715317487938654404632) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1098953083653881864) (lf 114912858267791) (lf 114912858267791)) (node (lf 1135043461982863572) (lf 909818389160312854) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3391869))) (node (node (node (lf 25840603750411) (lf 954852741669879836) (lf 25840603750411) (lf 25840603750411)) (node (lf 104465954168998) (lf 7527046288075924013086) (lf 104465954168998) (lf 104465954168998)) (node (lf 1108007568621101254) (lf 84671790792716) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3162371) (lf 108862657576996) (lf 3162371) (lf 3162371))) (node (node (lf 972878685320454280) (lf 837765192699297838) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341815) (lf 10805583892) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 747675610851360782) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 137453047332946) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 58829174300683) (lf 14094180434) (lf 58829174300683) (lf 58829174300683)) (node (lf 139104396091597) (lf 14093533204) (lf 139104396091597) (lf 139104396091597)) (lf 3440993)) (node (node (lf 8707709976289488437388) (lf 7895963151853741735960) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448785) (lf 8707556831907562078216) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 1098987168514752534) (lf 2039929) (lf 2039929)) (lf 711647910458277904)))) (node (node (node (node (lf 11342585993) (lf 1116971880478695440) (lf 11342585993) (lf 11342585993)) (node (lf 7583703081) (lf 6715326497336932417564) (lf 7583703081) (lf 7583703081)) (node (lf 120410819158163) (lf 108860778528776) (lf 120410819158163) (lf 120410819158163)) (node (lf 1121530463204868280) (lf 7748371185964799000602) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 26939175854093) (lf 981871586225709086) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622837) (lf 7896125284738862252062) (lf 16711622837) (lf 16711622837)) (node (lf 51133398278219) (lf 7453376395475658784780) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293453) (lf 1044925280886259748) (lf 3293453) (lf 3293453))) (node (node (lf 8043492070650799079562) (lf 981883685752750132) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564857) (lf 9529729038) (lf 1564857) (lf 1564857)) (node (lf 122060287901856) (lf 9076707889463073259534) (lf 122060287901856) (lf 122060287901856)) (node (lf 3359035) (lf 9076707920249398837318) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 7895891089861657165840) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 108862456578118) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991998988336) (lf 1062964968028782612) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3211631))) (node (node (node (lf 909811796654784651) (lf 918823944382414872) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 20535787574) (lf 6862972507520915324956) (lf 20535787574) (lf 20535787574)) (node (lf 12544200349672429731860) (lf 8707773004689676255240) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2072701) (lf 137449289236506) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252833928) (lf 963862690173468712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451705696443) (lf 6862999537914772619308) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356763) (lf 891790796242714638) (lf 138003676356763) (lf 138003676356763)) (node (lf 3293463) (lf 9002902911963730853926) (lf 3293463) (lf 3293463))) (node (node (lf 1302559) (lf 918836583665786938) (lf 1302559) (lf 1302559)) (node (lf 179225630400578) (lf 1318934) (lf 179225630400578) (lf 179225630400578)) (node (lf 136355549880488) (lf 108856348950548) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293511) (lf 1062960570116702282) (lf 3293511) (lf 3293511))) (node (node (lf 128104984289447) (lf 6420241635954756255760) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535523139655) (lf 7305550239107557474312) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867061) (lf 747687700647411734) (lf 68727597867061) (lf 68727597867061)) (lf 3277175))) (node (node (node (lf 112711552966797) (lf 711654507528044572) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152768102564) (lf 8043735265026314502172) (lf 134152768102564) (lf 134152768102564)) (node (lf 103367511432038939215151126) (lf 6124958620587021942796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104597409980) (lf 9003056027753991962650) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1252030385236410391) (lf 963864889196724268) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12685107381) (lf 9298276000423524368428) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 8559982882616152113166) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 115462277578826) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627843104910) (lf 1117004865827602499) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1908953) (lf 1044925284308811812) (lf 1908953) (lf 1908953)) (node (lf 68727060930637) (lf 11006148628) (lf 68727060930637) (lf 68727060930637)) (lf 3293523)) (node (node (lf 97318390243469) (lf 8043483061248158040088) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439662223) (lf 747672307484508168) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135043461982617780) (lf 1107976775717404694) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3506557))) (node (node (node (lf 9961448981879765196810) (lf 1080953531236483100) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1515577) (lf 6715425577628246376478) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 90169349013516) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 129753378816036) (lf 3252619) (lf 3252619))) (node (node (lf 32437539397643) (lf 954858789453594670) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228309023) (lf 725164211529007112) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 127552879132686) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 135255500439656) (lf 3326247) (lf 3326247))) (node (node (lf 160532187643941) (lf 1117010363385823299) (lf 160532187643941) (lf 160532187643941)) (node (lf 99740291179273090748661770) (lf 15838576673) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063399416012) (lf 16375513108) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3539297)) (node (node (lf 11142328850567662002190) (lf 8043555118842196099096) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948559) (lf 9224065665972369047560) (lf 16174948559) (lf 16174948559)) (node (lf 66528440295481) (lf 1062960569982205974) (lf 66528440295481) (lf 66528440295481)) (lf 774698305241579536))))) (node (node (node (node (node (lf 1335435) (lf 837759150552727568) (lf 1335435) (lf 1335435)) (node (lf 96768768655502) (lf 7896017195049270280216) (lf 96768768655502) (lf 96768768655502)) (node (lf 1974481) (lf 738665113061720072) (lf 1974481) (lf 1974481)) (node (lf 136905775554777) (lf 115456103563286) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 96217938927759) (lf 774706001822973982) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639449) (lf 7600878300367170224158) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 7748380185467472363532) (lf 14564384981) (lf 14564384981)) (node (lf 3326211) (lf 7453376408669798318116) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 1116988376039227438) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564859) (lf 725157614727577612) (lf 1564859) (lf 1564859)) (node (lf 778333) (lf 137448483930126) (lf 778333) (lf 778333)) (node (lf 3391789) (lf 16375513198) (lf 3391789) (lf 3391789))) (node (node (lf 98967590576290) (lf 1135026963804553306) (lf 98967590576290) (lf 98967590576290)) (node (lf 129207314784459) (lf 16375513121) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929839) (lf 1044943972181000212) (lf 62129856929839) (lf 62129856929839)) (lf 3309923))) (node (node (node (lf 1812045835) (lf 734173610880778264) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 8043492070646436053020) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954121427) (lf 9127706632) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13946297033705294348346) (lf 91269800181786) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 82209907429036952849072136) (lf 774711505823563816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 8043744273325080887326) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 7748542315054057996300) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457297) (lf 111061815083046) (lf 3457297) (lf 3457297))) (node (node (lf 1286173) (lf 837769597188259894) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 1107974028549603342) (lf 1548449) (lf 1548449)) (node (lf 16242262178) (lf 8707908115977032499214) (lf 16242262178) (lf 16242262178)) (node (lf 3375425) (lf 9076843028238220197958) (lf 3375425) (lf 3375425))) (node (node (lf 26940786663433) (lf 7600761199080276983824) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432139) (lf 1062964971585765458) (lf 14027432139) (lf 14027432139)) (node (lf 132506990543024) (lf 1126027458379579412) (lf 132506990543024) (lf 132506990543024)) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 954846689523949592) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557072917) (lf 6863008536317934354460) (lf 3557072917) (lf 3557072917)) (node (lf 16443449557) (lf 8560235080896750436360) (lf 16443449557) (lf 16443449557)) (node (lf 114852675792889672658288700) (lf 9002902905366661087258) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46732801155093) (lf 1134999476013858856) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 8043591158634331406380) (lf 1548349) (lf 1548349)) (node (lf 1126021967331868874) (lf 1098956382188765198) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473689) (lf 1098969576329035814) (lf 3473689) (lf 3473689))) (node (node (lf 52228882915343) (lf 981886984287633466) (lf 52228882915343) (lf 52228882915343)) (node (lf 1712327) (lf 134151224066070) (lf 1712327) (lf 1712327)) (node (lf 8255299691) (lf 137447140933652) (lf 8255299691) (lf 8255299691)) (node (lf 3293515) (lf 9076897073632771997770) (lf 3293515) (lf 3293515))) (node (node (lf 128105521160357) (lf 7527055287578597376016) (lf 128105521160357) (lf 128105521160357)) (node (lf 52232104534031) (lf 738665108095533064) (lf 52232104534031) (lf 52232104534031)) (node (lf 1675407238955171892) (lf 1044925280483049494) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3449251))) (node (node (node (lf 918828892453732493) (lf 810737553593761820) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4228309031) (lf 6715371534432717832222) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068499) (lf 9395404812) (lf 135804653068499) (lf 135804653068499)) (node (lf 16779231454) (lf 9224470999834437779482) (lf 16779231454) (lf 16779231454))) (node (node (lf 48929945329673) (lf 1116987273641484332) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 8560027918612425900046) (lf 6376087639) (lf 6376087639)) (node (lf 3178789) (lf 135253487173706) (lf 3178789) (lf 3178789))) (node (node (lf 270361) (lf 1080977167783411779) (lf 270361) (lf 270361)) (node (lf 1044953874766020744) (lf 91270270533670) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 13429788193594314407980) (lf 1107975676205760532) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424599)) (node (node (lf 130303739076749) (lf 7526983234382605828120) (lf 130303739076749) (lf 130303739076749)) (node (lf 999913480378695822) (lf 1125974681820774408) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 205616661053494) (lf 15838576662) (lf 205616661053494) (lf 205616661053494)) (lf 102265520676922)))) (node (node (node (node (lf 22541666230281) (lf 927831143100301328) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450033) (lf 8855274908481676066840) (lf 1450033) (lf 1450033)) (node (lf 50033618231379) (lf 91268592222216) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775325369) (lf 129749754937366) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 783713206245908618) (lf 819744752982736926) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639513) (lf 7822257243650597011486) (lf 8120639513) (lf 8120639513)) (node (lf 1777877) (lf 115458116829196) (lf 1777877) (lf 1777877)) (node (lf 3514795) (lf 9002902910864219226148) (lf 3514795) (lf 3514795))) (node (node (lf 102815008792731) (lf 819754099167117364) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 10805673996) (lf 12819226783) (lf 12819226783)) (node (lf 106390194915959185433296928) (lf 891790798927478798) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506479) (lf 137455329034356) (lf 3506479) (lf 3506479))) (node (node (lf 161631833489447) (lf 1135039055815114819) (lf 161631833489447) (lf 161631833489447)) (node (lf 129207314768011) (lf 16778215457) (lf 129207314768011) (lf 129207314768011)) (node (lf 1648379043718709294) (lf 1044946171204288532) (lf 1648379043718709294) (lf 1648379043718709294)) (lf 3228009))) (node (node (node (lf 5033385995) (lf 783715955561054232) (lf 5033385995) (lf 5033385995)) (node (lf 11879653521) (lf 6862945485923151052828) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970954113170) (lf 7453376393276635529224) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16980599003) (lf 111061009776666) (lf 16980599003) (lf 16980599003))) (node (node (lf 114908697059469) (lf 810740302842593320) (lf 114908697059469) (lf 114908697059469)) (node (lf 8254906427) (lf 6641602578033813061672) (lf 8254906427) (lf 8254906427)) (node (lf 104576584825608357357961242) (lf 9224416948942327840780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195157) (lf 11140972582) (lf 3195157) (lf 3195157))) (node (node (lf 85837127663781805736280084) (lf 954863187500105782) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855787295642878112) (lf 108862456250388) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 197919610052648) (lf 1098956382189502478) (lf 197919610052648) (lf 197919610052648)) (node (lf 3506497) (lf 9076897071433748742214) (lf 3506497) (lf 3506497))) (node (node (lf 57727112224777) (lf 6715326490739862650896) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886871693) (lf 8707493781512778776584) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 747682203089190934) (lf 16846332147) (lf 16846332147)) (lf 3539313))) (node (node (node (lf 9887652997286160605194) (lf 1080953530968047640) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 64324987297813) (lf 7896044218846057807900) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232641470535) (lf 9076842994153359736840) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067245757) (lf 9002920919765170602010) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1243039680132481045) (lf 819749701120606252) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107771) (lf 7896026213243641315372) (lf 8389107771) (lf 8389107771)) (node (lf 1126020317460381850) (lf 909805195020648462) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277083) (lf 115462009143366) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550765582) (lf 1135009371618508858) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 15638077639) (lf 891801247240732698) (lf 15638077639) (lf 15638077639)) (node (lf 16846266603) (lf 891797393312530452) (lf 16846266603) (lf 16846266603)) (node (lf 3457357) (lf 1099005860212752488) (lf 3457357) (lf 3457357))) (node (node (lf 8560118005452542083208) (lf 7896125277042280857616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100948774286038799349235726) (lf 1044909887320129544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028021) (lf 1125990074983677974) (lf 139104933028021) (lf 139104933028021)) (lf 3219847))) (node (node (node (lf 25840603766799) (lf 918823944650850332) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633159703) (lf 8043537107742221467678) (lf 65424633159703) (lf 65424633159703)) (node (lf 999917878962176198) (lf 1044912086343401484) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1056893) (lf 8560036937906308562980) (lf 1056893) (lf 1056893))) (node (node (lf 84628054252200188107194376) (lf 810743594935025710) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091037) (lf 9298140900131284402234) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 7453232281387094294542) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 14093762642) (lf 3309861) (lf 3309861))) (node (node (lf 1319065) (lf 963886879429279828) (lf 1319065) (lf 1319065)) (node (lf 58829979623499) (lf 13557309514) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057873069) (lf 1125991174495322132) (lf 132507057873069) (lf 132507057873069)) (lf 3318163)) (node (node (lf 1062946280693858444) (lf 8043492068447412797464) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965263) (lf 7305604282303086018568) (lf 7583965263) (lf 7583965263)) (node (lf 16577880279) (lf 16778215446) (lf 16577880279) (lf 16577880279)) (lf 734172510832263184)))) (node (node (node (node (lf 145138219417609) (lf 1080953530431176720) (lf 145138219417609) (lf 145138219417609)) (node (lf 3288702993) (lf 6346391615862070296604) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 747672312316477448) (lf 120410953392339) (lf 120410953392339)) (node (lf 1121531563521933496) (lf 90170288537626) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 927837191354310794) (lf 927828389891956766) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622839) (lf 9150422816960100646942) (lf 16711622839) (lf 16711622839)) (node (lf 1777817) (lf 134149814779916) (lf 1777817) (lf 1777817)) (node (lf 3260681) (lf 9002956954059747770404) (lf 3260681) (lf 3260681))) (node (node (lf 120407194820755) (lf 927840490224205876) (lf 120407194820755) (lf 120407194820755)) (node (lf 516145) (lf 88520215674894) (lf 516145) (lf 516145)) (node (lf 1777873) (lf 8560199055398266290190) (lf 1777873) (lf 1777873)) (node (lf 3309875) (lf 8707773038774536716358) (lf 3309875) (lf 3309875))) (node (node (lf 95668787273890) (lf 5829855753602429288464) (lf 95668787273890) (lf 95668787273890)) (node (lf 1053962173263995018) (lf 909835987185123398) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 62129856913489) (lf 1107996566926999572) (lf 62129856913489) (lf 62129856913489)) (lf 3178861))) (node (node (node (lf 10403045515) (lf 819744752580083736) (lf 10403045515) (lf 10403045515)) (node (lf 3959873589) (lf 7600833263271384809500) (lf 3959873589) (lf 3959873589)) (node (lf 64327135158293) (lf 9002902895471056437256) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250203) (lf 10335666202) (lf 16846250203) (lf 16846250203))) (node (node (lf 7674566190327676371080) (lf 918826688061136936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001394393243) (lf 6641611587432091074604) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245066907) (lf 9224479999337111142412) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7748524314949199642662) (lf 3162391) (lf 3162391))) (node (node (lf 103364831715482) (lf 1116992774085738550) (lf 103364831715482) (lf 103364831715482)) (node (lf 1745101) (lf 134151224066068) (lf 1745101) (lf 1745101)) (node (lf 136905372803241) (lf 90162369576980) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 9076743951245441122378) (lf 3211591) (lf 3211591))) (node (node (lf 101716168335525) (lf 8043492064049366286352) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906480269) (lf 6051171642093026263048) (lf 15906480269) (lf 15906480269)) (node (lf 16846315731) (lf 1044919782924828694) (lf 16846315731) (lf 16846315731)) (lf 3342709))) (node (node (node (lf 95118293082253) (lf 1134996726496591896) (lf 95118293082253) (lf 95118293082253)) (node (lf 103366442524836) (lf 9297996768450533867548) (lf 103366442524836) (lf 103366442524836)) (node (lf 47834326425623) (lf 9224479997138087886856) (lf 47834326425623) (lf 47834326425623)) (node (lf 1139548161054703804) (lf 945840591525789722) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 47830836387863) (lf 927836092177694764) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094009373) (lf 9150539918246993887276) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 6051225688587089690638) (lf 6241869853) (lf 6241869853)) (node (lf 3440925) (lf 134153707094086) (lf 3440925) (lf 3440925))) (node (node (lf 855771900802187406) (lf 1080976071694614604) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15637995657) (lf 11006148641) (lf 15637995657) (lf 15637995657)) (node (lf 1941613) (lf 1098962979258581012) (lf 1941613) (lf 1941613)) (node (lf 3195219) (lf 9224480052113669275756) (lf 3195219) (lf 3195219))) (node (node (lf 59926403915789) (lf 6862891440528599253016) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439695047) (lf 1107960283042840584) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135043461982863540) (lf 945847186716147734) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3416479))) (node (node (node (lf 43432789794827) (lf 963859940924637212) (lf 43432789794827) (lf 43432789794827)) (node (lf 135252682408119) (lf 8043555122140730982430) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568553951430) (lf 7305604284502109274124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 111061680865316) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 918829992434565166) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 137449759055994) (lf 4228341807) (lf 4228341807)) (node (lf 1827035) (lf 108861181181966) (lf 1827035) (lf 1827035)) (node (lf 3227943) (lf 129757942218856) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 981902377450422358) (lf 1351717) (lf 1351717)) (node (lf 58829979607051) (lf 15570108449) (lf 58829979607051) (lf 58829979607051)) (node (lf 139104396091565) (lf 15570108436) (lf 139104396091565) (lf 139104396091565)) (lf 3473761)) (node (node (lf 1433647) (lf 6641602569237720039448) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 693629116787933192) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 1126008766681628694) (lf 66528440393833) (lf 66528440393833)) (lf 756694357259911184)))) (node (node (node (node (lf 11342651529) (lf 1134996725959720976) (lf 11342651529) (lf 11342651529)) (node (lf 7583703057) (lf 6862900449926877265948) (lf 7583703057) (lf 7583703057)) (node (lf 133604958691475) (lf 111059801817096) (lf 133604958691475) (lf 133604958691475)) (node (lf 2056315) (lf 8560027925209495666714) (lf 2056315) (lf 2056315))) (node (node (lf 26939175837705) (lf 1080953531370700830) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416524441) (lf 8043699237328807100446) (lf 12416524441) (lf 12416524441)) (node (lf 51133398212635) (lf 7748524300655548481548) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 9076843009546522525732) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539944263826) (lf 1080962877555081268) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564849) (lf 10805690382) (lf 1564849) (lf 1564849)) (node (lf 23757406274) (lf 9224281842053018107918) (lf 23757406274) (lf 23757406274)) (node (lf 3391803) (lf 9224281872839343685702) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 8043465042451602014224) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625468941) (lf 945866983227408458) (lf 59929625468941) (lf 59929625468941)) (node (lf 111225898279995991730552880) (lf 115456103563284) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244399))) (node (node (node (lf 1155085) (lf 918817891968114712) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 12544308438262711230484) (lf 909801898902110216) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727732084845) (lf 7453376403172240179226) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161240211) (lf 981877088682983464) (lf 14161240211) (lf 14161240211)) (node (lf 1126004373065261210) (lf 7527082324569524437036) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003407855819) (lf 909805195020632078) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326231) (lf 9076689888258703278118) (lf 3326231) (lf 3326231))) (node (node (lf 17044242358287) (lf 927843788759089210) (lf 17044242358287) (lf 17044242358287)) (node (lf 179226167271490) (lf 1056790) (lf 179226167271490) (lf 179226167271490)) (node (lf 1925227) (lf 111055640641556) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 9003074068540780544074) (lf 3342663) (lf 3342663))) (node (node (lf 128105521160359) (lf 6641602564839673528336) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028331806795) (lf 7748272096877392019464) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528305913909) (lf 11006148630) (lf 66528305913909) (lf 66528305913909)) (lf 3309943))) (node (node (node (lf 774704907479523466) (lf 756694358065217564) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134153036538020) (lf 8855419025868775440412) (lf 134153036538020) (lf 134153036538020)) (node (lf 119311441748167) (lf 78074720927756) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846348511) (lf 9076843004048964386842) (lf 16846348511) (lf 16846348511))) (node (node (lf 1252047977422454807) (lf 981879282807103532) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107373) (lf 7896026217641687826484) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 8707556835206096961550) (lf 8389369933) (lf 8389369933)) (node (lf 3359007) (lf 127556905664586) (lf 3359007) (lf 3359007))) (node (node (lf 999903581619609742) (lf 1135019267223158860) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1777801) (lf 1107975679092113444) (lf 1777801) (lf 1777801)) (node (lf 68727060930605) (lf 891802890870751252) (lf 68727060930605) (lf 68727060930605)) (lf 3342675)) (node (node (lf 130304007577765) (lf 6198817661073102192664) (lf 130304007577765) (lf 130304007577765)) (node (lf 999913480378728646) (lf 9126985736) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2023543) (lf 13288128534) (lf 2023543) (lf 2023543)) (lf 3539325))) (node (node (node (lf 9961593097067841052682) (lf 1080949679992627228) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 3825655849) (lf 6862999530218191224862) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 8560027917512914272268) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 11006754852) (lf 3260675) (lf 3260675))) (node (node (lf 50029725442059) (lf 963865988708352046) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228243487) (lf 9127075848) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 129751902421006) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 15838593132) (lf 3424553) (lf 3424553))) (node (node (lf 160532187676709) (lf 1135024764781297750) (lf 160532187676709) (lf 160532187676709)) (node (lf 99740291233316286277107722) (lf 15839010924) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135039063399415980) (lf 16509747220) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162467)) (node (node (lf 97318524477583) (lf 8855211858086892765208) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448465) (lf 6125057697579801018376) (lf 14027448465) (lf 14027448465)) (node (lf 113643749955258445950812216) (lf 1098989367538040854) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 783715955024183312))))))
set_option maxRecDepth 524288 in
private def p31538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5360b1814c814f05a4053434186620d020a7c163029d3eae2a38faaa0c313fc830505f82e24192821c17120bd40e60b79042a01705a481c4f958ce6402a0e4c299039102f60b880bc816f05c405b40b582e202d205dc171017502e60b880b8826b05b409a413982da04e20afc16b02bd056e0b5815a81e305bc07840f382de03ca0cbc175032d06660ba8198833705d40cd419582ea06520c1c1730305061e0b9818682b305ac0ac415d82d605723bcc2eb0ef11bfe3e386fe8e630c642878f950e611c9e3938318a1130c643998730a10f00c40558062a10b02ac04850838a96150c7704fab8a823c121f4c33108aa3eaa1f1c1fb1d4908361f4851307c5081e103831f04191bf619886fca1033d7c3744fab894a3eaa83fc3cb1f5941f67af8712867b3d9419e507b88b60d0233dc02b0cf541e62fb85e4a0ef13041cc507586620d04839c5e50e761ef63d087bc8fa31e843e847378f9e1cdc838c331067940160bf86e78a3e4014373506f8a823e1a836c79f0e713ede1988fb703213eee1988fbb03211e7e3dd879e8e1f07f4372877b0e1d41ae1988f668f0b1e1420a49c78dea063a3cec7cf0f391e263c4851e8d43271c4e6807b136519ee09f8083000619ec350506982ca031414580eea0cf172c2935065845602e2831c4010a39167e339859ea0c305bc0af505f881202e282ec5d30cb104ee0b6813aa0b708ac0f8505985b6192282bc6df0d8141562d98fd2a0a7144c1dc5051891213ec827c3fb0a39413623f80d701d5412e0b4804909c204ca824c16505ae011c099504780ba0bac7f846a7851e120c28786a701d5411601a8392a087123407946fd8dfa063a820c28d036540fe1d6803500c140f606284dd203940ee3d686a98ef61aa281cc21f07ee0292809c033202540de3ee86db8ef61b6a81ac5ad0a4d40ce19b85d4a0633f042d0502f8222024236ac16501de1b5409747018f561c0280ec167203940b6019800a8e570c64076872b0d8b1f1c362502b8e560c62814c16701de02a4813c6c50f8e1a927e8c16501f613ac7e88130a04b1f24364c77b0d91408e01c800aa0430b6c099501f8a1e1a9e36287c70ee91a3634686a68dbf1f8436f501d81de1b54099501b8bce406638987b98f9e1ee280bc1b9030940567cc82388d5714842ea418582e60612348c6910d553d867b0851e9faf05947eb477f8efe147a36ac6d50fae1b0a3d4c68d0f51404e05f800aa02305dc13047058d221c12807c18103d9403601d800aa017087c1fb85a08fab1f5c3ea50098b62149a365c6910d95401e3ed868d0e9e0e92802c7cd0efd400e199802d06f93ed615e81248eb7105433fc0030eb61e8433f46938f9a1a4a37ec6fd1f6a0cfa800c0bf006e002a7ffc24f02fd3ff6280851c839308a40c081c894773ff416782cb14753ff651a82d914ad3fee18c86010d161caa7fccfd102653fde173813782da04da7fac2e702da044c09b4feb9fd613227acc329063a3d627f9c5af0a4d3fc611081f08243123c224411f8242001408f4fe787f613d47f3851d07063fbe24783389fdb101c2d547298e520c622c8c5950b213f9e1fd8fe70a393fae214842b0b6e13327f4c17302ea07227f3c34907c13f96019805e9fc711f47e84f958d221df23e2c19304e91ae67ca86b88d171a2c3e24fd18a1e1b543eb8772825b3f4409647078fae1c1a3bcc16d00ba04e23b0c7d70ec11a3e34787790a1d076e16c81da9fc314441f041db89be158c0ed83a50e161d463bd87509d331f3c35c4e959d32129c74a4fdf892a186a3acc7590d9b1eec3664fdd8a9e160a7edc53b0c393f662a785809faf04cc12886d70e371f1c38d4fd58b66149a0abc16b02ad3f4e2a785269fa31b6c18c868f0e5d277e0b5816f13bd3f3e5b1832e9f4f3e9c35c4fcd8a8a35e207ac16f092e03d27e5c16f01e93f260b5830502ad1bde37b8fc78f761a8238ec7e10e393f163eb86d49f8719cc2cf8fc186321ea43d5872c8acf19bc33985668ebb143c3b587e10ee11d4e3f087528d0b1d742e386850f691e5e3e687969f7f1bd40c647818f02147a7dec6f90d771e8435d4fbb8e2a0cf239ec76f0e793ee67c186f28d131a2437e4fb78dfa0d047dac6890e7d19e633c83310e6e0d027d9c3351f551a7e3e7869e9f630cc47b247158e7a1dbc37d46818e2a1a047d7c67f00053eb619a84551f570d0420a8fa98e6e3e9e3e787568ceb19d400146f18d121bc27d2c3ad0671104e19a84129edb000c7b6817e8d5b1f34356410b804e04a40854fa384d611547cd4fa18ede1d723c2c7850a3d3e7e28f84130f0b1e147cec7a10eb51bd628f86f50f9e1e027cdc335082a08f47ccc75d0ede1c5a7cbc1fb03213e563e787129ef3147c7bc823c9f2704a40684f919eb61c4a7c7c2391f1b1c4c7c5c6790dea063a7c4c26b04793e1e3c2851e9f0b1c447c1c7cd0dcd3e067bf8f790a3d3dfe124823a9efb092c7bdc51f04763de63c28f778f421c5233dc7bb0cf53dd6055803101251d1e7ae83808e871dbc3a3467d86fe1d0c33e8f738cf6000a7aecf5d0e853dc67af87409ec73d8c37a4f6f8a3e1e1c341c6850d06000a7b6c6e70f9a19d27b5c12900a93da6018800a9ecf0d047b2c7371ec719e433bc67700053d863c08f5f8f9e1cda7aec67d0f071e0c28f4f5b8f9e1bd27acc1750405) (ReplayFast.packedGroup 6 0x140c04751bb87fa089c2d451b9880616a28dbc4070b4946d627f8158a367038c1a091b18d7e1cfa8d7c48709f614728d6c4bf072d46ae2a584ab070146a61998746a27709a489d51a7806202ac8438061234b0bac09b51a38072154c1cb51a18916186a8cfc487082e11c27edc2a11fb5467638381d8a06f138c0268563026240dc3244289851216f42ff519b89fa0c342f88668a2630eac898519985da15ec32d519789320a8c7e55159835214c48ac818ea32b126407951939fe61972162c4bf0b6e0e5c002842c85870194030822b017506fe0df82710331097e161831b0589097612f832304b9464601d82baa31f2bbc556518d81f6295a8c5c0250d0546261dd9070a21f14bc8878568a30f06740c25185918e23042af88a695cf1e043bb90cc94b7296c54f80f915cd460e20e833894ef02fc261811c94e7285c53b810114e5460620b84c8a2ff15148bec3331edd45ee098900b0d1a1b628bcc19d0a6145de3bb87b90a6242b42f24ab389562b82533c1270d5a03424f9ca671566035c4f9517584d208e28b9c13700c12bbe57780f914c5454e015915281031a7c0405171805e0e027aecf5d06f145be3458768a2db3e1c8b5cf77047145a62ca88e2a2cf00e404b478588b21e128b2cf8302fd458e01d84c1072d44e601a83ad0729400e1e2913920051f5e13687d68f2f1e5c2b55161834a06328afc1b903054576127817ca2b705d4293513fa27e08ea7dccfb9031945663448792a2af0ccc33e50f9833a43e28aad0a50681454e09f8082a2a31cf4838514f8dde05ea314c7d10c5145360fd818ca29700ac341514982e6149a8a3c7d50e5d45162528414a28712943c2511b866a446a8a0c2691ef1014e01280529ff300947fc513f9f32104a89ec17b1f173e2c374513b9ec6063a89cc7370e8144de0dc8196a26b153c3e251338aa200d41d78394a26315441ca512f85d607c2896c2070412088c0cc512b803e0a7c7e551298b2a1e5c2b451278b6e130c05f842ca24b025c0489123844a02f2890cfa10829447e22a8340a0fb41f411c511d8a020f7a5a0cb41065d446e22c90a2a2331164208511784c6066288ac26b031d444e137818ea223130c05f90d6a21f0754857510d864a0ca412d510b845207c2884c26d0479441e1728221065d44162fb8530a20716bc2e9863aa20309ac11c50ff880616aa87ec49301e543ee11685a6a1f308fc0c250d184d61d760c7819d21a20612257c75d095d43de09e80e28c83190426a8730a1eb115419f50f389fe11c2878c1bb032d43be82687b2a1db112c1a241c7838e43ae1298184a0bf101482f509f88b2427a874c39b0671439e218842ca1cb13f433650e3878a41c213dc42708960cfa13cc27b063a09e2870c1a9031d437e24d844b21ad43762448474a1b712d428e47978f2e1dfa86cc4450671435e2db842ea1ab0a9c08f50d38e7a0d02868c23f0471433e1fe85a6a19b165429741bd837a065a865c11d02da1472864c4370821431e13690b0a18b10c420950c385921cc2860c28f0e6142fe0d1817aa17b0f0c1a050bb9d32038a372c6e506311c8e3728722a1730e6c85bc431067142d62458618a167126c20a471f8e3e1ca2858c249047142be0ce8182a15b098c0ce8198a15717dc2e247cd8f9a147a7b8c3c506fa3dc41a050a9867210c4853c33f214b3ea420850a381ca428607086bb1f5d427e1369020a13b1a0c38b8238a12b0a4c13b42b7856e425284dc253036e061284cc239018e104284bc24b0471425615c832ea127126c08f50918c56149a847c2ef02751f0e3e187d50c8d42360da819680a7026c029508b878a41aa83bc23f047541a62189065847e17626e0c45508b2370282cc1af02f5413622583bb068940f67d086ee9faf091c7eb5021886e092c80ad01508213fe604d8f730d36014a7ebc2391fa33e140bf47e1833a07dc0cb47d78f021ee42f247cf85be07c23e6cfa108211f1e7b8837c8f8b05cc7f946b984721ae407047bb8e321d223d9c4a708291ec63d487708f5705947fc412d82ca04b2353c1670d4d1e861698fd68f33135c7e84795890240f23c6c03b20ed1e2e24090688ef7059c826476f8cde4162399c16520411c9614987c48c0719c430146018ce21802098c165026104be0b2812e8267059409940a382d2028a2ffc6710bfd19163378644867f0cc419f40a982d202a2052c1690149168633985a081df059c07740eb82ce03aa074c16701d103b60b380ec8c8f19bc323464b8cde192a321c66f0c851926337864886fb0ccc1be437f86660dfa1bdc33306f50de6199837887030ccc1c0459d8ce6167236ec7330db91b963bd86e480071c9400147198e4a1c6235fc7250d7d1ad639286b48da31dbc36846bd8ede1af2359c76f0d651a763b7869c8d331dbc34c454d8f5615323a7c7ab0e9d1c363d5870c8e131eac38447678f8e1d9a3b1c7c70ec51db63eb876c8e9b1f5c3a6471f8fae1c7a3b5c7e10ed51e1e3d087b28d9f1e8436746b18f421ac23bec7bb0f311a6e3dd869a890b1f3c24247778f9e1e3234ac7cf0d291dd63e687b08ee71f343c5454d8f2a153228fc7870a3d143e3be850e8ee31ddc28747698eea143a397c7730a1d1cb63b8850e890b1da424243198e5e0c62343c72d0631000e343800288230cd42084415866a10520a5c1630295)) (q (ReplayFast.packedGroup 6 0x94407c8a6302d60b34949851902c242243ef864515061d945558fdb0b72173c945864715591d9612880f902d61914541928902c2298c16691d7155242243b287df064e4a5432e85b90ba62a9426e92988c8b058412880f914c60b3481586c52512030c32280eea533031421f529584a20b3407c929302d605b4193832d25162ab43b786470b7a157c541900f14e5475e28d832d0a7216aa824c0ef15eb04a40544a6382d619cc3388aa90a6e2aaa322c16b04a203e428d832d0c8a19cc43dc5a715511916128816b01f222749448171136e03f4001875f01860b340b0816d211240ac18c87650d8a1b6c075904b14b6191438dc33715491916825817102d6146c26e9049026600fc7fc83b9162a00e4921843d165e115c20a4251a5120cac0b8816b02c205b4193832d144e26ac17c864514c619742dc887b0b9e17345228a5d05920a1c063848115ea48d4518853714be087c81586c50e3603bc128800d02ee475a91ac00f043648d40774a61807e02a243dc16d065a146c3228a6325122984147848310f616ac52f8a39970a2de42ca8b7e90f705b45308671064e19742dc816b144e0be40b889ab02c2146c19685290c06169c3e58a5f043e422416582c914722914807853c8ecf1454190862d206a19b2322c16b02da289c17c817113564a2428d82cf0ece29843228529252a120c147866f02da0cac0b0832721121f2c30185b90b7a096c5224645851e19bc0b681711356058428d832d0b56297c10f908906321aa436487df02da4a4c0b5887b0c8a19242dd84df14ba48be19b8a5a90f705b4196851b0b56297c3ef817113560fdc241828f0cde21ec0b58a27252605842ae855914b648bc323850f0b7616f40a381430f12402c07586b51f2548be0b684db245d4a5e28d832d0b4d4a5610b821f147243ec52f522f866e29723b3c515064219b40b5816d144e4a242f6922f149111763b4876708b929560b5816d152e03ec52a518d82d605b48c649d782d605b40b789d701f62792949c61f25231454190866aa51f402c09480eaa51b298407c8aaaa51703e42718aaca51305ac0b6816f13de03e44ee516f8ce20a3c241916f0c0114de28d832d0a6e16aa943c68d0d0d1b9606a82810dca053a8c6d18d15314a161d69139072e48547f3528388aa43223e3c3c306720e6c3e390bca503123c28e527f8536124c7e5527d89fe056a93dc05d027549e614e85d10c3949de11580bca4eb00ac0015273888e1472938c3ab072d498e2a4802d24c549be1fd83448ab73ffc127851f0ab6171a936c2e504ad49ae176822103d549a61cb83f90731499e2a785af0c9a18ea830d061091a0c740795265820208ea931c33307921d1a930c1ef11a5497e2828668a4bb02fc3c684c124b7148421752598a42175414e85daa4af0eb41c951af87f216dc86b91af0859493e2348344a49b15043bf523f8d621bb2894d13109ea0e5a7cfc3351f3d1c8e17c82b50e460532000c49b247e49349279237004605b40b8805f03aa01841db839b02d600045b78b7f167a151404883bb06f21d147ce841508ae2dac1a58b7922522e12927d241249b48fc24d924f0776493492b843108261cdc3ab46798cf21d5a92bd24f07060ce292ac1d702f54936926924b004649145b552538a8244a24f4c16b02de27a406c8aa0a4a3025458f524fa49a008c0b8816b0122492e9258b0ea49b05c40b6903ea497009458f524988ae09a4810524782e205ac048524582e205ac921c3d9012148fe91f817102da2dd42608b4d004e40fc587524196de00b458f4f7b848e3dea91fc16b02da0c9c190802324762dd4509c0bf14ee284a91ec247047548ee5b7802f169948e630285d6a46f2c3c0148b6e9ebb00042a58f5c8f2f18fc3cb52358d8a40aa919c2db0c8d48c60078b00a45f035459e522d85ee0c62915c6810479022e1ff808aa4130a64904522983ce061a8c0c4f3230107ce254841483df07bc19281f2a44f0a440c2522580421224204851ca04f087c1fb859e88ef0a3c24180ed204e029a239c4770a2211ca911c48908d9488603782ff029d487e14982230326074290ec50502bd486e2548412a43307940ef832e83bb07740f1832e8be30c3427e85f10cd9485e1ea83dd23914176174905c8b970eac2a88339229215f42c08349068e172c0f2851d0cb20f5c3198390a42b00e41ec8394a427089c8f052118aa63f52907c039012548363498014a417115c208520985220662903c4090175481609b805ea40743c41b3520183320c241489106a3ff0a540cc51fd8626055a045c225011602e28fdc4f70c7219a28eec31123b947e6280830d0cd1413e19c8397091e13d482751f7868a473e27991cea3eb101405e45698b2a15a28f9c63f0b8d47c62528412a3df061c14c8182a3db06e48f451eb892a18728f4c18305ca06128f3c2e9030d47960ce8194a3c70c948f0c4070b511c263848720a3bf140433551dd8a0219b28edc0e5002d476624b912aa3af14ec0e951d589ea13ec21751d389ee19a28e8c4bf21ad473e2449062a39b0f241c051cb8276047a8e4c3490a39471e1fd83e4a38b08a416f832ea38705c40b791c296932d240948b28a38706e401051c188ae3eca509c2bd023527b60b8816b02de284c4ce807113d946fe2bf91bd85d21962106d1bb07fa16a41ef820d0466) (ReplayFast.packedGroup 6 0x3fc52680f9113603ac28a851b06420f3455183e50aa219ac33685b30bfe18ea095c161149a0b343948a4f21121f7c343868d02e205ac07f80f9136e03ac2ab851502da0c8409580a50a0e011c0248a7314b615ec3cb864914af187c3354a4f82e205ac07f8a4d01f226dc16680eb0aae05b41fa83f714b61f0c2bc8a73008e4672095c6870e621a3409580a4949b251c523c0eb0a2a0c8433590550cd929165318764945b16dc2934a29843e0fdc81847b187ee1ec47ca4a1d87ea0124397874d0745283629a8a52939703ac43dd26725211f7629a8a288f8705ac0b68a5f01f22aa23b2c0ff0eca2bb23cbc0ff02d605b48c7478b9f261ab433a476781f229123b2c16b02da4a32399c0ff02d605b45718a8501f6291a342c2490d0a1042381c7750b8d1a2e01a83968c8b17dc8bb464188aa42a22ffc54f212117be1dd91a88b1f16d4234842e8ab3120c86045378aa200d41d783968947181429e44778f3a163a144cf5d22ad0a1e2a1879682930a3c2418ffa81ff05ac0b6811f169903ae0b5816d023e2d3423b816d01d603fc083816b02020a1c50d83270cba28b416784d5029205c44d0929714520fdc10f867302de2744949851502c2146c19683210cda19ac25085b30c761cbc3b885530faa1a34324855d0abe288453983b903da00fc0c080a9001e2852143c0ff02d603ac083810102da0c9c32e8a2d059e13540a4817113424a5c51483f7043e19cc0b789d10a2a058419082870cda177c25087690e621a2c17a8289143a298c51544a182da05ac0b784a113a111de0a4816d01d603fc083817102d604044d0929714520fdc339816f13a24a4c0b085b908ee28b426a82cf0c8e1f7434784a188fe120c5128af5145511de07580ff020e04040b6816b064e196c2d7885b03eb18b4293414981d603fc083816d02d6040442d85150642139c25184a109d2289423b8a2281ff05c40b5851b065a05244d880ff07ee169c54a40ff81d6275c0fa8a5509060a3c320816b02da052450f80ff09ae224c949851502c20c9c28d832d064214dc34787c90fba169c3368a950bbe17fc2dc865d231a1dbc2ac8f6e8b9f1b2c34890488a6f03ac0b5814909ce128c25084e915222a340b588910a2a0c8423bc66d0cd617bc23b85530a4d11de28a851b07be11a45cf41f58c8205ac0a480eb08ee173c0fa84e70a6d19060b5814911224a4c193866f15ee1d9454c45cf82d6052407589d708fe14de57a8a9088ef05ac0b889b10a360cb41fb847683eb03ac0b5816d0292287c26b81610a360cb4347872f0fba1c0c7e2876103ea11de54a85350b5507d6075816b02da052450f84d702e226c44eb92930a320cac193821f08ee16e432e861d231a14a43b7855d0abe2a2c53981f5066e2a3a0fac16b02e226c40b68a1f064e0cb406285c10e6629fc01f81f502ee0604534800f051606ca23bc16b02da287c1939233153219742e69299151d0c5e26984d114960cdc52642518f92180a0a4c16d01d603ec28d832d0292169c5294149829203ac07d851502da0c84336866b0bbe0c5c52a847709aa295c316825088ef03ac4eb8483051e05c40b680fb134a0fdc10f8673029213ac0b08327065a45bc398868f0a561f2451785ff0b7219748c68a3b05aa403c52143178a2a0c84336817102da03ec4d283f7043e19cc27589d706560584193832d14c62bd45238a4f01aa0a045a1847f168a16545a086050cba2d1c320918c84a305b4435832709aa134452b8a4d20ce19720a4c17102da03ac07d89a513ae0c5c0a2814105fe0bf451e8a47252e298c5298a5507ee11dc007887b145d03ae128851b065a03ac2d38aea82871f0c30140eb82de094450680eb15da14dc0b68a5102e2272c0b58a9302c20c9c0a18aef0cb619744a387668287087c241828f05b6173c0a4814702860c6435486c9251d173e16d84e307ee087c241828f0e62143c0a281410d22402c09486a681d714dc128816f141a03ac14090108a6f09444a3816b15264a4c0b683270cde2bdc577862d232503ae12890290b9e19140b78a0d02da29440b889cb02d62a4c949851906560584193832d06321ca481586a90d921f5437f80eb156a003c3c58ae91556197430e8aef0a5214d4271876f03662bac0bb83f70abe02a4569803f03e903ae12890290b9e19140b889cb252614dc07583f715d540a60b58a9305fa40465318ae28b9f05b41288a5102d62a4c19382d305b62b842e78aee81d705bc506816d14a205ac549851902c20c6439486c90faa3f6c5558ae909ba12040628731028603aa555c5b90b9a2bbc27186468c8b05c44e5821b043e2ad429b8aea84a305ac944825101f2191423f8483154e2aac57ac51506421c062f5866c8d4b05ac17a8a63151119160b5825101f205c44db82cd25120cac0b083270c8a29bc007821b05164a5c554867307ee2a9417a8a8914c62aac2958701205202a406186a515061a2c37f8603208216e480847018516086c007816b02da0c9c196803f008e04a453980ef03ea1b1c0bb870120812a96145821b001e0c6491a86a915e919160b5825101f24a243228281051e2a245318aaa8b9f173c32e4a638a2a0c842f6866c8c8b094407c816b0c8a0bdc17a8a7b151221ee0c9832d064208123b2c7670cb9191612880f902e205ac4db851b065a191410f887a8c8b))) (q (q (ReplayFast.packedGroup 6 0x754032477182d228722acc1670ab11b960b386e48edf15243e34765866a1f32051c48101450ac60b382b08293059c0a44761805a422a3a8c54115cd1cce01990ca8e5700d49424729868e4722392d04f07291c6e0168f708d4f19c435340eb842603aa385c33100051c1e14992268d530eac89446a582e64982348c2d9206d19ee198907a80cf120c03341cf8aa249c20e6c1cf065207322ffc039248517a601a92568b9f13cc8cf45a18aa646b22cfc02f23550b162a982c48af3138c3b7457386121c922b7c30b24f91436175927a89cf124493c44db80724912268c31324bd0f36189921c878f12547ed43a3854646521b7c30723f50c5e87a831588aa4292140c3ff01710986176865a849b09241238cc682c30c7c1948274828f10dc7cf412b88b60cfa07fc1e7030503ae2c4859e81d313dc3354067851e180202ac515064203ac02a866b0cda153c1e6405582d605b407f806700aa041c08080eb10b60a02054c5491edd028e06280ef087e1d84361405580aa03fc03389d7051e120c33880eb02e205840b680a309d603ec4d280a914a6087c1fb8147146a04ac07484d509a646342bd8a4a825705b403380ff014603ec0a38a3502e226940548a5307ee21b4275810500aa275c241867101d6155c0b0812b231a15ec52584d30ee21d3c1d0836f1edd04ae03380ff014603ec0b689d702e226940078a2f001a051c51a80a914a60fdc10f84eb00aa0a3c241867101d6155c1958161065a13543d8850f025614a484481d305aa0604521414781fe019c0a380a301f605b418b414782e205b403380ff014603ec4d280a914a60fdc10f84eb00aa275c14784830ce20584347812b06320b440b6806701fe03ec4368105028b1a0c0a0c717047504ae02a80ff00ce275c241817102da028c07d89a50152294c1fb867109d60584287869101d6155c3d88529051e04ac517821f028a0bfc17e80a7147a1ccc006921e8153019c07f80a301f605b40548315145d02a607580ff00ce01544eb828f090619c428a832114ae03ec0b68171134a05844eb84eb028e04ac1fa8a4b0aea46342bc8a3b001e086c2ab80a90c9205043ec86c501d9051e0b684d509a646342ba8a4a8257003c10d80e9828e143c34880a6815305c40b689a50aae058428683f5149615e42ba8a3b231a42243ef8648814705ac4488a4680ab019c07f851902d6015407d8101152e0f1c03380ff00aa03ec0b5810101d629a443d80ff00ce0154080816f02d603ec4f281711362003c10d8a97112203ac2ab8519065605b430c861d01d2028c0548047009229cc54585730255028e0b5817113620cac28c861d01d214a410d86a90f5a168405140e987ee028e29a8a9480ab019c07f80eb0aae1464195817102da028c4e5861d09b601544eb89a501d209341fb8a0c849b05c40b689a5145e003c10d83a3014d03a60b8816d134a28bc007821b051605ac50f832b0a321874294855702c20c9c09f81450a6a294c3398f9514521eb43d786c90e0a03a40d98177049a098452143a382e205b44d28a2f04360cac28c861d0a521aa43d685a114190156195851900ce272c30e852901fe05ac0b681070746285402a87dc894306240b5816d065a0c8403481fb0416286202ac16b02de05b407f8067020e27440b889a1001e086c145885d021203ac2ab81610ce60fdc7ca87ad0f5e1aa438280a903663ebc7b986b10d361284364828b0d1e03bc26984d11f2605e402a44db81fe019c0518519078f272c7ed43a380ce05ac0b684e715ea2892051c16b02da29540838a2a80cf019c05180ff02da29440b889ab043e0e8c3e14147827e051c80f80ec874705b40b889ab043628c418ac51b065a297a158c483051e1caa051c16d00ce028c43c80eb050317fc94840a382da019c3cb80a309b629740b580ff09be48ba051c7972526028a095c5e90a4d028e0b6806714a20b3c337816b144e0be40b789dd01d6155c0b086490fbe4224140828f148a2922033c0ff01d6155c0b8816b149a4a2407c89b7113a15bc38d812b062a0ac417b86a50eca120c033879725161dbc3ec87db0fbe1b1434683a301de173c076812907e219ec05143a381fe293407c816b02e226dc944856f0e3604ac07585570562019c94587970ede1f6c3d482f714f60bd4544800d001e29bc90f85290a723e543e1406781fe293494480f90ade1c6c09586a50eca120c0b5816d05ee29ec17a8a8902e226dc16680eb0aae14540b0851b00ce1f0c1fb870714e615ec54f804909c21c2c3d686a90ea21a3c05283a3078e01a41b483e515451c2e0b8816b136e0fdc19683210b4214ac537819304091c1e1fb804703b21c2c38386a90f4a02a42d0800d001e14a490f8a6e80cf05ac0b889b702da15d42bb8a9f00ce0124587471b82e205ac07f8a4d01f226dc075816d0ce619bc3e18aad0aea15dc54f806700922bca2b7c17102d603fc52680f9136e03ac28a816d0642085c10f8a730f8615bc2bb866b0cda0f362d9863a825705ac07f8a4d01f24a24095847f09062a9c57a8764825705ac07f8a4d01f24a240958281051e2914544412b82e205ac07f8a4d01f226dc166928902c205b434387290f52293c552812b079a1cc427084dd0e36296a1e6c0ff149a03e40b58a6f01d6155c28d832d079a16743e18a5f8a7216a21e6c06902d6) (ReplayFast.packedGroup 6 0x1f462d686050ba9189e7bb87d1047648cc31352e18a863b4a96fc2b302154b762538ee8a5b73b6c2a58ecca5b33b6c2a38ed49ccb19342be4e539ca6152c7325171894e45c296bc02918e9293e29b83af03ce293c91452d589fa199a877c4a70ebe1d248779170a5a715246f452d18a9637ba7c7c23f033a3e3a967c5491ddd4b36189866c8d4f1a9c00b52cb84da116480a52c980124b1e2a78ff28eb31d6408552c5a4c2499a961c64d0bb54b061eb83449f2f09ac7cb52bf9ec63e5a95ec02518d54aee2a987c4a57315246bd52b781ca03822f7c51f1f4217ba3d9c4c900a917be3d984a7005e17ba95aceb50a8e3aba959c54718594ac67cc8238819f3e6406752af9dea151c77752ad805e00ac68a52ab9dba152c77a4f539dd2151c7714f439e86152c2a48f529e873d0c2a38f3ca5530acc7824e538a92151c72952a787a20f5c28e45ef889617bc1a25055801241523e3c321064e0afc3e352a584961f0a951c5471bdd4a866f485491bc14a7e14885d6952f2a5c0be529d89fa19aa94dcdd104da3aca94cc23b04720acc6f782691d694a5e2a08e369c5709b47154bad801e2eb294ac26904da3b0a514ca2915e94a4e50f87889aab367c05f8d54a52300ac09f928b1f5d4a3e78585af1e0d4a3677485af1dc9443e2a0910ea0cb17d4832528b8d76038a944c55307314a16289840109960e4a89bd1c3226d443e2ca910ea4f716b493d527d8a863c2a93dc6050bb149e6255837ea4e31814922c18704c2175a900c1bb21e206640c2818323d20c8428d832b04b643ec2518276a26f47b489b81b922be06640c282210612482419750f1a1e206ec0c29201030547ce12591f2a30f461c0c75107a412441a83dc5f320f60d1237ac6f524894986183866ca4bf00b467d5257833a17d4296524584d245b487c818ea343176c2ea829d2341490e8d085d8a47f15147744e2b9b7609a471552338c7a48ca91ac2b31d0928b62a98a2ca46708fc2ed522f84963a3a8c7c1a5231d48ae05f8de2a44f069457a521f84d2427290ec2dd04b54856134922aa3f70f1c2f951f7849645b28efc5410b210ed61da851ca3af15243c451c981ca033a8d6c0bf1c7d46ae8b78ee0a33f00bc770519d864603ca81bc545206d46560d78af4a02340440bf51938d062b828c7cf6322990f561ee83d50a39463623583dd068945de8ae8d4ca2eb0c7c0f6516f8a923bfa8b5c5490a3d452e26283968ee313843b8512981560182865c309040543062fb84590fad1ec626d87b0a17711643b250b384d23e5a852c5411d5d42561598edaa1230c1493e508b8be641ee18691dea0f309b42f3507383ae3fe23d8d21507b21ec41a2504f81ee0302824c457209137166e280bf1b594126198851f0e7a3e8453f841506e63dba820c37108292b7e56f823ca06f150477145c38cde19c42e14e4d9e6202fc72650319aa602fc6cd4e059c0a02fc6db502582ca059c065406780ce4094076502b817e3582814ceed017e38d280fc0fd0475406e7d08a189f533ea46a64f6586623d9453950118d3a1bba807c73d14e53ffe1238d729ff741cc0954ff58a06056a379caa9034a1bcc7c18af49fb702fc7134fa9817e35d266bc02519ad1e2e013824f0f153e6e5398fa924153e6635687109f0b3e1411d4f95848e31a27c9c43724153e2e1248a189ee309241238d7c9ebb3ab40eb8c8480ff1a7c03f4d2d849645d2663c1a3168f3e2c57a4b458df606425a1c5411edd2d06262839895ef0f2c71b4af5848e05f2579c24715df09a4576c1a31f1605f2575c29104ad2ba671e85431c692b9e2fa853095c70cc48a549ab88aa26aa570c24714312aa60d28aa89357440438989ab0e2d2b7e85d871295a702ac0104ab58156017a556c3bb14fd2aae0ce9114955309a40c74aa78e7e1d7c4d24aa5832e066c14981d2954706948ae41038eae3e6c74c810301c52a7e136901a9533091c8b64a97a47e033a54ac24b019d2a4e0d789e58d062792548c48d01e12a3e18d831f151b07b49024a8b94de0082544c5411dd92a1632e863a95073b4c540c5411da929fe22b834094fb37a42a08de68f4b001412787a48cf3115c33c920a94f70c3c0ad4a7388ae0cfa4d5cf5f135529be24b80f294d313d42664a63805e336a52fc22d0466018a52ec4f30995296e14e861c94af05b40b8805e94ab0b7412c46eb99f2151467f456b82fe15ac3be86ea94a33e642084a4f9fea0192526d01920f1292e39f833e94930c041974a4787521472521c19b212a065a51ad1a500c5286e1808a348ecf290c3b38a1b02022a0a3b3c1070ecd290e5218ae101f629fa522c2e1026d28f622f848f085528ee67c85491a0128d6181819a940b2b7c53e80d7140928c627c8158940f33e467b83c31a01278e4f18a8101aa281a517c5410a8e34b24f1c0db01b2278a515c30f02bd28a68b586ec83d30c4433541e183d207841974a1f8de21c6450a4a1d8492285250cc6ef0e2e28560be819d222e08e2506c2a10c392796377817c93af00bc00147d98fb242aa4e5c249220126c61cc91f7072926ae7d089a5868222761dd90b3073121ee25f85a1235e0e6242ec74906fd216e12491748fbb09240be47d98f0e1bb23e6c4a50a963e7a3e3c4cb00a91f0e15984a9227d1ec68e783988f53341c2a18cfe8f4b03447ff81270f2f)) (q (ReplayFast.packedGroup 6 0x18142734941860a13dc2e8868502ea2d8c93947d3890e13cc28e4625a05e01822e8c7d302ea17445b186248fa713dc182479792be1a942af89568c4b418c19c45d18d0a14940ba81730ba217542ec82e904ae0a443128ea9091217cc7bd46258a4a00242e9c489085517463428525001205d4245860708563dec754430582ea35a42e886b10dda05d44a08eb502e639ac12387d30c4a001c2918305072e3a9c3428b630ba60a9c8819267122a3ab41b5891702fe14042b09273080e247a2e9c5d10d661c5c0ba8173247a39aa2e8c17502e639ac1238625086203444a78f850d0a18940ba81731cd6091c09383050ba2174c0bf817502e639ac003852303aa01942c18f5c8ba305d44a08eb502e639ac12385d1000e148c18283971d4e1a1429285d7122a1934756839d0f2d253e09387d3001205d400382a702024ce24a0c17502e639ac12386250862253c3588f7701a2250411d494f82ea001c2918305072e3a9c2a583331f0d1f4e31284310d0a05d40b98e6b1ad2091c3e98eb5088a3aa4209913f0eaa299c99d4941824e4cea3e9c6850c4a05d40b98e6b1ad2091c48e84310a46440c153913f088a3aa2312c30506711746182833902ea0c1434281731cd6174431293371229189634285d10b9a05d46b4843102ea001c2918305072e3a9c5b181731cd614940048247123a24941b58971122e189475484a5094e08ec38b87110d663e0c068869102fd1896828842e860b05d42928009266610bc7548f7b128205d42928009266610bc754839b16c6001c2918305267e3a9c4a78eb50c4a12942a587d30e860de41dd8345265e3a924a7c17516c6197c8314625894a152c31243058a224ccc29286850c0e17cc1868175001210bc7548335060a098c4c382391eee253c335498782ea05cc99b8e6a929f1a140ba864d1d5a41bc7574305928205d429293330d0a2d8c0b98987129e0c1475a865f0802147430385d70be60b7457549879282261c0ba852500124ccc2178ea90d0a2d8c003852302e60a9c31d8eb52676129494f8ea70c0e4cfe9348ffd07312506999868502ea2d8c2928009000e148c0b9863d12820a9c31d8eb526760acc713812509a2141499f929f8bae17cc1738aea928318f40ba852500124ccc2178ea90d0a2d8c0038523253e251431d8947081e3ad425289411d4e49a41cc84471ff94a7e31e81750a4a0024999842f1d521a145b183051d6a0c1c7bd865f253e17cc99fc60720c54a7e13a85ed253d4a6e14882970bad3dee0ba8dd11d6609e494d8f7a860b0024003861f04be0c1408e933d85c20c1c15e4f7b88b224c2182c61f02ea14943428b630a460c1415e82dd05be176c2eb84911ef63ab42bf84030a0a14727bdc1750a4a0024999842f1d520cd40b98e6b0a863dec6b4533b82ea002400382a705664ce60918e26a66f091c6b4533382ea2d8c200848909fa1472342c1751d624cdc7548685086e35a2802d1cf20a20e624b8c2a70a4a05d4291863d26711a160ba8b632666401419c91cf266e3aa42258eb102e639ac292852308221a144b8875f0c7a1c647bf82a72673188431d8eb4a66f05d499981731cd63ac41248b630a4a00240038523266a0cdc20b839720a209747538917123a0dac48a53358672473c216533382ea05cc7358eb104921494004900508563aa412e8d69086e246294cc2b31d6940160ba8b63200a123c94c851ca66309744875299866e05d40b98e6b1d620924004800726661c44998929b1efe141432f84f7054e049494c8e26a66710c40ba81731cd63ac412485231f061dd40bf85c703aa18f42c18ead0ac6097448a533182ea05cc8588e6aa65f0f0c757479782fe1e5c642532d874e0e52802c17502e639ac7588249000e148c1fd840108120e547538333265a3ab42a2900503aa075c0318c84a65b05d42918401000e0fec1ca8ea7080e3ac42c081d5066605d40b98e6b04924014995c5491d5d4ca608d84f902454c9e0ba800aa57f009495f5325827e01f2991c03b1c2d4c8611c824719751b9617e86e4a50b0fec94251d78666475a8b5c33322d54c7e198868293af0ccc4eb40a389ba028a3adc3350eb54c76198833ca63705d47ea531982ea40d2729c3691ca521ee2a9887aa62f473c19c53158aa63b8a8b7c54522dd298e0168a6281d70fbc07546a98aa21aa28a5c03b22952d0601d8b408ab71ed42ad531383f622aa988c2471ae14c3e0158cfc9f1f061c7c78182a61b05cc81a530b8b5e153c8ad530985be0aea97cc6b1019943ee0d2913c95bf150467f4109880e43ea082c3bb0721040e22b826925f2040c084810515bd4be613484571f5e1d6c97c9214a60f05d4982c5531fe54c0e0ba9022a4730f641a247b180721ec2836c5ad24713f763268fdc8b2316448369070949f001452753018e761cfc7bb92ff8d12434297ecd7b0a8235e297dc45725f60dd41bb91c0a5f741ac1b8875aa297154c8a54b418aa62d0297cc6bb020e038a081c45702061052973d2e71ce94bde2ed85d5047e17d411c9019a032179297ac71d05691d76134875ca5e705949795187847e08dc8c352f382ce0332528c45514a23e22978c185030e06dc0ee52ef84e608040cd52ed9da6154476652eb8052322a974c16302ce0372973d13718394b960cd85f325c713f40f44cb58a8232d2919c5512069) (ReplayFast.packedGroup 6 0x1642535c02713812996013868294971a4c33a4a41834605f251fc3c9139f15248b849c382d605b4572420b84162d3c5978129162126ee0f88182937305c40b589cf1376270c4dc807114c926ee0b8816b156226ec0378a6a939f068c0d48b5c93874ddc5c249bd89361d6a4d4c9a9138601344e746a1963e2c3c0b8816b02da26f43508a411572011c51f4a4180de01cc54d4a298d062d12509c10b0d9a3dca4f1c327064212fc02a82bb13c6284a511c0371425278e1938321232127261238a2893830cc44e049a383462792340c6811efd12863e392110f65082e5b28b9d0a2a05c40b6851b065a0c8459083e7041607ec25089a300e229023e3c5150f8d27060018a4a937b05c40b589c11392278c02689ad00f626f24f1c17102d605b44d1807b134127260b5816d009601c40248a169383269c02489c8934f05c40b689c1009a269a3a0c00514451c6e19683210a2a146c3a083df13c6082438d93652386146490149e393c64d940b8816b064e0cb4048803700624dc40f8879d8b664db23a0c71b13c64d940b981d5064e0cb41908b3116de0ccc3a082bb057a4db40f8902d26ea0e6c9008b888e83278c598936500aa1d0429f91488e830d2c28a851b13c62e8c234834507ca0eec24d8b6f00020e043a0879d16624d940b8816b162e4dc49b68b03000a023c0fb8b8516fe477c5bc4ba38e36278c9b287b316624df49b68327065a07c4900817102da00cc030839b16de0ccc0ea8b89970a2dfc9298b78966316d42d9937c962f4d940b985150a3640041f249e3a6ca05cc7e78b3113c640049b849e3966216dc7e79365064e0cb458b8b310b6e1c6c7e79365065605ac193832102de284c15d8b0300aa4de413b8421083a18d40cc935303022cf44f18b8904962cb2598c71b1f9e4d940b98519065605c40b68327065a0c849be87b3006e09dc0cc81810376002c30d9363259216bc2ec81f1066e018258bc03126f52c0e0b98327065a3da49bd4ae5806e0472550cb0301ca2cc24f6c5150a360f840b58a7913da2b9406a8aa095f32c5c5d18af8a6c72cf484fcb8d16ea2e2484f8b2ca4a3116c8354fcf86560c8413b871b065a0c84104819a9747428c58a4b978bee456238dc71b26c6008c500ca011f9d29e653c8b9726e62e7253cc3c507962e8a500c32d0642081428a851b07be05ac0b78b6f170a2dac59e83c526ee280453c900381ae41aa7e7c17102d6145428d83df065a0c84102925094474dc4509937c939305ac0b68a4100de288a38dd36326ca1454195817102da0c9c28d832d06420f7c10292470e36079c5b78b851f9e2dac58f8b0f0a924dcc0fd8a4113920124801471b864e0cb40f8817102da01841cd85150a364d8c1ef92470642081438d8b6ea70316dc9b6537f88920ce29b1d36317094df628a832706420af426380548f67145419383210f654d8e9bf936326fa00dc58f4a1382d605b4193832114254dfe9b1832d064208149b2851502e205ac19382bb00aa133426485b726da07c458f8031011d4df61968321040a05c40b5808f163d4dee0f8936d8a9e45229b1c32b065a4d8c1a6936ca6f345249b2537786560c9c196832126ed4db628a851b00d20f941968321040a0cac1938b6f16023f3c1e481fb15614d960b8816d064e0cb40f681eb26da4dd4030800726c94dde0fd8fce956305c40b78a011392003c5584a87827e27a60b589e9150d4dd60b8816d000a01829b2c03326e2153c9b28526a6e70f0c1e48b20a6cb4dc428a85b709924d929b8c515099a4da29b7c33506662e7a9b6c327065a07b41db81ea8f670aec3d9536b86620ccc5cb536980aa0c9c19082bca6cf14540b8816b0a360f7c04853658a3214540b583270a360c8402a873305751c6e5b5832b02d60c9c196832102de2e147e78b1f167a15241e481fb0e36280406b8a788513152c1444a5b892a0f1c1a58a5b03094d8e1a6834b03a14d8614f9038a6bf14143364493892603c29aed35b03360c3c19751b1a3620cfa9adc1990446066a9acc48d092610aa9abc31103354d5611780bc99db33bc67a83c319d94d4e0c085daa6a3121c28e476d8c621342258c36b09a61cbc3b684b0a683021c9a0534f844a08229a6c03500154d2e0d887050f954d260ba8274907320e4005534785d607aa9a2c22b03d5045608a811300154d0e448800aa683065c13a42e785ce095a897c229225d4ac6131934125622cec595824716ae405c0c28b61033a4ba435d86f9031d4ac613192b0a683098c11f92b19656059c0b292b101954cee173813aa6731ab4979533385fe0532524c29114914cbe19a8682819f10dc12580cf212d42360ff908ca54b499c27b84c8a4cb3d7c87a4a05886e4a924f1c9e3140948f627b851c9f73068c7dc817c9d2b49942094e1b9d2a389470e84a51c353a5674a84ab09523a42881c383099911c624484709feb023c7fa80929f0b0b247c2502f881616a27c2c2850e4d3dee1928136886710d4219868e95d716c42164a6784721c4c7af812a844f0c24113832e930f125430a49718b5e176c2ea8495053a186a342c5810afa0bb432c45d18b62111421543058ba21a1422283051282253e2898517068e11ba0d6c1ad02f90c164c381750ba21a142228ea9060a126c21884130ebe1c6411c8263128214949378ea51ba23dec22b85f31236)))) (q (q (q (ReplayFast.packedGroup 6 0xc8458f8b0f0c6e0c8404a85190a2a05c40b5816d064e0cb41c2803b15ca173c237849b06560f840f891310776136c1c08a9d144a01244da44db82e205bc26d83810e6626721c0c38116791cce0b6816f13b6012450844db8662000459e80d71ecd0f861958001167a268439980712006136a1c2c5150a361c6c1f08a7907091cce59e89a10e66035c0b8816d135118de587834d16020cec195849b0b9e1c6c31b8b3d01361ccc0728b2c8e6705c40b7899b133226ca31bc321163d173e04a914b26d10c8604a816b02da00dc31b811d017e2dd404a803702d605b431b811d064202fc9b7811f054e01a40008b3d0a360cb434187330e2e08f49b380db01b20d2c2d485ce8e670c840b5816d012a00dc31b811d017e4dbc00080030ebe42dc20846378642126c1958095006e0cec9b344db9336012c588438582da27344d3804b009228da190cb3d012a00dc8a5936909360cac92383bb13860c841c0c45716e90c86195906b000302540b5816d064e0c840118001023e04741c09375249648dc8d182bc870305b4011817107022ac402f4381a49602540b5816d0046000408e80bf0012047c59e8171064e0cb41908091011e0e041c282bd040a3f54983909e870302540b8816d157248da1bcc095017e2cf426d8b3286570e04195800100aa0a9c31b83790479136e0728b0486f30e041958001012a05ac0b68023023a02fc02a82a708962cf40b887170e862dac1a684db01ae289c4db804113722c241a2903f00c20edc1dd8aa107362cd42a2837889b700040b5816d02e205bc4cf89ef13ba01ac02084db0e661f1c91b473382e205bc000899f02d627bc035816d13ba010492084db82e205b481f84db160d18de59e816b02de036c06c89ee87cb40fc55c432b87022dac225832b0a2a146c04a803700760f941a2432b88962cf431b80d70e662cf406c80d7069a112c1a5832b02e205ac196832103a209d44d792310e8d1cce1a583450e66136c04a8ae502ea0d341958327065a0c84104819b154a09dc90882bd00aa0e0c1c58339261a0482399c34507760d3404a8b3d0a2a146c1f2871b14464dbc3e380030e922c3c4d0839b06f62a8231bc5150a3618dc39983e521d91cce31b80950a2a0cb419082090e661314335473382da05c481f816b064e0cb40b781cf133e27bc4ee8a0303e201bc4f189fc8c6f05c40b580910776136c04a8a2326de18dc5b745cf82d605bc4f8817102d605bc4cb816d13a2025407b871b13c2011c16b917b09ba13844f5833713cd0e065b5838102da05c481f84db24961d6c56a80948703173c04a817102d605b439987c7006e48dc53b936f00061d2404883bb0eb62e7c96783808e671c6c2e7809513be0ccc9b5936f069a02fc261873293bf173c5b59241012a2cf41a689df15f21d6c1368b23164e11a488849df96de498c5c24733967a2a8439945cf93be2dac2e78b6e8e67025428c851502e205ac0b6851b02de1ccc4ee899f13fa011c58945cf864e0c842e782bd00a9173e920833300061d249be8b910a960e041bf83bb0736173a4f1c047160d173e92783450b9e0ce24efd37d144602524dccb3d01ca030c0628b2090fb154c8e884bf000a0e623e3c0310e36295a3d9c5b7084d1d1e3d987c6812b02543a347b38f662cf23e3cb3d02d605bc4f947b38f66036c06c89de8f672cf40b5816f13ea035453647478642145433646a1a06e46aa31bcb850a921d1a250cf6114fd082e1d585510af9040e402818b0ffd025608180950a2a0c844f1866a8207025419583210d4209d459e85190a2a146c196820504160cc419d846f14b22c7c1f38b4d150e0f2c5d4810316cd082e04a820b09b62daa105c32d064e2cf40b68171012a40fc5878b1f041612840b981eb134204fc5a6420b864e05b40b88095207e0cb41d58321057601541c18b0f0d4208143e3832b04160d342508b171fd20d2c31b8b490f662c644dc8afc8f670cb4190820502522d2458a89b915f518de28d832d0b4e05b451c887c812b1ecc19583210d4209d428a83270b6a0aec9b88055012a27a42348feb13da18dc0048ff293d348ec5004095864e0c8415d80550b6a0cac35082750a2a05c40b5851b065a11148c0820513da0f7c04a89e893db146419585f3069618724f4c00126d61a0c38b832b064209d459e8445230227a458d8b151a5a2c92350c175094216d4293817102da0c9c1968321057601544f6903f0aa20e1c1c581f114ea1a824f6c17509420c9c19082bb00aa16d4293863726e127a653c85150a360f9459e816f13d227b406d80d714112ca68b7837c964344fc5824b178b6605cc28d921126da0ee256acae516e928865948b3926322cda4fcc37f0a962e424ecc5410a3d274e2a1851e933301344cc49b382e205b40b7899b13a6012c4ca49ad88ae41aa4d0c9a11359266e0b6816f13b205c40b789f9008e266a4d0c17102d605b44d08a21008e26ca4d0c17102d605b4026804b134119f6252867c94eb00e49234a59807205c40b5808e942f11643ad49ad82e205ac0b68a75142e01244d649cd82e205b44e68ad5008e2962588c16d02de274c02489f896072e6c5728b4e8d4308243504ae5817e2b92028c0510d363dca572c16b02da2b924e1c0bf0982270a572c4c10076047255cc71b1fc92ac681f871a953716cc2f945918a82) (ReplayFast.packedGroup 6 0xc8c19480d908fe29d407686c30d8a1f5455684df09c622d4437818b027623dc0558f58955b19bc3b4864b0aae3fb4556895307de255a556c3ed07e62592552c173106e24ac49c8931125a059c26f83ed0cde0b5423f872f0faa192c2ab855d0ac63fb40f68ad0954308dc4594a9d80421024197827d115e2494337883302ce243c272800d02ea0cdc1a68445122a11cc26f891b01b211fc07686c514ea1da40c583ed07e623b448b91bb123d29d66e98ddd08aa375a051c61305460a84304829d052e028c19c496f9056062c41748db83160c123d0c8cf00ae21a2051c02108120cbc52c800d0b7205cc13e832306521e840f5813b069a29d423980a312de24bc48c88db108a21d406c80c302f234da051c173153a028c434886110ce21dc0bc8a5701b234da54ec173106620b44248a5702f2359c6e08d608f430084204832f0b7209f401f805b00b202ac7ac8a59001a05d41a68a7508e61e8447e892f123221144b788750316030c54e47a182ea1e84432886910ce21dc411818b14ae2a7606c8d388f4313740518833105a295c0bc87a094eb22ec41580a310bd278e0108097208505164f18a75028a05cc741830502ea0d141a6834b07ba30ac0e68f09040e34140d1931294eb29d40a2ced9028a3bcc54390491bd929d64f1926f147b0d2419749e3828a05cc7418305150e0ccc0ba8489070a278c197922308020d441a78c2b039a068c45a88b906da3dba4f1c1451de60c140ba84f313c6129c53a49e389fe13cc18283330012001c71d8125054e278c682802d242a37b24f1c009000e13fc2798e3b024a0e140ba8091012e0894312c303040905160038a3d1db2174c0a2844b070a2704014802d19323414312832f09fe42144f146258a2611d20a2c5250012001c217814507f610042048a9d005200b40178c991a0a189471d4a9d947a3b6498e83c31e1105162e981731d0635fc1238333065e0f9425b8f111c760acc01781448ba7149400485d2947b149400486a3153a28f41974a9d86a2278e61581731d0635fc123830502ea09e46f6826901ca243c4f18836950f15247844a7984ba245a2e9c48f0ba529d613c8ded04d224ca536c3b7067129662928009085613cc21646a38a4a0024232834509ea10ba324c3f509be029432487d50d45295e06480c710450ea6003852307520e541ff806092eb26444ba85bf124929260048007128e03ec9a14a478012001c0a9811d012e046c25e830305c60af251ccea10496358a51bc55703ae0e743524a2782e60b7c0f54a25848e09246d1457785da05cc2bb822d03d9288e12382491b5128860ba8a1184420812501d0cb12012806463855f118127f64f78e1693f34b7477a49f59c5e129471842e782e60b9a4f9c1a5028527c618c86db025d27be63a81d71c6927b6023804911a527ae291817303de15f411681ea896313a41f684b093d322042b1886e91cb05cc0ba81cd114e20b447288db0a4a23342ec85bf018e27346b281af1b45279e60a826b189d1806146852b0c01084e109922c814f087c05349e3853603d24efc9df06892786004852693bf13d4937832e93bb06447de80e293b71c4c3ab909888ef165423b878093a3499438949cd939a30241258bc6939b09241238bd4938729a421749bd8b6226e62228000936f16dc7e949b5894a46a24d9d083247e3d0a4d8c92d001526be2a987b08003000421549a9831a1c5638a83408003000499a49a78002441a4d0c00126a1089e0008226933f000499f499d800248f23e9c0010fa5266e0008a4893330004802499780024a0243dc00126b91fb600092f0876b00041da47c7800243c23a3c001254d1d0600089b087ab00041ea4733800221ea395c001148d078600081e08e530004939472580021caa38dc001242d077600081dc8c6f000490c45e3800248922e7c001239d172e00093168a3b00042e5451b800246ba28cc00123891456000872889b7000439243e58002436a15bc001056d0f860009062870b0004828438180023f9a1bec0011ff90cbe000851c865b0004197432b805a000a193c5f70f7e1e442f1826322f20662190c3ab067105c61ec913082df016c93b416d80721aa20b5c03702a6449204ac4a722ad01562a491a8800302540b6817107ca025402a803b16de00042a48b848003025402a8037163e000419980030e920c841cd837d07922e1202ac16f0642146c19383b900020cc4341871700aa0a9c195854f00022cf48849215171a4c6c5b1405582de2cf40b58457000226f402a416b812a05ac0b6832b14ee2dd2195c321064e05bc000833100061d241cd9369093627e45b74327812a2b945ba816f167a000419880030e7e025422b8327155a2d020b7c32b0642146c0b7832d07710de62a7931a865b000404a816b02da126c08e80bf26de1a0c38b811f054e2cf4196854f0e36442490a823b047e061c1bc82471efe28821bccb5f26362d52196c09502d605b424d8741023905be04a816b02da0cac24d811d017e2c3c190839b000203dc0b8816f07560cb45818ba7069a17fc58283791646026c3f686771ff241cc34a81d516b642bc008432d8656126c19a936902d605b404a832b0936047c1538b6b00021a0c38b832107562c3c1cd8b3d02e205ac1a685ff16fe2c0458f910920e62e3458b8b58864f00044de93688643)) (q (ReplayFast.packedGroup 6 0xa5c15187df0c1a13f400788050a4a00240ba8007068a204c06c84f70a0a10bc0488a751eb2062c36047df8c1218523edc46b0689053e0ba800706520c740a747698652184c00680bb0e9f05d40038329063a14140a746138c260a8c14e82a10d86192c14b890f093e05d4194831d08120814372c803122e05d400388ed0126062c0398bb88d87102401046c1905e003c3ff46479d8a06bc739461385460a8424f8329063a05d410282970c8e184c1824647906e003c20488048c2725bc0c5800f08121ffa285cc1904922ffa24fc6470c260a8437288b90c8e028c24a86150a160a8c4158167053a22bc14b88b1000e148c0b9827d065e139429a88c10ce60fbc27e88bd114a11fc07686c10d8a1b7c3b484f70a0a0e6445f88830d86127c17e814a8dcb125410d46478c1e0a7415088af052e22c4191831d0c8e1024197865f057a2a82361cdff0492370a325c0a302e62732323c2a10a160a7445780a302e60a8c01089cc8a170a84151882b02ce0a74457829711620c8c18e850b07f622e43238401080e22d446086730bd622f423f8aa105760af431c80f70c3e12c445f46478a16184e2898611863a19b2285c495053a0a8445782a310560a5c45880a30a4a00240ba8173065e0df43088613068a22f4452850b09ee10bc1358a748c27125455c4611892a0df4197800d0c1a18264b0846b06cd142e6e682491c25141e1fd832e89bf09b41348c1a88db05d40b9846d17c50bee0ba817305f6279c236cbdb034a2f7217dc17502e60bec6de83a5835e376217dc1a30749028e051861304370fec1be40a38c12184c29282a1053a0c7405184e5065e086c45c84ed09d222f445f86690c5e176c20b834708d9086e30980a309ca0cbc28585090a0e18242dc829d052e09f418e82fb121e245c274891d0cd20dbc317861f1222249417a82cf0c8e1f7c84484090436200a17dc2970c12028c30984e5065e0a8c14e82fb09be102453044df801e0fc42748409100a205411b836f100d0fc6204880e874b06a41358e9e85f70024003883710662104274884b06de0e92051c2a301461b0c42087eb07e20bec41e829d0a4a137c19b85da89bf0a8c051829d10660a5c191831d106e00240038237107218c415e42fb85460a84415829d10660a5c41b85b9000e05cc1918329063a0e6c17d85cd108a1d3c26f882d00c605e409d8a5718c9137e004800702e607b432682bd074b08dc41c42fb8fd6086c0b4817304fa0c8c19488570cde0b5426f82d1105a07b40f58557007e192c3ed87df0d1a422405282fb00d23d6441742d18736001c291817303aa05e4025856300c6160c64040a38d86028c30486110c2616e40ba817305420a7414b83230652204445888af11721fdc1f883a503d6229c16886e5116a012c4aa85cd118e207c2b18c8904d632ca4aac8af117604ec24080c709b2217c58587aa8dcb1004197836709fa0d121d2c2a1102222e436187f707e20a7445782971162028c308861302e60c8c194831d12aa22d4200832f06ce0edc1a28fed03da0e9427f88c1114e3d64441867304320b4437288aa92ab00fc15087f7053a22bc14b88b102ce16e4003817304fa0c8c194831d0736018c0f6881f0b9a19342bb88bb057a230424084d9116619cc10f8ad0903f155c4aa88c690232a9436180a30c22184c2dc800702e60a7414b827d06460ca418e800f100a200c4078aad007e2ac4405806307da07b42ab88110b9a207c4aac2d509be2552408c80302ce14942ed88110c9a15dc24084d9057a205c4038673043a2b4617a90c29563203c402817306460ca418e8401065e0d9c1db83451fda07b41d284ff102e1fec7ac87f30ce6087416887ff0dcb01ec3724aad900614940b981eb0ff605e411b880705760af45a08aad1016100419b92c307712ab63fd817502e60e6c7ee8fed102e158474d81a91ce12a963618a6181461824308861305420a7414b827d06462ac42e68ad502e629845528ad1125e031c5e781a5178d29860ba890f1006245c556891907e2086c60d8bc9090209b406280ed10ce1b1c09d868d14c12ac629285db088a2ac256ac8b1115e2a960b98ad104d62a946054ad182ea05cc5ff824717912ac60ba817315a20d9c5588513183630445ff8bc9182611b4123845512352b461a28347157313f41974ab182e62ab45588aa5048e22c40d28bce95632f1c6018c0b180a09ac22a926513b52ab60b9890f115e279c13581a518152a96123826b17ad279e0ba89e6953b06945e449ff915605e446443a5865e05d400383a492c30d141b348a59162036445e487590ea24c406a889890eb035c06c888e9047031c06188748d87028c308861302ea001c194831d08120cbc05d8367068a0e9627f814f840a025a051c6090c22184c2dc817505420a7414b82a304fa0c8c194800d0042102419784e50146173454e834d066e11142398501154a0e944bf8857118e036423f8a7501da062c360890b0dbe3d640438069114a0bf40a743a580420c8c19482d5074a1b0c41e884109be0fb43a7882312ab401c325482382e6155c2ae85631fda07b44ff474f82e600fc0f5813b105a013441143a582e60c8c194896112aa137c1f68aad0c961f6c3a783a5007e07ac09d88dd009a21da556c17306460ca42ab855d0ac63fb40f68ada8d87059c006817504fa) (ReplayFast.packedGroup 6 0x2334319408585da0ba41778a33010a135c563831b09ee1e9a076c60b065d027e31581f4810b0bbc17682e914660b8c55e8323058e02144df809f065e03b4077812f0262012455f8133001a3f2c19b80c882670b1c17482ed05c62af41778a33010a26fc04f832f01da03bc0988049157e04cc27283250a0a29c417c814d0dc61a3405387de826704cc19740ef865e03bc099c50514e201c41be8ac081df1b4c36f8abd146603b427288150a0a29c204fc2e905da02144df82ef14660b8c55e82c7064a0c6c2888479092a122424b881315962b144fb828f026601a404f901d01de01243638abf0d1a029c564857506ba16aa099c0a1025e1b5c362877b02be29c2050c0f702b9027e17482ed092e27dc24a8acb051e19c42448ac505de28cc40984790a2205941718abd058e0c9418d80690266027c0508213041a04ba109c6d70db63f1436283190e5e1dec17b84ed14e22adc0468ac08267125c4fb800f155e204c09986d90d1a402c56480878a724782042c2ef05da0ba4519816505c62af4163832506361eb44fb80850a2211e424a848910262b2c5628671051e094400680bd017600fc09986d70db61b74362877b14e2021c0448ab715820bdc10984ed06322b24287821107da2abc55f85390aea43fa128c28f0daa083607b80f902b629c2042c2e905da1eb44fb82ef14660b8c1638325065e10f482180bd00d2003400e8aaf0516083404280c8841b2af451980ed0daa04bc23f86d3158a1b7c3b340ed81f2040453884f9158d021617682e9064a10f405e801d155e0034821832f0f5a27dc17182ef06460c6c1288445066e0d841a68abf0c3a2b2c3388483087e05b407683ed07e62b045648085041903b6557828b00d2139451981650e5a143c36f86cb0ece03b456280d901ae2aec9a08a70887f103427282ef05da0ba4519816505c62af419286550b56187c25a8ac9158e0fcc08084ae84a30a2c19784e505da0ba41928121066e0d842dc86530b9a2afc2d58acb159219c4295848307e61a3c128443d865e0ba417687ad13ee0bbc51982c7007e10f4006801d01562abc1458795158610fc0198763866e019221fc2ed05d20b1c1778a330f2a2b0c1718abd0636057409886d30dbe10fc0ab8a70887f139417682e305d22af417c814b01ae2044562443d8f5a0c9405d832f006201a401f82e905da27dc1778a3305c60b1c03283371586032424081330da61b5c36f87630ece2b141db843f087a16e420786550c5e2b1a3b3c4e5157a13fc2798a710ece205617c814c9027123c24b80c88fd713d44cb46338c6a18cc293409d85da0ba41778a330a26145c04e84e107c22afa3d3c62f0cd502761f582ed05c60ba41778a330ce20594191809d0dbe1cb423e84830ab31fac562409d87d62af417c80f90ce205940a6809d1f8a1cbc23e8ac5070a10245608071137d027655e82f901f205341f58671058e04c43d389f70ab202743d7481189fa26823f5d03913ed1f7e56485750b4d1ebe20489be82bb03e40808a71158e13e40ae47ad8646125c00d8fca8f4f0c8c53740c9819227dc0628ac28193032406189fa8f4314140ad416f880a05ba347c16709061a3a3b4c5eb21691d3e2f590e487ef10041b3832f07aa05aa053c3f7014d1c1673a8ed303ae322a37fced11da6165476a46e581ae03b2325c5b508ce10ba314c1fb1a0d184e25291568c1f065c0cc81850306142e18489a689bf44c41c081ce893f110419742d39f4a1f4c2f442a3875a136a150c3311ec243d214bc26f08b6038210ec02719ad06ce54f9108820718a47c340a38146140405180eb892a141a051c49f02ea184c3b4810301d606cc051832f0c1e137c23640a3820606cc30980a30a221f7a0d9c0eb0206184c24f80a305420a741518329004212544c3832f0b5205d41918329063a1d3c10280b9036620cc48b891f11da16240c58ddb01aa036444684ff123506ce0ba82050366236c291817313fe07b402d857d0cbe19620d9c3050a4a0024003852302e6062c32f84fd09ee141415e8399120210bc0928e1a829f053c0d282491e9d053e1248ec681d7040c30980a302ea05cc14e829706520c74487892d01d606c449a820511e2162476382491ce503ae1518297106e24b414e81030ed2184c24f817502e60a8413e832306520c740a78021036224d410288f101d606942c48e7e83630ca42d4414f852e0a7448787690c95040e29a81b10c1a1da41b081030dca09ac5f241038652184c08182a3052e0a7424f876906c202ec294827d064620dc49680eb010e053a075c173121e24d4478821d01d61eb43d786db0e0a06cc0bc88cf03d6016c01f87a112560b4c06184e1026506c62948769093e05d414b827d06520c74285892d0a6a24d410e81b10dfe1e9c075820511e1142e306876906c205d43f541038c1a1da4051817502e60a8414e829705460084081850b121e1fae26f8bdc8207205408146e582ea137a081c49f052e3d640818297093e3d643f582a3054200843b480a302e60a74372890f11e201cc5e18249176d1b960b989cd0dc91fae496818b11f51da6309849f01460a8414b82a3001a12541978769102220dc42087eb0fbe14d442788151eb225bc409481582ea001c194831d040a024a409c1751eb21b042c4807319e920463098495065e1da4006849f0146))) (q (q (ReplayFast.packedGroup 6 0x2e3c5a5848116d9004e06980130f321e845b98fa506b60d7c5b6832f005a00bc52c8b1d20022d2a3ccc0d3263a1e647d28b6c8f330f0c5c140d381a62d5c0b98b2b08620cc43cc80130f422dcc01186ed00162c3405f8b4b066e00ac8d38b1c8f334ce433a46ed8f422dcc0118027001602fc5a540d38f422dcc2228b87165610c4009816702ca093c06986b10dda45743cc836116ed1e660ce92b1034a06645b0401395fe059c0b28169002610c459587990199004e59d833102ce058c0098b0d1f4a0ce45b6839b076e2df42a287a72362037a3d3c7a116e6112c22d8b8b0b6a10ac21380bf09362d2c4eb802f10b9004e3d08b7302ce05a40b180130d2e1a5435d867701be009c014844b16962db405f84c108511e860b38b3b0f42058c00c8b6901be1aec39d8a728f4300645b4845716751e6600987958d2a1aba0b7cae70be500661a68b2b02ce05940b48aff00321a5c358902525e608fc123843116ae061419c818723b214340b7401982ce05a41a5801916ee06740d481af16c2183c5ab477b852a0d247e546938d261ada0b7c16f13291d9e22a9075068245542df907c8d7f1afc3e04755983e1d3e2a28c248e6b13cc266472d8b621762371c26d14cd1b7e2fb845b04da3fea2c8c3cb0b211b7613b831b04b51b6e25484ab1db91b6629f851e8daf145c7f046d5805a4c7a169c345068e0b4a346c02d0a92473203fc025013601fc33b4519885e10ac1a2926f0fd5107e181851888330b744cd43f789ea0fe419740cf9af20fdc7808de708323bb420f8ead019e092c61291371cfa287c3af8f93069a3b4a20fc3f71e0210647768de7086235e4134824b24921a3c36b8ed288330fdc7808de7086235e4125868d1da6106475682690db110663468ed31af20fdc780824b083e10646f38431091e0d2c36a86d98d1e1b5e1a68c248d1b35e41fb8f010496107c20e84191bce0cc4220868d1d5a1b5c3e3915b1cfa14fc94946d786623c0436a91f70a7e278236ac26304da445c7818a0d0be51a361988d79081a40a413490970e261c5c7af8f5b14ca063c649868d20e239f41dd86f50bd246aa1fbc3f7088a3bb21fbcde708620fdc7cd8ed28da7091c50a43f78d9638d46bc8de708620d2c77b834d184a033c75681a904d2476c1fb86968d971034827467f8cfe1042363c4a7082600bc19a867e8d8b00249824597868e0cba130c3d5068909462a98729066e12e41cb40cf801a103406080f7066a094411f824b048e3c0473e81850f8e067413091db0d2e1a547ce83f70cee482c208826d1da6112c7818345019e49bc280872887ef039435886bb1eee3e7406680dd047a104c093813d054e424a130c40d018203dc128823f048e39f40c2819d01ca0cd48ed86970d2a1aec33b83f71e06116413680e084a309440ce82610c1e39f2128cd792052379c128859707ee3c0c319c26d0a65165e8e4844d0d5d0fde00690291bce35e421891db0d2a1a4c37487350b2e39f43e380cf14e63b4a067c339080238d41a486331dc2033c7d283f719fd18ce0168cff231a0cba2cbcaf51af114ce11c8713089b1a548ed42619af2091c8148de701ca06740d78ef70332098c11c871306963a64769845701c1094619a8675213a1a4c13186330331033e6128069004a00ac6498e35205235e46f383ad2296033c1318199033606740728005067210c412891db00c21a5c09392f8819f324c1d680e5000a2e040678f011f4a10c4347823f048e091473e8185030e1f1c26d819d04c23bdc77f852123b6175c34b86990bea1ac435d8f9d0f2214cc06680e101ba104c2cb844d0f311a3e11c8f9923911a360d181a5184a0d8477b466986360c94101455b886e104c3aa8fa11f06156a329c1830c6706748ed462b82e2137a305c4c1075a0e9c01d8441065e180427f850324b91806092811d05c204ea1d7c537226613d41d783fb0af3265c19c44818a9612ac8ab418d890206322acc40106cd14e671f803518ed143e1358b968a13152c7874259864a0ca412c44e3878645448b544d79c0212be2348df0890301cc00a443f868a49bc1be443d897e10b2163c67b0517116c39d87bd20f109461129206843f0c4c3d0421383e24db40f5408981120f32106c52b269618020fac31b064a082205cc225017105761888668829b15f49358580826300bc0138c8c825f00bc255854b235104b60d180f384d62d1a077cd4f1b66386472086f31c51032627b84c6814f409c81d80a68143059427191470af1021e1188086813b173430e408585da0ba404287af013a021417482ed05de28cc1718abd06460b1c18d80c901de142420083fb080e2afc5608ac90092412c27684e9043e1b645628ac70d1a18bc3a7900b23362b2c0348abb0506028417a812c81df28cc0978ac309ba03cc33980ee81e70fac09887aa819328cc06483230a2e03ca098c04908022afa097cac3090211ec2ac409d85da0ba4042809d01df101c564409d810a100417682e901de2b1c042809d09d204ba04ec2ed05d22afc1718abd05de28cc0778ac70202135c339808507d60594163814d1596027453881f5137e01240ae81311fc62b120fac409010905763398165009204c48bd8fc500d21cbc830848313ed05360428517064604ce2e683590c3903be0428513063603bc335412f87f62b02077c2ed05d2) (ReplayFast.packedGroup 6 0x5cc2f98355051e073445888c50bc237b2147c3050a4a10642f9814909aa37b400683550a4a10642f9814909aa09ac4478837126e22c4277847f051e1b9400e905708d914a600490d70ba60f92236c88f02ea001c402922111e20c448ee82230122080a1aac525083217cc0a484d502e60e941aa8dbf09aa0e9400685250be605cc0d281a11c1609ac4478837126e11fc37286c90f92180c2dc824926610d56004814902ea0d5421f832f14ea13dc86b435582ea0d542e98a74874b05d423683a50a5113565738875104d10660a4817508320ca4051829305220a5413c865f065e0d742d484d506be14b63e5852c874b068c1d247cb941a0c12370c88901ae20ba296c1730a52190c06b88a10a5a227a321c17310a6213c296c52b1cf514a60ba817308da36f40d48dc689ab05cc441882b01ae36fc45788c50a4a123c2ec88bb048e16fc6a14419861a4d22208c497065d0b365068c01035239ea158c4070a79052e0ba8173029606a40d78ce2829705d40b98ce7034633ca059c0070165052644c852502920ac43309349126217cc166814a816702cc04742fd82ea001c3cc820682970ac40a48661269224c40a58945113208dc48d82fd01f20b9c43b42fd856205243309349029625144988237123600240038db105ce046a17dc305059f09ac6f642cd81aa1042158c14902960ac40ba82791262251417e889902ea09e449889450012001c173811b10ee03e471542b18292052c0ba82791262251444c8009000e08dc48d82e7023621dc07c81eb9b5e09ac6dd41499132052c4a282f902c614940b9831d06520c8c13e80a312f61064424814912360a4414c893110ea17cc45e84d505620b3416582cf10ee23744bf81eb00ae15dc010853d05f513560ba8211040a23fa158c4830ce205cc84482b10f96003417d852904ba16e4301414988322124051897b0ce20ca418e88990296251417c81750592135413c82930bbe22f410288ff04220524294852b23c225e226ac14b128a08dc49844198296251414a829b12620bf611b891a8297052c183863912ee18c44bf84d50a4a05d40b9861f060a0bf4296897b160e24c40b082750526106413e8295117a246c2eb884905aa3a0424189f28a5b028c9a4887508230e8c42442fd860a052c318897f05fa09a449842fd82ea09e40b085ed083225ec2de891a82972264183863912ee2c44275863112fe13540048525085e0a9c00381730c3e378c6df8db1023a052c2dc8410829725fc3f4852502ea05cc6f5814b126209e42f6929e829737ac0b98dbf060a149413182fd04d6052c6f68de90dc217cc30287d50bea379432181a50b2a49343b9852c962303dc07d82bb05c221da208c2491efe246c38b8a551f42028c20885bb12f52c3e71684551c612c3697a87269617115422c8dde96132c2412382491b152c269178d5e960f09a41824b0582ea09e2581c17507a6081a04ec53501392c0629d81ca95ff0c049a44a398ac2158c4c64a2382e6288c51c42d191ee22ac47688c90ffe0b444854a5582e6295225ec4bd065d2926524810101f2226a57ec6730ce2262257dc4fd24c12be627b863a95930c4c04b496184da4bda0d8c1b112c20b945644ae7827a112c43a80db106d2b9611685a8945713cc197478588b209bc49845a3866a1e12201ca2b14c2357214ec02718d506c67ee854f0c9a15fc20185af0baa258414e8ae524ce0c1c16e832d0b4606c41978607258906c628881b095cb16bc2a78fdd0c9a15fc20185d515b713dc56ac495065d2b4622d8ece959316bc32685d5053a44d412b4ac78492075c562cfd11efd2b0625b832e8ad315042b44abf84e609c41964abb8aa612fc1c84ab787563fba30bc617049609246324ab18b6a10ba3acc4a90eb2486a557c29b21f92ab61cd8095805e0252527c03502e6293c0054aa587860cf2550c03101563fd254fc29f01e92a7625d85e894f70cc47b74a71812229ec0494a6f800a26f2530c1a3035e35b2519c24b1d2d15d66e5824b1a6d06c632f81b10c3515b60d48c00813b15b424a80a3013a15d2062c0c3018a24622bac5a50aea0ce2515cbcf153a2f1a506c1a3034a308a323c1fb199517262d58647182d16ae0d181a5189915b62d58a0d0b6616a419285c90ada1972506c5ab141a16b432c832323d5284e0bc89cd18fe06a463d46179f2a320a2b6c56d0a4d16ae2d586170b931724506c5270ada16922d5c3290b5615b429385c9130d27fe2b8865a93f7122420089f788ce0cba4f3c5130a2e11ba4dfc02922ad1aae31a86aa934f3d7c85e499b88060cba4cac553072125be1d3832e84a3154c89c8fa507f609424b0c5af2585255627a84f9012d24ae1c887d3068922961e5867889430cd4250485d888a2baa42bc3310a3d20f60b680390e520f4c898481fa566309a3efc2dd14364d6c3ef481588ca0cba409c027142514561eb8514884b109429347eb946a01823efd20906591f0619c87af88020ee23d6c5b1088a0ce42ea849507c11eae89380bf0c16452a3d3c5210bb11e661fd840901211bb64ec83cb21a5034e1e9839480a3140c0468a2a8033004c00c8b688027034c1988013161a1bb458e802506720e6c0b2816900a11bb60098b0d01a60cc40b2816906720e6c3cc80090dda01423ccc33907361e845b980010a4a16dc80086ed2046)) (q (ReplayFast.packedGroup 6 0x247c16b852b02850226051853d064619740b9832903da05d4511918502f2100c0448020842f04cc00f80a10a060cbc07682910146149415240a1803e028410f414389ba050a0bcca571046211206dc00700be233443388af123e249440180470abe0a52050c0ed05220a640b98323065207b4051831d0266007c29281750c3e03dc5a08505065e11e414183cd042e08142d385d715fa036c0bc891b119a245c433891f124a13b41f7855f014105e629e8173144615d48c2864306be05d40b989cd01ca100a06dc53d0a4a175c0b980db077202ac2948a25139a05e40d788a68a5305d40b9891711da22bc48f85890b9105e651181791401036e29e85250bae036c5118a250292256c4ab852b116911f600f85050c210a9624785d881db007c282829902e604cc05182a50a4a097407687290ba903b6051831d003e056c29285f301d90a6600f850502e6007c099829908fa0c740ba832f02be02ac1ae81cc88fb0ca400e80bc85330a641498525014617cc00f847d0a061842258c269139111f6003817306460ca40f6805f063a04cc00f852308fa0ee41cc8b410972056a23ec00702e60c8c19481ed00be149405185f3003e080c29281730c3e087c07b80ed01b6175c30b441982e639fa16dc5c905b639cc0d48e9c87e330d4652809b1a1d08360b9831b22e9080e106820311a50e962918e64862725a42958964816705d418780b285b705d40b98c070b56305a16cc3cd003d05a646287f7105622d445f848302d1085e004800705b104ce2048133042e007a16cc62f0c62048a10bc31307f60a0c9a440c390c22334061882c840708341f888608267007c18985130012001c101862f0c6204cc091815a841b083402382d8841b1fbc025886e82d305a425841338a4a08342f9820305de04cc09d83b3067104ce05185170265080e00f8313042e04448fe820305b602bc09a42db800e0b6c031813485b705d400383f901263dec1024203803e4694088c5250a4604441014217880e001c0b982db0802085c0f782fd8812018210bc3fb042d0b661f8880a829328e40a4429582ea05cc6448c8103462eba10bc61f003e101c200800700ca0b6c937852302e60e5420482fd052a1fbc430887311021c1402582d9191a0f1410b42958a46001c1ca82fd00ca05cc1f883a50a46001c1ca82fd07e201940b9861f052a1c1464686910ac60cc48cf8aa519610a562918007072a0bf4032861f052a1fea1f8c9ed009a1fea16dc523080215f214ac5230afa05cc0f7829510c221cc3828a3900960b6a14ac5230afa05cc0f789ed052a0e96474896b0e0a28e416d42958a4615f40b981ef02ea0a54034820723fa03dc34888d700e6232217ec5230afa05cc003806103de202c4ab895312be21bc352855f13da1c1416dcc8d078632c214ac17303de27b416d821711c215746494217842e28e43244283862605d40038329040a084604983cc841b007c28992cc8407043c31d414991c2157447440ed8012001c3b6862f0245036e4928915119a1a444334099846e245a00fc1750292080c106801f04f237b41d184d4803f03b49378661003e0fec04c40b38446081204cc355051e02cc44a88fb01321064407409981320fc2059c355051e02cc20480a7814e222403987f28167001c2918ccd19aa0f0c9968cce814f01ec03887fe803f08342f680ed24de052426a919705fa007c059800d0c06101c10880db11e224d40ba80070a4605cc20483fb08022014496839500de16240538ced034a33a2108c88f11b62222106c0ed029214941d2820d0cc217cc9a48293052a0ac4361828301ae084444142838d860ac44158211880e14b2106c529074a080c0768517029205d413c84d5225605d413c86030c72003432f888f11420a0c23e86631112062c108820d080e227a331c175040d197e15880db126e144c336831f23c224d42958efc8c73145c28986111f9514a607685130a51180e45880db11050e960768513074a14a614783110a510e960ba8207040637b407685250cc217cc9a48293052a0ac436183a5115616a618286471bd114a629281750cda08140b085f2851f001c04783ff012d080e2ef80ed24de0524292800902ea09e4147911121ae10ac31c820309aa116c294826d111e249c43480f91c5914a609b832321f9080e2ef820304d60c12236c52307f20ff42be420382ea09e4003888f040624b48ee83ff11e22014047841980de332a101c88f02ea1064665807b040510660038798851f177c0ba827901da49bc0a48145051e2c2c6f1420380e223c44028311044a080a147c0ed24de05243c28ad0828b29d40a28ebf08ae3b0a0a2c45908b63ada076c0ed083205240ba80070a46125c294843f065e0df432f84f70cc6267c1aa8097051e223c49688f100f633b423681450f0a116c6854145828a3472147c175051e09a4136929508ae3afa147c175059e29d2076c28f01da0d4c21f446d865e0df423640ed851e03b427b847e828716ec0a140ed8292106426a828f01da14a400385230b520d744cf45a982ea29d46f6826b223a16a22f0c26b1c1116a60ba8a7508da11fe1ae832e88db24b444780070cc60d54478809700f6191c66a435582ea001c1028207044a0242076c5250cbe03b42f9428f851e0d5432f8ad486ab028c7ef428f8292106426a852502ea) (q (ReplayFast.packedGroup 6 0x16dc21e4171807205c213ec5052599004e0098b6883cf18142d685d505d249ea07fc4fd0be502e61db81e701fe48a40438fd904f90076204801c80e32364443807100f61ff405c88ca8507484c0cb427d83060ce482e80870b0908de19a867e845f12d431a87ac842f279c3e94211a17a38da0bcc48b065d02de20480b6829f00143cc9124821f101489140c581ca1a5474c91db215a0382052c1d7217d022619a8543073a00a433e406589ea0e0c26380bf2205007e087801f070a007c0a784fd00c901be181835480cb01bc03280a501120cbc0628401000e1e642918007072a05d410388c911f623dc4818561068e05e20a7c217029d01be00f806f157104ce12b85d880df001c04481f70266025c0378065014a144c0628401000e148c1ca82110812018a108c17319ca33e467f8a3718bd01be106811100ca02940448007042e0cbc062821107fe0fe4031806f02323252108c1f70812053200ec22f003a02ea106c1110831080e0eb8cfe82f3281c0bc8f2907923c5a0bcc3cb078a3cf20b1c16312ea16ec49041638b8225d20a5c1a30609019600f85f1003e0e1403241438222317a08cc1d71dfd01be442806f0ff50196044801f02ea001c032820702860242032c11900ca2d0404480a50c3e05e41538007012e052c681824d1476058a0bcc007012e03dc0bc8b07199505e644788cf125a249c27882cb0e45058e0b187e522d9058e0038097199628ec0ba826919de0ccc7c0414b82e6339208cc089023205320a1c21701b5046608c801e80cb022400f8217028601940038089012e34040a58163111223c411b88ed19b603e47fb886482c705cc6818ce5049205e40b1858b14f105e60048007066a0ccc67d873319f1058e182817319ca45b43bf818b1f062bd465d414b82e61f9c479893f0b16340c7c08ce48287053406dc48901b501960038089012e0294108830705760c9417080652086001c0328097029a080c62f40a5803e029408cc48908122ae2076c88f125a01ec47840a5803e122405282ed01da007c00384fd02320cbc200917282670e1400f40a5842e0cbc20380a4814f05d40038091040e04cc0bc814b1775029610880ed042e09f4106832f07d600fc044801f000e05cc30f806105d607b410783290452088438082e7050a001c04785250a7a175c0538143014a0a0c4ad89150a560a52052cafd113e262440b891f131a058c17f828d014a0b5494342838a4a175c1418925124215742958d2685070a54295881b0506264214ac17319ce0924694414391da240c48587ff050623da053c5250bae029c0a1838502f1050e29e838502850a1644187f71156231c45a88c1115e01bc141c2d50aba192213ec523076a15f2076c0ed0423007c2448210845b118c197421789fa007a108c01f08022ae2076c17303de007c292852301da15dc11689eb144e4d1c18d863b1442084420582138fa60ce2108c5230a4a18ec57c8089003e001c0478211072a11b419783e708c619b2108c089000e002408d801f099219b4230814f880e0cba076c01f09fa03b20a6c0a7112a203c03788fa81db007c076813989120cba076c17303de0e9429285230afa0bb410982590452083c18f8089029a001c076808f0aae007c1f5814f261204e41ad8211042e08ac14187f30ffe205c401816305f20444339827c85070224053801f050601bc1c288fa8507022400f8385112909f614282c91f821672115c891100e01bc479421784520ca45dd814b0ed20ac2108c8830fee22ac45a88c1115e22cc42f806f059203e4270804922f505e60538169822223ea0a7c17303de148c08c857c828705d40b989170626053c74e413382ea05cc16d41198112002400386310c5e0492087c489003d022600f8489011103b60b982ed26890226044801f09fe036e204832e818b007c291864d03623f742bf84871335019e134826b00cd02ce1b181ca811305cc04483250652095c00f84ff01120c7c38080b2818705e406288668167001c00f84ff01120e1418f815f012602cc19480c32072178a061c01f09fe12241978007080202241c2831f02be050c031815b064a030c09d801f09120cbc003800901da048a061c01f091202241948fcb070a13fc18f815f000e024c059832f0562101c57e84010286018c291858102b603dc292817502e6187c08c810f0266080c20180c30c62175c50980da826705a445c4089803e0e140038089042103b6261894e811305d41878204803f007c10f813301da0cbc24a80888287001c11582210125022600f808905b20544076852502ea09d40a1411183f60c12062c179018a20ca076c505003d0226099801f0112125c0504089811204cc00f811101da06c2088c17304ba04440448133003e14141978217091e028c191832902ea05cc1ae833906be23941db80bd027609f441988af10ce0314201427d82ea05cc0bc8403118a22ec3fb885f0b7e011c63442178266007c282832f091e022419183290a4a29b410941438be619b2088c2930a4a028c2f9847c81130224191801f0286197408881368287028c18e801f0a4a050c14885f326bd050e05185250bb204cc00f80ed891e0286282832e81130284076829105320ca4099801f0c3e085c8678503065e123c191865d08f205cc19481ed014609f404488cd1242219c45789251232) (ReplayFast.packedGroup 6 0x21444c5887f09d2158c24187708ed7124c822846b01be1daa3e7c3310f9d1f9e06f833103de1c143e7c8d90ffa238c3e783f08fcb1d4c20b85ca88bf117c40a47d586960ec23e7c46b0b121f0697188ca8ed708a40f8831b25391d4e1d883470e5b11ac11692d4895f08a43e74213868e084c1c9449389121dac257819d06660cd4198844b09261d4c6178df10f820ce41d9832f08ce1cb43ea47c18926037c3e044938ed612bc23580df088a1d4c1998331092637c23b5c34d09d51d4e1a388148e9b37fc62080e51b291d2e199833101be3c5c2358f1f0c7a18fc78d85b123411cbe19983311e363c741b089870e95124e1988333185e3c5c78f8f1b0c7e124c32a872f1b051d2e78a85f713251cbe07288588e5b09b46c18693a56e1a4c8ed46bf8f7e1ade35e92b6895f0cd419983311e260d2c1998331066a3c4c1a68333066a37e479880df1e6630e46c693611e6a46dc07284ae88cb119422f85968d5f04fc44b87f500e6222a32ec8e311ce14ac454446b8b760d1c2448ab8845b11ac11645f986623b322f2c35b065d16ee2dd84fd21b916fe00f8a2c8a0f25bc2838aba8b77007c90884ea810b021432e4561928625442dd894c89d70cc41998ecc89af29bc4cc90d889a7007c98244af8b2a2142256c01f1fe512160d280f2820b126c08243cf803e26da06fc0df09120d1c40a80df079e0fb619983351db9011e1f68047009223521f6c8710096218a1e7c55106420eac1a387d306860e4206fc0df07630cc42b043a189e613ec1c840e7927a2024024886c81a700e406940df81ce037a09cc4fb065d039e1d58339082e0e143f240df81be039c1d8835b09260ce2073c0df06620ccc24483350896039c222832f08ce1f541e7849281cf037c198833309120cd4225832f08ce1f5481c83a315220a6c39683ce81bf0cc41998d8307da037c09c83b121b1037e1f6848901be0cbc1d8833881bf0ccc19883ed01be122420b832f07d60ec41ad8c2f01ca039c26b84af06b20ccc1988f1b172a2e6424485571e2a17dc30a898512ba134c1d0874d0e5e13ac13e88a287db037c1988333066a112c23384f30faa37c41f684451b06039461783cf86620ccc6c18f1b1be209b41e783611e290fb6198833304da360c0728c2f06c23c541e78f1b0b621f2c5758961017e0ce419883331e3e38fc1598d83076e3274847825f025221b21e7ca4d212d037e19883331b060cc41998489066a112c06f85f5079e0ec419784670faa37c413680e10d7e17921e7c339107e037c2fa833306622e545cc85f907da155c19983350662112c2188417109a134c27483a10e961d343a9876b0e5e0f3c25680690b7e033424286ae8b7f03dc07d810110523f2441d40df86660cc45ca8b990aae21543f38f1b0b7e10c420b884d0fd220fc1c2884301be1adc3568a948bf30e1442140df89a60ccc19a8331089613a41f683a10e961d343a9876b0e5e0f3c25685f909ae04fc06f47e990aa1f9c19b85bf86660cc478d88470b7616fc42c883506720edc8de8c9d211e449c41281291c7d1f9e2d884450baa0ce4198833309120edc1d88c9d211e28ac412885d025246b23f2c55107560e423eacf3708ca3c723e5c44503611f2614683cb22a11eb695b8fa721911e660128baa8f0b10547d392b685e30974178476d83ae323a392cef50c7e3bc2380ceed0a863bd237bc4b3065d1bb6012802b18c5093e1278a328dcb06a4297420398be080c67246dd836a06dc19646c9836a06dc3f686c384aa0cb2352c3ab156e0ce441e84488ce719cc337867115e11a462d7864f0bad19fe0158c5c8cfb0b6c840833e874b0ccc1d2467b889605ba32fc02d078a4c720f9c45510ae3e840f94657a33647e41a2464988aa10dc11b464388aa2a9a31cc1fb21661bdc8a946358986163a318c1d7192911be455800a81ff016c82f40e3806e025a03cc5210c1a01de2f980ff091211ba03ac33100ea277407191b30d7601e47d74075866201d439f834100f601dc51440758d121c2c03a81908c5f19442bf4617879619ea309c3c30cf5032626880c902490b4e1d68fa505a641141c5c48f0e8d0b4e392838b05a518467d29139091e182e1ed832e88c3110c23084268c070d243ed832e8be341e43df87b90d7a17be4ed80e08afb12a47cf40f58afa03d22f1c199033a1d422e4c0850cad005e52580168b5716ac2e48ad70b822b722e4c5bf0b7a2b622d5cacd159616ec561459da2ba40f4864458b8a82150c7a84585a36a056428183448afb0a7c8ff44778a8211da195c32b23ad15de2fb845904da4064863443d804e10f22bac34d069203c22b0c3351d9d157e1d6914a8ab70ccc0169192899309ac26444ed834a13b457a453d8e2608e2296c6e715e914a619a85490bdd13c621b876489db1a0c37744e1805e45f2054c3330151137613581a509933e3485844b584d62bb223ec3330a8a1e22231ce9501a110f60eb8f6c883310dc34743ef93ae43ba1dacfaf0d6247221d2c02d0d050c4e0d4914c81d318142f9830d01d10bb612482da85cf123c4ce415b8616056a04ec40701390896110822524090b6e0d7817c85b30cd486041eb9c5607aa128c03504a10b5e19886ec85ab0cd42ad42bb85221b72152c54b0c2505ae289816a82c710c40b14299805e49e214ac0bf0c150a3619889d8850b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x183c0cb834d03ea08247e5822704420d2c080821b0c3a4c642a880e6843709dc0ce8071066a197442a895d0436207213bc19d00e20cd42fa852b0cba20644ac88510437012c5d64101866a3baa06fc0df0705039e0f783351dde3bb473c8eeb0eda45a206fc0710aa6037c1c5839481bf11ac06f838d0689037e038838b1329022e03884930706040417284c100e2037c01c808b015e1faa045c10105ca130413b808b088a195409a84070812039a06fc1010836037c0b9821b071e149a10dc1010982022c1728071081207c420e842281cf01c4198856304be24f44a880e71296157465141f1806a1faa06fc1010982111413b83310ac6037a080c2770116111432a80710662086c1c985e90722001401d81350a4210bc15f81f103de04020f8c047030a060c0f8831f25390afe2178047057e06140c191e903e20c7c16042bf809a0cc40f787050f81086e220821a81f702fc92d916281bf0134198825d1612244c477830303ea0af2045c071067209dc038855122c6037c198856304be4364199844107a6101c172832f039e14dc1c889490a0604d4045889301ce21b407d853881bf0134198825f0ac623d206dc2b30475013606d833306623b3403880df21b2036c15f8277009a0f4e2a8868487630f4c305404d81be01c486c833901b609dc32a848f057e01341988ed71da63b6c31f898f0b121bfc4b6835906f9098619c91370f8e123c1b340df8762036e02681f7066a16ec0cb80db01be16941f680df81b6037c0fb85bb032e013403883330692124c13085aa81b7117c06d43f18692267206dc0db069a0fc206dc1f700e2124c339861507b2459c2e784ff01b5185603884930c2919ce91c86158b7607dc0cb804d066a15d22e7c1f70b76065c0268335241e15d21f8c2bf0b760d2c0268333066a173c7988c3907e2230a2fbccf1177e06a469045cf86660cd479885951e6516ee02384ea8b5733e40fd8ea6857f021c15f45a7811e140c1ef42bf80e20ce424782bf069646dc06f843e8b4b05c42bacea903f633ea15fc33306623b34038804d0672101c2ba83310b4a0afc4cb45a580720f8c67b42bf80e20ce4203857506621aa48db81090b4e0d840c1831f064a297c21185a5017e107413b813b057e196c080c7050201169619a83311d6e3c8464f8c311d12075c0d188a88aeb07dc04381968817102c0494561806a137a287c511089109de03885bb0b4200148e8404d84ee01321d0c6f7065e0e5c1d08005085d09de13b845f868e0d2422f843e89d70d2421f449388ca0ce42208421868e4b04197438380e20ce215dc04b191d09de19a8eee80e3158413b849308020d2c03880bf08020cdc1a48ac1085109de13b84eb08420e0c13b83450576143c27a91c68a1f16d419b842685770d2c2ba8277068a0e0c19982bb199e143c1a483e08a1f0ccc13b83831a3a345c288850309ea120c30a8d1b0bee16aa15dc34d068a09dc1c18333066e0e043d984290b0a120c4c386af0e9a16947008dfb1b6a2f8469f8e030ce6143c12582b31baa248c4a682bb0fbd1696199872d0b4a17dc2e745a58b4a25f2396cc3b01ca363a357c333066a21544148673027e394472685f71c9d19ce7008dfb0bee37fa2e7cc4301ca365a1c1c3830e36124a2d5c97d10aa169606b88a287070e0c2b0c27707d90f961f287b28707124c1c1834489270ccc13b85f887070e0c210c34b068e01c21c1c33704ee037c1c1842114b23da482944218b9e122421685b508e90e0e235827706660cc421080bf08021224038834b06c238fc6178f1f1b0637c407882b301ca213441d8a45104a03ec848882885cb110437b427784ee0e0c1a282e4884b46648f3865a85cb09dc1c183b105ca124a080c33111be218c46888eb0202188472542e587620e1c172800908490e2688681f085cb0e241d683ab084507c617281f089270cdc2148427000a14841cc43838a020e0a241c4450b62109a211c331001605cc38281ef0fc50e0e28a8335066209dc1c1896f1d9e11043d984270b6a199a178c18723de487213bc04701be0cc41d683a700e20d2c13b81d503061c1213bc3a70b9e12244b784ff04ee0bc4038834b08d6097c1988e2d212a23444a488930ef203ec43642f1875a00ec05f860084ef0e9c3ea8071866a0cc43968ecf04ee173c1c2848912de13fc1d6872d066e011c23580df0662119c52c8483130e1954178852108461e3481185a5092607bc382865d00e23432249c25f066247a40c18ff120b6124c2b08563a12a38b2249c3311bea391c3578d1085e3195421680bf026a097c2d282f10926097488689ba89270cc40c281ef0e0a16ac32e8f2485e347a40f782f0890716c426b82e9a34227fc19182e9248509de244872d06ce0ccc19a83311e2627dc1988333066e173c19a8f1308d63c7c06f874b1e3a120c2d8885d234202fc32d8df11c7e0c6c19182e304da0acc13b89288907195439743f1835e06a4748860f1d810866244821887d714842164047870a12242498047043313f44b7404d86623b52023c4930ea611ac06f87e521b241141c9803b0caa04d48ec8ab90ea643641e3808709260e4c01c801d208a119406f83eb06b60d643f381770ed61f3c2418219008e203441087f1009a076a023c331008e0fc465185951941120e339833312ce260c4ac898f1032) (ReplayFast.packedGroup 6 0x132c1cb825f044e0eb4140822b199505a629280eb0be5057600f84cb028601240ac825f02ea09e40ab8227128e249c4a281eb028a178413584a91c29055e43a84d51091050e035807b07a228f2081c175040e0124113833502220cca076c715031d035e4a280d7268501ae03d806b06fa0d2436b4099860a01ec1dd801f05660cd411386391a0d01ae1fd807a8093012403d850302b1012600e804900f6007c04c8663060a336c71e80ed07fe0f4471b8e2d0a8e07ec44487ff0a3e01ac98f40ed800e148c0a18497133d026600f825f00f6076c07689470cc6012466d82bf045602641ff841081db00740248173060a38bc70b838314c6487c11340d5857e2402024c07b003e097c02480ed03b609dc15d894705660fec2088503149221e47fb80d506d503b6024807b0206050c0ab82b30822007c683807b02ea140c1038335022203b4444415780f601240818143060a007c12f8175128e081c4798157095218a4785415782ea15d4777414389ea05a2081c01f000e148c28984cb24d1012603d801f04be1494004817326b20264197815d0936133458183d104e623cc0248103041a3392081c24702ae35ec00e85470205012603d8b0307f20ffc00f825f100e24ec48888f31fee21ac1d4804902863252139c01d00f60eec00f82b30ac6341c015833c82bb01ec292800926b2026419783f9003e097c003852302e649a42168273149209dc0ae836b20ba3fdc14d926d08da21ac43089e901bd0dae488888d020e247213bc01f04be05cc91a8e851cee12ac4a3415d803e097c12381570566251c2558d7282af007c6c040998a4a00248ea407b803e05cc03d815d04ee026491a82b306d6055c44a80f910e63fdc48b80d5848e360204cc2770132057406a801f071a133c15f8962871b05cc70b8a5907062abc48b4383848e353213bc07b003e09dc2b1815d0706336c1e28e2e8707007c1598ee9078a341a13bc09902ba1a8c1a284ff04ed02660ae807b003e02641c682b31dd20e0c683438d8132057403d8cdb1c5e0e0e1e483348133007c0ae84cd12c60afc00f815d099a0dac4b1807b0a4a0024216842f1c7a007c00480070c4225ac8cd905d013226c21b5c96302ba01ec08382bf04e622520aec523000e0e6406a815d09ee05a203dc0d5000e148c03d839906d605740b4436b80f60c0e003852309ee0e620b4c01f0a4a00242659359065d05760038523265901ee03d801f09ee133203dc009000e007c12f815d268624fc06a894702d2123427e832f0cc623cc03d822106d6100449d422182ea16ac68c4169803e097c0048525085e0b020aec01f04be055c4a38273057d055e00f84f9099903b6182801f1c7a18a4083890081ab088400f825f0012001c0ab827301da20e449f934301aa251c181894501ae198c479807b199503560048007003e097c1399343127e0354479807b1a0e336c2558cf881ab126c0048007003e097c139934302ea19a4198892701aa057400481751b6a07ac66483c50b1e36ca0aeca49026e21aa076c15704e6088400f800902d2126c11380ed06620c14134892d111e041c7178cdb078a158c351858f02b90cc60ba833081db089c0048525093610bc139801f060a09a41c182b319b6466c0764383844e0c14134849b04e6007c00481751dd2341c71e80ed020e09e444a858f078a158a113c01f1b620acc6f7416982ae09cc1108227199605a418189631136198c03d89008607007c39a41699996007c0ba83450ac6081c6f483cb02d1089e0ab82730442007c0ba8303099a144c2798941044e05848658333066a18a40fd82b319b50cd600f8e3705663c2a199c6e111fd0cc60b090ca8607055c139801f0a4a0024217884b113603548cd893284e714940048a31236a10ba0abc221003e133c18282770b0a46d40ab830b061e0afc425893312ee03641394277803e133c12f82770583251c15fc01f057627d471e42bb8db6007c4fc4277803e133c13b82b31dd23bd46f78d07094e04fc44d4277860a007c26781751c6238f46d88e2f19b612941348963113624cc03d81611405088600f80070a4608841cc84f7099509ce00f825f1bd2191c47d88f30ac60f2c665422790ea09a426a8a0a8443148c0038399072a12cc2e9896e8437001c4aa4213800e0c7c1198ff4841f10ac1fd899683b7007c53441d3876e469a073c4310d8d037e9548e34816f1404962408b803a3dba026c751003b0074199804d0bf101c623484ea809b117c00e83ec809715442c14047888e3e9200ec08b06620cd4767801d07b200e403882132471007605b80df003a011c1a2401d869a007419a808b009a06640738207100222b4169834b009504060e9831d2259037e1eb8071068e15e200ec01d01be195a025c5f70202026c64381a91959007600e8207016e0134400804b115a039c1a6833501160d2c080800f0ef620c2080cc13188e069460240e7869a0cd4045804d00e20ce40c18347030a0d2c1038ae509ce49fc4568801120a2424418852b001e311a025c0df009a01c42b98293069a23e440083f5069607440e6820f045205dc19c81871196417402581db121902de169834d016d007613980e7003a4d3c0cb40e786920b4c139808b01ce04040238420820301c419a8197116e1fe41048221057622a2073c34905a609c4139808b033a)) (q (ReplayFast.packedGroup 6 0x28c00f81751ade12541e3861d115e0d840d18bd8826705cc6ae411d82e6046c1248d5c823716e4033817304ba023408d824b1231046e03385b9011a04e402b817304ba046c08e843b086e10e412780670272028c24a81330c3104e60248525001210b425b8179085504ce02b89250cde20cc0338495065e13dc051876900f6245c48e84e90a46001c1cc85df02ce246c06c845d1bf20efc703411d921e24e42e0892e811b028c0048491011a0cbc224864b0c31046e03381750bda09e2046c04909220cbc25b844880cf015c024817500ce046c131830b04ea0c8c1498291079a054c197811d091e023208ec5250bae35f424780c302762b4c08e8305198e30a208ec1731d01046e033850500ce007c19784d10a4a12242f940678092007c004800700ce047499e812480cf019c083c7d30b95019e17380670a4a0024215801f09ee3e942634067809200240ba8007020e019c08d813b061a0c8c13a4107803e14942f9810702760c6c8e941078a4a17cc0248009000e0dbc08d409da5c23b6a02bc01f00ae19ac28284f70092007c0048007023a049417782bc80af027402b832f01930124004800709ee0c1c0924057891e007c18d8659063a015c29281730265027600f831b0cb20c7402b80490a4a05cc0aa832f091e04ca02bc495065e007c083865b027217340248009000e015c27c8155057a048c19c83b70275015e09c85cd020e007c32d8159013a028c03d80490012001c06482bd065a046c09d835503c2015c11a40c982ba125419781430272173452c80c882bb04e42e68107003e196c0ac8495065e0274051807b02ea1f6c3028367067215ec1db815d0036016410382350cca0cb20aec07b0092007c0048007004204ec5239043063e0af49944159892a0cbc0518049003e00240ba800702e614ec0e5831f06720edc15e813b265105261238d7a8193012400f8009000e0c1c064414380f60c0a02cc07b0092001c0a9809080af148c02c80570b01041e0248009000e041a09cc049003e00240038659020f0bbc171811b024613e456a4103860a33fc0fd8efe811b058c046891881d70c7c19282bc81af007c16e82bc811b058c4ba85bd12e501ee00f852502ea0e14046827900ce01ec08340d582e60b341824099803a3efa046c385003e149428080eb0be6199a03dc0490012001c27a8503024901ae291858102921e5a033caff003e0c7419182bc80930c14035822704d2019c024807b011a0eec0fb801f0a4a05d41c28fbb0ac60f741ea80eb092e41ec0b0407b80f604e4033850506a901ee18880678092001c081806b0092007c291809900f603542658901057e019c3d8856280cf012404c807b003e03542658901057e0ec423c80d700d605741dd8305028623fc7db89a9091a122c13281a5034620bc03389068287103c24788fc81ab01ec04c804904360f6c06a407b80d6026403d801f0a4a0cd42c381590a0203ac845814281af01ac00f817301ad05661dd844b003a01ac0ae8049003e148c3c0851f1ebe3e8420a82bf0f620d042b140998092007c29280090132076c024407b809205a403d815903b7174c1d84159803e05a403d80490a4a002404cc1db138610b4243821f013101ee0b4807b00d6012400f8523041e158c3d881db02b1083e10781688207025c2828102841f01ec035815d0092007c29283bb070a41c44bc873908aa1e7c10782b31e22422c075821b07b60562107c06b066a0eec00f8e3d0a8e16320acc2bf1301035e91a8e1680f701ac113804901ae0564197806b003e084c0b483bb00f6158c1a991e082d30124003821f012d01ee02480d702b20cbc035807b08ae174c0ae407b860a09a48d9813d009201ec0ac8007012e0e1400f85252116199a0b0c27902ad056602480070a0a140404b407b80f614140248ad501af001c1fe840a80f70124003808f046614d4817406b803e097c03580d7124e01ec0358049000e0564282866506aa025a06bc0d70091056603581398206012206bc21f01ad040e00f80070cd607a4564406b80d6040c09c850102d1050e28086668273007c12f8103124e01ee03d82fa820f03ac8454103803e01ac292830d160a422c051934880f7007c12f806b00921494004830504d2249c03d821f01ae076c4e182c081af001c081809680f7007c12f830504d2249c02480070a4601ec06b8399099613e410d810386120d5206bc175003e097c1828269124e09e403580490a4a0ec484580a309324d2418580d680f705d400f825f060a09a4493827900d601242928009085601ec1d88491211501ee0048525085e12cc02480070a460e5453884050ba60cba035c01f04be01ec479810309f613fc1aa830900d5040e244832f08120e14024800714e101ee03d804903ee001c2b78385012d02660038097051e04e203dc01f04be01ae4938b07003a007c0b98de91bde36fc2a38f811bd601ac00f8def1b62097c6f184a914ba251a035c525001226e2024c07b070a01ec03585030092040c04c8cda809305d403d806b040e140c024801f04be035c2d488f280d701ec0048525041e00740a1804902b201ec1dd801f04be132c03580d70ac6057422b89771132041c1a08e3d1ebe188c3c0415d803e38c41598ef481af002400380d7107101ae0ba807b02b201ac0ae816902c20cc42918007003e) (ReplayFast.packedGroup 6 0xb7e00e907285bb00745a142d1803a47da166c01d1ed90b0600e878a857f007493a42bd803a493215dc01d22750ac600e906e855f00743eb42a5803a494a14fc00720250a6e003900085270074850428f803a428a143c00720590a0600e867684ef007433a4273803a3dca137c01d1f5d08d600e8788846700747c34213803a1dfa106c01d0f05081e00e851e83d300743c04003803a000a0f0c00720cd076e003903482eb00747be414d800e3da2005c007001503be00e8f7881db001c7ea86050b6611a42f986610c5a4a6c13a40679c4e0074717806701da39a4711854b01de083472f40ef9c5e03bc734801d0346152c10340ef86c22fea076c0671c2e03bc7178175029a03b42a581db094a06940d0819f16a22d4c6a98e4104d63e8c12383e908aa0aac1579015077a0f04219831881db00747258e6104d6115493281a501da1d5c8208780829b38bc1a681e117e605345fe41e184d6084c0ab4175869605d40f4845503c107a600e854b228507860f0836117dd07862a581a303b70a840798d4e82eb07841b08bfc82bb0a9485c87cc81df385c033817501de38bc0f4801d0f021e247ad871904d6063c0d28d53212e39720accdb71b722a8c69a40ef80ce385c0ba8e2f01de396c72a814d8a9606940ac40ef800e019c70b81750b6202340ae85270a7e03bc0a68167206238141238a6682eb076c71782330a9605d2119c01d1cce09ac6ad8e5323ed076e00e8e2f0466396c2a581da8467001c00e85b10a4e0d8411941e183460782115c26b042306a4064416188aa1d6a0aec5d10e6a2172033ce3b1c5e385c033822b02c2001c00e840d1fe614fc3c08f5f02ba0d34108415d82ba2fb2115c0671c2e38bc1158235049f086c00e81691c7238cc3c481a50de245da11ac5b71caa137472c422b800e019c7f98e31088a18b44b84227811a38c2033c0671c75087e00e89a280cf385c717821f044e0d840334211961e0844716406780ce001c1158ff30a7e00742068781161e38b44d38e3684570d5c11a8067849e08ac0338bf4849f398c5fc854502b908d6003801d1fe608ce29f878117da3d6c107422782660d8400e822704662fe2113c34b03461324723822708aa04e2119c26b049245b42a48bf68457068c2644227803a2fe463c81a300523d8c88a421f9c62087c717422186c22fb210fc007003a26dc8b787811eb60d841078bec811b1194046421b800e3f4a109ce531c5d083e0d19114841b0694103c7890de22bd46ac41e98a9639840d281e181e6356a0edc26b153235420e6c029263d05e600e868282eb00743c4871904d638e484b8d4c82e716dc71841698a8a38d20b1c40d03624a9421882a714a105860b18e3880cf09ac0b0806682cf0694064416389ba38ca0b0cf77216105760d1815984d603220abc1a3019105361378db0829718dc8df8186828711640924139876e42a2099c007258d049635f85e6823b2afc9ab832c8237403c1464111803a0a1c31f839b216e171a081d30121e903ae22c826f256e3ef488940e3803a1b9c05240d7803a4c3429f86f481ab0074135909d0d0608fc37d8aab0309032600e89c68187001c29340b3803a4a4a058c48321b213dc1f040a7803a068c29640a3803a45b2050c1e704ae49ea046c48321b20d241fb834480f7007436c4073800e48ca037c1fb0b2101ae003934c80cf00742a28f8680b30d7c2f240498352112c2348dad1c3209a437e4021a09a1d6a00fc18f00371bec34c91da801f091c54b4009877211042a9899e800f006c1ad801b06b205cc0ba81cd001e006c289801f0012001c06a81e908dd003e00d807b000e07dc00784090125003e0fb80490042019c0358c2700de01cc106814b0036144c03d80070a461024200814d072a057c02c800e80e701ac680406f869e006a035c0490042019c00d8513003e044466583cd0cce19ac18e831f061a3fa40ab85eb0561019e00d85171f96465c14f82b080430084024c01b0802006c1e68409000e01ec2918395009207dc00d814d06a2088467b805f89c63402024c01d03ee006c03d8175000e148c0b981cd009210242008395079a05340538221199622d446088b906da162489d8cf4801f1fdc03d800f11f622ac3608c35078a30fa007c07b00e6210445c800f184d016600d817502e60c7418f80b31fd10126203801a80430d8c00dc01b00420f342088511233a012202bc26b04d23802024c049003e002400380c909ee3ed200dc021092e0cbc02c801b01e100860b9817500ce028c01080a11602007c07540218142019c00f8495065e0084058805f00ae181499e80670146028452a811b1afa0234061405f80f601240a9806f01c5015e03384950142028c0108619016214d402b801f0a4a05d40038523024a0af406b811d0cd20b8416f85db00be15fc19b82d100d6040a092c307014102c624a832f014601ec304861a8043019c24a80a10146015c01083610c3a02c4183811d803e149400382bd01ae0c9417082df0bb61d8c82140b180ce1254197811d014201ec024817501c602c431240a180ce012400480070266049424a80a082672b6c033411b80ce16e4046811a823b01240a983cc8237046c0338139023a35d40b985b904ba015c4928133028618fc03d80071af20ce489883b7073635cc633854b094a26fa0a1c17304ba))) (q (q (ReplayFast.packedGroup 6 0x462489840f3858203cc24b84cf0072323c25f81cf192a324c1768478899f03cc16084970072133a26bc5411929133e2a983051932190c13587190472091c633449781e60b0424b80270072154c18284cf0e161cfc23c8ef309ab091c268c26b06a1133e6ba8fb108f1125e16080f3099e009c99786ef081a1a9424b83a91dee091c1da44cf804e154c01c870b0c864cbc377840d060a0d8461580a50d4a3c0a24bcd77092e35e2265cbcf077e3682264c73d21e911e625f85b70b42002413d42c188f20b0423b848799fa0ea465d42c188f203cc2438477099211dc385873f058210ec23b83a91af50b062a98eeb097e16dc21c8d771df60b04218827a890f03cc23c8486899332441d48c66898f15343434497834a4952243c477092e121c77c849987964c7224bc70b0ebe154c248c3ab067210c498e8105820a104a246c73f21e911e62a9847908ee0c140bc8d050e2e09ac990447986c2154c1828477091a2eac64c81a302f211e2246c3610aa60c1423b83350df6030c2d78491091900261d383ab097e125c0028008892f20448e844939de6272c778448b9de63e5c777443380b629c2079c43305a603ca232c553087903ce21989af08ee03cc2a9848b265e1bec269848d018616cc2488465177512462328c271f2e30aa246cc291a060efc783448b869a10ca243c1a508764cbc64a8119229d11e637d911488ef009c0158c5e88df0eb4069861088db150411a446b9f060af2232c249043d10ce2198ed1034a154c06182ef0b5e3b642648ed688bb16cc10d44338aa60c142198553095a0ebc76b8ed91da609241358a81014510f61d6913907021a2a219ced5086610f422e846501e511a61358fd688cb1034352445d88ba33dc1df846186c2307222ec02700563182223cdf30876333221ec2dd1da510ee01582e28873135c24143078cda0c6c1838a848867009c64540f381e616fc217c34b1d9d03ce21785bf1d9e26bc17784331a42348c0d280f3198110ce1778553018616bc0fd843322c21bec015817888673d347a5826b1f2e3e4485843bf83460efc8a6442f8b7e3bba211c029235110861658b0c883b152420e43d184da0f4220ec3c307e905a62d6816888230e6c86c440f84da028a0ffc4550ec105a630292e482b305641c6408d9ee202ca024c049011a38bc70b81ff1c2e16cc10d8168877309b4077408d811a01247178e1703ff394c1fb4173a242215a046c0491c5e02340b98e3b1c2e07fc0b442ed8e7a0a320ffce17026610345878d4d1c724084856859c82e738ec71781731c2e01240b4c16907ed05ce1a680492616023470b8d4d1c723dc45f68437069638cc3ec82ec811b023471d8e171b62353412386e2811b38b47188e2f0092385c0b9808d02d20ee20b9c173043506f60ff81bc881700b4010c0212351101612483ff82f228621fed04d22890fe6116907a87ef0f846a643f5a0d6437c8d443ed943e475a12bc25721790fa611a86f104663ddc50e43e1848e02ca1eac02d01150ee611a86f104663ddc50e8e3884430f0c928416f8daa215a0acc2630145019e12382cc8093389c02482211c5e05bc0338e171ca605640d282131f060e3c3ee8d5682b33974730854b094a051c6a9406780ce38bc1dc8e170b66086c0b4815887730884719424f8046022a0b7c067044238cc70b85ad018614fc0acc1a5071e3532032c77703d10126718822100ce38bc032824f1ca601240b781591c6505be71083d50b6a0ee2024ce2f1ca601240b781599c5e394c0ac416f97e6029c6a940498b6a387c5f481a9009207a4064877704c605ba127c06500ce08847178e170b6a093a0acc1a502b10f5e378823487ab37146a4826905a1056610980c91f0609a40ac40718de2475a032c06700e208841eb83d500ca16d41d1c5550185095e7af81e880cb29bc00590d9088a16d406183b70ae201642ed85d524b2119c12b83a309060c6c192806509f2072c10289e287ab0f542da8511099a11821ebc067044211142da80c3044e0f5486c840107ca119c2f243d58ab24362113c5b508c2181c35540718442019c71783d500e239541138e59069a2fc417686f123ae395a038c07100cd0f5670e85b5011a36b471080c304d214fc1688d4887730d6c0008441065e13dc32542219c2e0f54717806707720f5c7298e390492084c1108f8314810f5e1dc834b07ae38b20a0c17902810f5e30285ad1c7a38dc6a684a50786091c7d9844b0be6098c39b853c877316cc10d8169069638b40f483b91c6d0f560338e311c2e0f5c1ee8e2f1ca60f521eec5b5018611140f387d113fe0ce21ebce2f0b66086c0b48e171c62027c1eac2331b623ddc42d8e3887a3091c051409f888a027c3e843cd9f3a431431343c1848e08e21dfc1790df50ee61e18736876b075c166401d8e6e07a200bc01d002d001e0039008875300742764395803a27921c7c01d0a590e3600e85e286fb007421e436f803a2a4a1b5c01d07690cae00e832a813f001c04f4363803a204a1aac01d13b101fe00e807e86a7007423b4351803a42721a7c01d13a50cf600e8680866f00745324335803a462a08ac00702290cce003900c8663007497d4319803a487a186c01d22810c260039022860b001c7ea4303803a4afa17dc01d24290bbe003921085cf007437a42e3803a463a170c01d2521) (ReplayFast.packedGroup 6 0x38c1438c8c888f3ddc15843f58df23ddc7ff9100879310ec1e4824704920fd498a84ad1b290fd61fa834d0a3d10ee0bc86fb00060f2412482350a7e0c1421d84ad1e8d10ee88a81a30931076616581d90e120ad2215c2390476099c21043c982f21c5c30f82cd072a08e411d81a1033e099c16582b516da2dc438f437b863237920c5ced703623b4a0b1c7750425039e35083d48107020c07180e70316132a073c02b087605e437d80e702c63be20fdc4a7005e01561e18054831700bc24340e787522aa469d40838106039c32f8d01005e0f0c98e40ed8e7e438a041c0e7010600bc0c4818b199605e438b885b03f6343c21580ed1a5d07ee01780a8831700bc0b18de9088e35ea0b1c3a50f4607ec1e485490b25039e07180e719f203ce2318ee28107020c07180f30316058c67d802f00061d24253816108fa063469890551a5506361e189ce831733e40b1c02b00061cfc87181631db903ce07180e701e6062c0d1834b005e05e437d8d0b0d8e44542188d13067213dc556418b86960d845de40f381c6039c079834b005e0a0434a80030e9205e437d81a31d9e129c363843106720e6c0c6837a81e70d2c23040e781ce0d2c68440e780561264006834b0315020e07180e7010603cc67c802f083a3402215cd3109aa3312079c08301c603cc0d1842b099600bc0bc86ef0df62bd465c8aa91985132e65f8ccf0de6345a079c08301e62ef45d9834b17821bcc5da40f3810603cc265834d197a34340d28af50de2475c68744cb805e0d2c0548d0e88570d2c67b40f381c633e4041c0f3010600ac1408f5b0856068c1df84cb15520ea46a044cb82f21bbc57a84ca885700ac1408f5b18462aa41d48bc487eb0efc1718c3a81e703cc073842b078a00ac2db849307e910ae041802b01c610ac1df8ee28857038c60f418b985e0efc78c40f38696020c0158ed5077e3072041c51b0056039c2db82811eb60d8407983c50ec20fd42258549085610c40418da115523502041c02b02f21bbc140869f04de3ddc358824715ea03441a8823b01f2062c0414447848e0c62079c02b05023d6c2db852701e6111c1a68f2315520ea469e444780560a047ad82bf0e9242cc34684470936163a079c02b05023d6c0798aa907523512079cf271c1603cc22585188a4f0a047ad826b1f2e44541a881a5048e3682292d2d30115148e12383508a3f3c641718f148a37038c015836108e514166f0885b1dc913d66b984d51dcd13ce76a8357184d12667668357183d039e24c8cfb01ce038c24c865f1db9126607380e3093233e427984f509ef16cc24944f5805e29ea279ccf9005e129c0b08d048933039c24c865f01c610ea239c4731dc5126607180e70cbe058a231c02b0931058e0b18ae31dc20a3498a84f915c61efc22a846282c72b8c38b80f70a9e058c18284f282c7058c952864d1dce0a9c83b906c892714fc06144798c9235ca073c0e301ce4ab423c80e31dba45fc776447981c6039c2a792ad095a0c1423c40e781c613d40738cf901c61bac27040e78926039c0718cf909eb13d427b802b00061d24071843b147e45fc77f443b9dbe10ec77144f781c60d2c27b44f9860a3b9a27bc02b00061d247668a3f1da913d624980e3076e0ce421886c708ba00ac9978717026613ca073c3b701cd13ce77389cb1dc9039e07383388927038c07b803d001511e60bc8717092511ce1718ede841f3cbc1078c3688c709ac2f34335848e118a071c5bf01c500262db84bf0aa600142d0839900120e1421340f384d20b82071c0f301c639e216ad20d04ed03ce16a914b075a03cc16a8b41098a452c19a80e30072323c0e78eed03ae378c13490fb227a3bac181c1a306c23082079c5bf01c603cc181855f1c610c0e07182d5098a2d048a5833519f6323c6f1826906063bba19ac0bf0a350b5607980e30b7e38c2071c0e30abe0b5203ac45704d201d2176c1a900990b561768e1705da038c2a983ad0d160ebc256849b1c6a38e416a8d4c81c711cc07183351682452c1dd8e7f075639f42a084a11b7d11ce07183351682145473a433585da385c071c4f32296038c1d58b4107760cd46498c9518d611a62a084a0866b038c279914b075607bc19a89af0072154c182840d031209e4239847903ae11a422b8269159d11a669d84691bd911e678184791af1038e19a89af09e6452c1d587050736322c76a8ed30a82038c1528c1d06c23b42279c2ed066a10343528d4d1c6a27f4123817f1f064a5c10944e984d61d9a19ac33509d213cc8a583ab18be324c2a983051932115416b8c9489e70bb463a84e9866a13a48a5803b075613cc0128cff0aa60c1468284cf051a3402279cb41077641ac22a845709db154c275c3051bd913a619a82ed19b6009424bc0030e7e2bdc838433585da0cd45a084970a2a322a24bcb410a2a33dc6ef826906063b52232c51516810cd666d8c75066a1bec71b8f9705de38ea176c46505da125c232803901e631f4013870b02f21cfc1608e7d06aa39fa24bc49708c9139e090833888cb11940798e7f01e6137499786fb19ca3e5c1778e8289bb009c0158c5a899f3e8439e84551349125e4d780f31ce90bb62a9846e81e703cc2a9846f05d911e612389aa85db03cc01a855301ee0eb489c83fb03e20bb405dc2c31ef602ea176c553075a1a2c25c80588583)) (q (ReplayFast.packedGroup 6 0x15e67738029193115d60148c848ae74a2c1374571841a1b340854099835202622b7c26d0146419415745098a123b920e0c1c10305157e27080488abb067402645598a923d4a2a6c3e11af114f6013808a8a77150c17345398aa238d229bc31d0cd514d60128c748a5b0094642452b830a47a4306825a8a4f009404542a583ae0a92291c00923a1147e0bc86ef0e2e3ffc50a451b8a8e341a28cc6a10a0f0f846b94505848e036a214c44b085113e61f08d3a89ef091c01582b3028104069ad8101033113d613584f3819243e405144eb856605d226ac26b1f1d134626890f922290aee15d819d030a08fc18c44cb8946022a264c185225e061a25ac0e5002d128e2a4854b1e1512662a58f10891716d40614461805200b462f40e786d2039a170c26d05c110ee2208506874311041d044178b5a49c2138c3ab07a501e61388078844b0c9411242278886089a1dfc02f25ad03ee26080fa80970eac0254217882e085a14cc54b053100660bb801882cb05944f843a98c4e09ba1bdc34b1d550d5e13685228607152c2a48eca85270f8465d420f8a8a0c0a03ac01900ea038c73b407580ea083a11bc5491cfd083e00c8dbe80eb01d4198820f069a08da132c73b1ebe1aec2f74237803239d2107c20f00323572107c20f04c9031e14980c7046d099600c8c00841f006400d8dbe80eb006473c401b835209a400d90e0803301d407182651dbe0ea4132807500320d5c1bd80bf041e107477c43a984ca01d400c835706f600dc05f8d770752083e014820e86f7099403a80e3009200bc6bb824706f50d5e1328356875309bc35d82770d5a449c21891110896091c26880d108c202fc6f986351c150996132843b1a75099613282e30751099621d8d3b00ea038c1df843b04ca038c245922b0091122e01783a8887701d407183bf0876069415d86f30032020e0148082887701d407183bf0de6069415d8265005e3ea2008c0e500210d5e13280751dd50996132835706620d5c132807504d210ec0d286f32572032221dc2691aee3b445a3834d141910be1fd85a686af09941ab81a51a764b4c1c7435780ea3792181cf9f2172455a132c07501c60efa10fc0291921083e0a68c90812b025485c86c683f302ac545417388aa05ca0c6c73d091501ee1a58d8480eb083c03a81f901c601ec0c68049017e06347d48de304d20c0c5a3418d805e1c2c39f848b1bd20aec0d18361184d01ee107807503f20064034807b06621e840c6861f1a762cfc21d826480f7063430f870b00f60cc423e8ded20aa379a0c6c02f0d8e129c0b0870b08621d241b08339031a0e6c04a853f1af60c14123821f1855083e0fc834b01c6083c02480bf06c20d5a107c07501c6083c01783cf07931a84045420f80ea10bc1a583c9041d122e1e1907087931b1c21881b106720f2455644879ee2028a03ac0e306c201d2239d31f0e2d042608484a288c3049c13490f714ed095e2a48256887714fc04f84ea86630cc482443579d9e377c7668c1d034609a40c786fb0df21a247d08f77090e11f44e58357223101d66b98c1f048e029c25a8074884300a463541f983f200641bbc0370015099612382130466028c7c18f7704ce099457a817f0476067c21041f981c601241bb843b01c600640fc802f083a1c2c1e7847d1dfd07e66b9824706c2307c0fc821e8877038c1a580491d9a00bc0548ed486ef0ddc07180491dba00bc0548eee88572bec31d43c98a921514794437781c601241bb842b094e00bc107870b02c21d2423e818d0791083e0178003265e1bec38b83610696121c2ef89cb041d10ae071804906ee00bc07186c7000610c43a481b1094e00bc35083f5a1d20dfa1bbc0e30092006407181f901c6022c29f830509e907e601381f886af10c40c541fd84922b120fcc14d1919020e0a68c6680eb14fc27c4019803201d465d8ccb0de633f203ac01901c6020c0248075017e07e46608d1519a2091c92f831883f300641a581fd19ed006607181f9003200b41df401981c600640fcc0e30106012403a81f9017e0d5c0168edc86af02fc0bc86fb245642cc77741f981c60d5c016834b03f23b321bac0251919006600c847286af038c04181f906ae10ea03ac0e300ea28ec17bc08b05c7008c00541fd81c6020c67c81fd05c6412466542e38a7e0c1468241fd8c3e01ec150809f86ee0dd47d6407b84d605e426886fb0e2e090c88a81911f12067c04582f7056a15240fe870d0e4101d603d80e30106012404f8075077e00b43b0844b22223bac1718eee877f3b7c6b986f31bc101d603d865f01c601ec03a8de0813f038c041804900f607e41df865f01c63b9c18293151dba0f2c39b809f0e2614121dfc5df077e0e943b086fb0896444424543bf87ea3e5c77141f983f2197c1df43c99e1216cc10d8efe877f3b9c182853f262a00761e5801c83f31154264826b0f7e179a03dc3bf07920066041802d074a1bec38b81f90006187c00c846108ba01ec24c824921620b341ca8265033e06945bd842a893311f4780407b80f612b2230c32b1e1107e630f826b09a244547c481910486067c0d281f9056a00645bd871d1f090efe1e48357805a0e9437d846109320d5c1df807b06090efe61583bf1e1112660168003090f3b642d9821b08fa3b4a230d1151f2e068c27943c981c6020c02483c9004a) (q (ReplayFast.packedGroup 6 0x169438b850483f73ba40fd8f0a8bc73d4c28345e188ae1e1210bc21701d1175e00185bd804e326a294c76d1dd9145e95785848a27115c11984a11f3a2272229d1b1256d0fbe93e8efe871b3bfc93e83e11af50c9e1f08d708507145c22442458a8e38f2087c039012e02440878392846300e428983db224903ae0d480ea818b0f641a682d3029d01d603c84b700ea0d3426e407580ea03141958ce4843b0a0c11891e0818b01d426e80c5071a091473b84d305a6119410e808b0a8205e473e8e811cf60c9c22e8e82871b0d2c26e42459cee038c7354075818a13744d7807500920fbc2948e7680eb137406281591cd60d2c03a8e7a82b3300426e80c5135e0fbc07b80690c3e16f42a48d5d069636fc73d815908ba4c2c74182d91d01056673d80e51cfa0d540ac838d046a1af412282630e3208f495b80dd08a61c8a2dec9af1ced168e21b8a948a5701e425b40c580f2031425bc45f1ce90fbe2c38e90818b39e40628e8509ba12dc02483ef1ced12de1698e171aba0acc25485470a56042c63e444d84d208420a3c7d103ce196a062c079028e0312205c3490899051e1a68e74818b031426e8d5d180239ac1a58dbf003639ea062c4dd096e0d8c06285871d0a102c67240c589ba12dc1b483630b0e35747428c01094a36fc010802918fa051c74080c50aaa4c642d18e82818b0d1c1db833908621ca48f8918d0eae3a0c22c80c4896f12dc73b803b00f239d431582d318fa33942de8e7c8ba7165450744dd80f239d225bce7700f212dc1698e74896f39d41ec8347069a0d140b5860308e10d062da80bf000211041a08ab1096e0d64197434188ce0d0210ec4dd043a31c22e7c26d0be117361e182888b7b15042934289894a0a2485c8f9e8847129421145a1a2621aa4138840707cd02060128080825f0f0c09741b388b606ca2c9c3cb20d513ae22590a687d700ec262860086830d644d040799cfe01e42718e768103026c0408280852b00a463e40799cfe01e42a883ab052a458c27582c51c2e0c5401c846319c90b161d585510b6e0b141d0851308750c562149131039e09c420386f706ba021c8dd8196852b357403c855109d639e409a8e8326323a041bc8e85086e28149919131077619e46df413588aa0eac18a412980720ec49444125a31217a2070c3ad2606460c7d285e9091e0ec203cce7d1aba01e41d680e11d0243647d28e7908623e6c6df40e1875a00d42a0824b05621e1c0708e790b423a1431f85c708623e92070c1470b2e126c74285530d1501e66ae8e7d0a820a547408129026a01e2050c2b3068101e673c84eb06c230046ae833b01c236fc22b81251d06076c03c80a0824b09b409240e19cf213ac9838d5d086236fc90587571d321ee473c83611802039422b80e120f2098c0b48e82826b31f42e08592825339f46ae82951d0239ec2ca85bd18fa357453785c11c2e04d409483eb1d0a002439943eb8c3e0acc12f91b714a50a562a0817504960ac41038f9d0f0e1cf42e68e790b7e3a1491a863f1c2e171c05f84c108620fac14a45cd9f2636fa275ce6b1cfe038c1b184ea8b9709a4539845704c9170605f84c110b913ae0718e851aba13ac73c85c1075e31f42e58e17246a0d022e5c03b2262073c1dd849b238236fa2e0c4eb0b7b39e473e811b1b7d165e21b91f289d735740718e850b2e15441d5842922c63a042758e168b2f357473e83550e7a16f474085b1088a09ec7d284c10b2d16f616882691b7d16a61ed8a9c8b2f31f42c9c53d1c2d14c600284d98d4a137a214c3ab21b10c5619c8431062a0cfa1b1ce850a8e39fa1a0c4a906c50a56260878d22c60eec14a8429068112c61dd931c80e3022c01683f3069201c42268cfc80e30fcc1a484b1005a01c4226d18d0b2d01c60d78cbb232a01c4374844d19a912c61a6845187c22f2a1f9c34b060600641f9854b1e22152c00c826b08a2068c4e48d8088a300641a68c2c87eb47c4252843107e90fce1f98303069a11440d184d91b4a12c470544d982ce0e3c1348d4488a3313c0d2838f17ad0fce181826b02ae0c0c1a68c23090a2f2a181c3031d660c0c54383e11afe0c0e1a585bd0b52164c1f98303048e0e3c05181af04da37621f9c5bd0b52164c1818587040e07a434c8fa10eee35bc8a2845108b229846b6914508961f342528345077614c4297828909b20fcc35345bd8b5217042de414384da050a2e0c4a307c116f62d484a30b52161c6c084a50b4634ea2d4c5bd0b52164c1a5932b071e06bc75545bd9ad216a62d482470b0e02cc50f853f0a921edc2568f07086e42ac1a58ef88b530d2c2d445bb8052319a2d4cd770b2606bc2d48249143e1e4c88245a98b2606bc6be930b1af201346bd45938b7616a42c38247069a303c2c98a1f086e1edc855834b184516ee1a68bcb048e0e3c051819d04c6066460745a9869a2f2a205c4a50815169e136911a8b4b00bc997459d80522eaa2c9c54b0e9e30a49858c2c8b0f117c73c845f0b0e3aa422f834d184235d41238aef1bc51646123836e8b1f35d42c6c24707fd161e22f8e7908be4b3c2c2407180e246522c2c3e11ae9160e12391008b030f84633457f943e1eda0a9c03708be0d14048815308e114de38c92fe8a571b3410643ef8a960fba265c02f09950f1e24a8537078e14aa29bc5370c3915ee0bc86ef20b1) (ReplayFast.packedGroup 6 0xe7c37787170f361a6c7e38241048605ec2b3804f033a06ac0cc819704c607dc11e807d05f203e40b2410183ae04041318fd717950ba62a7834707560c84247831485c70edc1ae937e85c30d6c326804a83f7026c16a412f8756452a080c1010335038609780e11cea0b846728e77065639fa070c12f03f633dc171800509be03847694221800a44e41d68381072d03861b480e11db22a0411041fb88be0d2c17081fb05d214fc1b5c0710a0d0ba630f931b22b60fcc9468edf1dce15dc6f042e1800a0ba210fc45905c104be239821f025e33dc171cd710ab63b32097c2e3197635cc0168405069604ba171c2e30b19087e10f8cf700d6322c0129307080a3b5a17bc025191d087e169846505ee336c10f8cba85ef11941698553095a0bdc37684051af90c563a3892a85ef0ba4011858c85d3154c28a8740843f11dc2c6412f83120c0c038845d0a7e151498c8f0081c30bbc766408d804203842df8079011a02fc024812f005e4c7c27186ef0e2e087a097c02100aa03842df808d20aa1a842838078811b008407080790b7e0234024812f005e008498f86ef0e2e107410fc6d31af504be02a802101c216fc03c808d009216d46b98247029a086c0988c8d076a3b82046c05501c201e401085b5043600842df86a1224e1114046410f848e0daa070c055004216d408789e10a7e01e4070821f004202fc02483e11af604bc6b9421f81c23c2c2718ee881c3015401085b5021e278429f807901c2087c1f0853d18cd087e05f83f6821f0c240de82f680ab008402a83cf021e087c01083690d4202fc2af42bd87ae416210fc02100aa16dc087836906ee012424984e080ab015408783690042117c15e80bf0092087c96d8ed9044335c41e88dde843f00bc11082e90e2e087c2828d7e84433c2c78882211bdd0ba6017931e857b043c1b4837709960122087c021021e0f3c010845f021e0af42f182e8857b00842df82bc860f4a8c6f442bd804200e418a410f8042117c08782bd05d20fbc77042bd8b72008401c830700420c2422f84dd017e09240f382350e320f846c080db1a99043e0878ee5004200e415e83078b6e154c25f839907b60c1a15ec02108be0af40f383e11af90af603c8e8e821f008422f810f057a0ba42378f411b2237f412386a1081d11be010845f05d20fbe77390371ae60f446f042e980f23a1a15ec5bf0041087e28282b3221234ea0f3cfab07dd043e08780210b620e8a087c021021e16c422280c321b20e1c1748482821f00e4222835d1f4a0d841d8818d0726043c24184ff12dd06361ac86f680ab14ac010c18d004205cc22e81e708e60fcc02a41e7804205cc22e8473004201544d7817326163b9c7728249143e1edc6b9843721560d2c76f418d80aa00844d781fa815b02b4902417380aa0d1c0b9918d147905ce02a802108e626bc1f9851882c33b7c33e8c1e80ab058402a81e71d9e00840b9837905de3bbc7768edd031a0a320b9c0211dde3bcc0b98edd259e087c15e8ef10492103c27c42bd9dda4b24010421f9dba0a3439e86131bc505ce2a986c51de20924298846f1dda1db48b282bc82c313740b9821f1daa0584766421f804212e41bc84a725420cc4773821f1ae5145e946915a8a2716ec6b944b98d42129e19384f882e71374010855302e63b54352846f1da61c1415e8f83262205fa0b9c0550042154c98d84dd0d4a05cc97e855308de099412384a70a823c2464a863108aa009c0bf86ef0d3a3e842c38f6a894f154c2378f031926115453541738aa64c6c00282070e7a0f840b98d7e84cb154c00284a7071a2d0497e83bb048e29f422b8a7f154e0994378826d02fe3c0c0eb8c98894f154c00282070a261cf40b98dec864f403c103417382e6447c24d83bb2511015602a81e726063bbc76e85490b09015602a93031d9a145c76a81618a920c9a02ad303004212e42f2837708ba012401784a700aa058478445e58972008422e84b900f24c0c77385e5004111e68ad8479251917962a7861f1ae6091c8ad928d20364a0a25cc0792606146435083e1040e05342dd8178825312e4094404b80962b9410545cd95123bba2d2ceef1aea2a241f044d789ae324a2c3c4150736126c8d1451780ea3a32223cc250a82309a1c6ce370a8238d20acd2af0115045e7778ef51aea38c477684470a09008608b80210a2d045e0108e78818b045c1c9402180420e3406281bd02b217940ac8021071a03142f1415980420e341a680c102b239fa2bec0751d4503161a383d924720314301848921e50e3626e838d037a0c9c2be838d037a13742f19049037a17346f4457d9db60e340de8f0b1dd237bc22b811b14f642a47828029076e326a2a6c53f0b4a15f471b438d89ba161c352838d1ae24b641f0438d871a151c2a685a5823613e22c3cedb1e1637bc352811b1e09087e123826d13a208e20fdc5871db9079e03c8e88837f087c76f41bd89463d4a041d2ef037a06fc0f3832c804300842d28d74804316940fd83091ae6360425184a5010600822d2c1fb061211cc2d284a30bcb0d2c03845a59ea60f82239c0751cfd07ee0fd8ecf03f63b6c9818ecd094a35c473a83770092158c28287170da2042c0a68c8a83f74c0c1bb804903f639e476e8d751dea00bc239850483f70ddc981804900f207ec25485e3005e169402a8d7a8b4b))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6983803e80a74c6477e4043808614fc30f85b90a2d010e021802522962d04262853f263202dc0298541075a3252029c3ad1925010e5a0853f098a00ec93480f706764c6405b83e704a2140c08c83eb04ca2a2201fc053007e010c6818cf907d2152c68383cf0dd5014e007805300c600fc05a8249005a03dc19d816f074a0b341ca83510a961c5c009821504fe1d847bf844b05960bd48888148816b003c0298063007e010c01680bf016a0e942848856816b10747834053807e010c007805302020094646829f00c5014e0218ee4807f00fc67d803f199600fc0078043066233e201fc0b5007e014c124806301ee048401683a5059a0e541a883d50e2e08542a585451efe0bd40ec4121816a014c1248043001e3b746f0845702c20b8c77082d71dc502d6029800f0086018c05a824901ee0cec090802d074a0b341ca83510e2e085413f8f7f05ea0b2c00983d50a9605265c98b0c824332340128101a63e3e2a05ac61f049203dc19d8101016a0de42a7861f191a3b74773802508f102d630f824901ee0cec05a8101805a0e94166839506a21c5c3da821504fe3dfc16582f500260ad438e85c30e4d02d61248c8d01da3b82029c053001e010c05a8ee5005a0f147788f0f0a1226d205ac0b5076e0de477886411e1902d67728f01074a0a347834053801e010c0298ef11dca3c3c64b8509078a108a029cc2900a60de47788ee503fe3c32029cf01192e0b7c1ce8ee48087018c01d800f0676010c3d580fb0b4209740f78053049a080c2e48acd1a06021667f863f1a0d014e0318043001e0cec01d87ab0b42014c07d8085192600942024085849203ec3d580ed1936150c1f4405381f63dc464b80ed1e01010e042800f0676018c01d814900a6168467f800f00c6052419d803b00a616840428d0304921ea4683863f020207bc62f8203059a17242b58acd0086096405a89c4810b003c19d80630076052402985a1010a3bb400780630292014c19d803b0b42021477882490e4a04040f78c8f0eda026c2e489c5159a096405a4085801e0cec031803b0292014c2d08085049204840b48101192505a601283fe82430214007806302920404007824901da014c64d812118cd0216007833b00c600ec0a480530b423c040428101192d021601281d71ee20b32029c03b0aa613148a581cf075a014c6818cfb19fe317c1018249158e02140bf82a70de218ec32185b31a09014e01d84c5039e452c1d6839b02d23bb46478ef10eda014c124901082d300ec26281cf22960eb41cd8b41077607cc1248169192600940408351072a07dc13191e482d300ec26281cf22960e6c1d685530c3e0b7c0b4828d099e07820f9cc9705be3c020a4cbbb0292308401d81f30ac22f2c6148c25024230b20f9c1f303f61e6404541fb985a150c0fd8003004a2ec20fdc73f058230920f9c1f32566022c10380250e7a0b045d741f3851a1e6498f4149807613148a581cf075a30a45dd8c2517560924076c025076902ee218832080cf02ec51a82c280c7019c66d8067001e018c02f8cf880c7019c03180ed01e6341c0a485471a01052611a87190a0a32ea079c553097e10e2076c06300ce003c67d807180e2341c0768cff0aa204d498c8d0481db12a4159854303e634142d68d01079a0ac2038c0ed04a2340467f847705b9018e007806701e6340c12480711a0e0acc19e81fd004611dc0ea83ad00c6102405d40718aa60b1403840f399f6340c12480f31a0e0acc3e1833d08623e9423b40f38492154c076807180e233fa076c13506f23412038c37d087a317a033c00f00ce01240fd80ed057e1d240158071057e1d2401580f3078a1f2c2088b2881db003c0338049057e1d2401580ed00e30524038858d1b01052677484f71ae503b60a482bf01d905260a48ee283f7003c03381fb009109ce0de808a84832b8c57041498c3e00ac045853f0a923b7498d84791dcd019e120814904e602cc2148d4d0a6a27bc03342738482003c71c8e37079609248a88a188483052400781fb005602cc2148463023335ec64a824702320b320f0cc9b060a32620b4ceff05be32520a4c00f03c205241208e31001e35341238e3702d214d403585611f4a09441108e350862153471e416986760dbc1a885931c66098c587930702d238ea120c1491c62052471b8d4d1c7210dc4528db0829307ec231814915c61c5c06d93071e1507ee57187170dde3dc450a41e197da00ac2c68bca821f10c408741ab88ae0b5a070c1af009901c61e2859e801f11cc0078cf701c2003c03892db07aa3b320bdc46b05b50486123857f0b2d02ce2228fa480e301c400780e11ae20ebc76d824725c202ca07dc3ad098203ec1c285e8820304847d24071801e038464592d90a4d003e070800f069601c4683817b19f101c6680807106960b4c10e80f9145e33f410182bc80e30d345dd404f804a07ea007c34b009e0d3407081890202003c181802d00e2101429f93190a11003e0d58ee11dbe078464683b7067210c40d78de11ae6039400741e1804a147a0d5cc1f185a05ee2a580708203013c070855713660daa027c34b01c2013c080416583ce022a080c21d01f20b4c64981e70a4d03e62a883ab0642082c0f083d2809f03841a6804f05a6160403ec5431969013e01281d7020216342bd809b05be05e413982cd0b16) (ReplayFast.packedGroup 6 0x16b46f482ed1bca18141ae835904fe0ce439483b109760e4a13fc425206507260c48d751d9e378c13481af01ca08447c786bd052e3bac7798109882e072408441db9dda3b4c6bc82931bcd04ce00e80d50203022c29f81db0231022600e80890b6211144de90d9017e10940f085db057605e411f8def1b621c5c06d408981120a8c2dd80291936322c6478c6b094a09a42f04089803a26cc15d80030ebe1d246f380891936323c1fa8c8c811337bc6f080891bc503a6074908b072502862888489099a120a00ec133003a322c050802300e207840ec8c6b035e1cf4539829b191d028605b808a80e315441d584da808714fc0ed8100803b00745378429001606f405f8286803b00740118029054900762dc80030116035439f853f003a01c40ed8ed91e220404050804304fd0a9626c82a39dba3b346b98de1052709a422b86b7035d0a3e134828e850f0784045427f9c72076c71d41cd98d607346f0424199f6090468242598052073418c825905f509de0ec808a84cb0b9c63542598df6461a128c2e71bc1093695e8cca849307740c142459dfa30ac68283131e11090629b8642844300d410a42179da6151476641298a2204a210ac5530545082e15d8dec8407138c6f441ff820638c20fec5cd0206012a0fdc2990f76036a0f9c2e71bbd0196032852e83c304c41df8e2e83b311841ba8cf883af061c0c284c9095e048a0eac2e71995073e29b8efc835f1bec38b875c822306140c1823f03aa04420b4c2e71bc503a62d680e880e705a403941ad806244a20d5c5751d4d05f61a3860282e705dc1f94169805614d20b0c0211cd90236046800e80ab0154007415982e6003a010c021001d0526138834b002b478400a83250cb1000605f8000828f01d46e4413588be33da08dc4290aa20eac19c83d3080e0e8204fd049013e285c1b889ac822f3bbc2718edc820b091471b410189323b9a03ccdef0a86379a025cf030a823c2200ac20b080e012a007c00f002a01e2073cc8d0a92325203ec07d192502a628d8d0080e335fc0ed8d7c80db148c27e843a80c7000c246405f86b6039a019c003263a1d7c0824015802a003c036805e802b01b4019801500e233e200ac06d002a0d84019806306b6039c67c4063802a00cc036800f06c202a486c839b19f202d410380b300c611dc98f40a980da02a405acadf1a0101b6007865f00d901c605f833280db003c00a803300da01c405f932700464c7c3da8207017e4c9c01189bd06c20d6c073853f1ea64c6c88884c3224e16dc6b98ee7085610c412383570c7a171c6ff4071801e00541b0803300da0d6c07380b500920afc11a8f530f9601c2073c2c50852012c32c91e304e101c6024808b15c61c5c377855700e23d145d28ba11e7209247bf90b1035a036c0be82ad055209fc263407188c60122036c00f006601b405f8333264e008c1e4406d80da081c11a82bf15ee4542036c38d04824bf2019c07119f6003c019807100d902a61f48d0280e3003c0198071259e05ba029c0531df501c6073802d00060f1439f911f005a02a404584a306f23c22019c03319f601c4019800f19f200fc67f8d010236332a038c03300e233e403582210a7e0a4a038c03319f600cc67c8cdb08ee003c98f80710dde1c5c50e8d0280e711dc66d406399ba316467082a519bd00ce007806300e6040476e803309be1692080c101022e0edc19c84311dc622946f041179dc6378408d8ee082030a1c1108fa50a7e10c47cd84f880e7018c00780730ac201242318f35016a09dc35680030ebe4c7c38b83b7067210c42b0804908c60cd46c94073801e018c039810100923ccc79a92ad05b9040603582210aa6045a039c073009200ac1e44073875a0ce42188073005638d43e48e3680e7000c3af8413093612c42f44063801e00540318073007e3b7401f8375020101ce09a8073026a0bdc09a80630666003c07b931f00061bbc39f852902fe41c412383cb1aa904d6031800f026a0f240128ca918da046c6554135801e04d40128c9318d606ac64a4135800600ec045853f154e115c53e412180061d7c39f855107560ce42188413093646241c84063801e005403180b506c2040476e80ed02b10406001875f0116123429f810109223d4a080c53f06c24c6c77380ed87560b8427340b5804600ac26f804880c7018c23b853480e73ccc6538d8d048e03b2031c08b0b1a4bf201fc03b09bd005600a803f00c616c4249829280c7003c00a806319f601b61988cca80c700fc0368063002a170467c406d802a32ec01f8015001e01cc68083e10a7e4c640364073807e00549838cf880db151c5178d1f1a4a04d46994015807e005403180bf1379010e01d82c0802b003c32f800f0086005476e8ee31ea601b200ac03f00c60054007401d83b63bca00ac0b50202005400e8eee802b009405a8451024201cc00a833b040e1cf40a49071077601cc2d68147042e17a20a4cc95079612846354015840e1cf434c80151df21f2477b4121840e1cf41508f09079641c2080c08b016b00ec05a802502021c042b08c8e8203009429f81db087a040208ccf110a863c0a080cc9b1932150c09a8c92816f326c2a38c94816b163c1408f5f000614fc32181db1e22150c1608f028087003c01f8063008602d476e8ee300db0f2c2508de0802b06bc00a806d20e1)) (q (ReplayFast.packedGroup 6 0x19e0008009149e00d407d80af075a3e940338431010a3c0476b8f071a0601bc77d408583ce084c3ba82350e32092c036823b0b8e037c042863f0f923c2a02fc36100bd04261e3908a81b700d41d684db013a0492057c0af1f49019e1ac836100cd02be22080fb075a0ec42f482e5015e07c2000c001001202e4350400184a2002405c86a1001200041a680b905ce0d2c06d8de51bce06a40268de88003002405c80011f9a040e1738d3a80030004076c00901720422000c009017203b4350800102d2040c17384f3046637ac6f682630f0e092c21b84f10b8a112c2fa8a9a81db000400480b901da042610b81f281db1a841738de90116095c017844b222236c2075c2e70405036e3aa804585ce2f7a000c009017226cc00082e71bce37ac02280eb1bdd011600480b9136605a2000c009017226cc119823505ce3ddc3448deb1bde379c868824b1bda011406d85b5086200046d840d580622ad205dc467084d02b62ae8184813b0e1c273407d82a2023a039d33b099101b676d8ed3008b18fc2a18703042500ee01881dd015a0cb2019c32d03ba0702004c011069a004401d804506c201b429f80330012017c574807d004e122c06a8118806700ec022806d002201cc019804305de07f2019c53f0066079a03cc33906be25ba019c0710756008c19c8079086200cc718407380da00441b080450076322c039800900be0272039cd711d9e01cc0768a8280e738b42b18edb0eb202ec970406d807601b453d8265004e0b9c6d8406d808a01b4004803b191638b42b1802705f6377a036c04500760044036810900e604a402c410994f6322c29e8e2c80db00ec036802301a30304005406d807629ec036407984de1b3c385875f07560ce4218931d07760e4424d84131aea323c96f8ef480db35c46458e2d1d9e158c76d84a90ae101a60828027016d011601d81e105764a8401d81e1057629ec6ef4041950e3b9a01dc04500d2010401d8071150601b40d7873d14e61732036c03b00e229f2034c04500da01a40ec807880d30a6c034807985764a82036cecd0a923b52022c06d00820044084836104ca08d4173820d0d6a34ec6ef8de71bc637943be8a7b026601e46f5914b049610dc1cd8de901a201142b441339bce37a4026819d030647a48758123a0b62a2a084c06d020300ec038406d846a01b40ec800280db0b9c11a829b1bbe1c2c034c089035e1cf45398c8f00523b72021c36101d9010601d8040802300445d580690086008c2ce8027183e2fb4020c0710b8202fc020406980222f2c5d58c2100d201b42ce8025183e2eec0808c2b17be11642e7406d8022010a034cc21179630742e58bde80870aec5ef403f8f9604ca00ec0a106cd0046021803f003a01a4036802300e601c41268465002101b60bc86fb09a201b4177834b048901b60a4816480d326bc0b881e705ce01e40454043807e0d2c0918513011209a400f81a9037d00fe01f804300d200242a982ef02860424011802504150026004806d050901a600e803f008616fc2a98069060a050c01381411aea35c40818d7e8287322c6478103193105062df81310d4a05040a18b4103fa0eec0b1924902d1058e6f184e91bd9050e0ff8e3a8283092c6ef8ecf04d21062098ced71e1a040c7784069857605e437d84d109d9010e00e803f0246078428981c9224e010c034808882470aec2928de080d3092c13484310d1d010601d84c103ae0e2499d82f1024500fe00e803f004601a40388079002300740c482691f1e0e240c284c9033a2a7c885818f06360c8c37d86f904ea1a647bb8011212e360429d8d78802335f464b80e5002201044ea40799bd634ec125829d1b6201e46f78de705a2084c31f80eb04d61dd46f18ded0b8e130405f85b521cd03ae2a181630b2d01a601f801d03b204c40348043011209a4289909701d61c642ac823481d709a484b80e50e263a647ad92b701ba06440c784ef05fe069c3879332811310846f040439bd63b5c64b82591dc900fe00e8273057637bc15d81791bd60d3c0218d3b02f21c5c125814101b6379c01f8cdb092e158a021c03900e2379a00ec01d008603ac269845f069602242bc845d0d420994014825081d7134c06a82bb1bda11741e44093a2fe379a021c01d008603ac011807103ce024c0ea8c9904d6050a0eac101049a09a40a1c21103b504061ec817c8127010c075802300e2079c1a3845f0312009408084d524ee024c65d8cfb0286332a049c3d90bfe024c1878a10820300940ea83d9069605f477e844d1bd903ae021817901aa1bec075810083b70d2c64840eb868e117c3528ab706420d2c197838b0fb60912021c45f008607641a58089081615e2044c0890b7600a46478c6b01d63242044cedd1ae637840758ede80870354021808a803b007404484d303b5082e1208cf683b704cc1e481c9854616ec0148c8b191e0a4c6354133937a436400487ae81d309f408f4089803a022407485b121b2001c2e083a7070e09fc241849506ce25bc30284ff046201cc084c0d5041503a6044801d0266008c0ed81091916323c0818c990b5a32541768c910c0a09fc854844b01d104260e481e7021107260138e2d1c6235342e58db08213076c0e48109020635c40a18dde82130624143826904223e3c084900f035d042676c81091da10a1e011824d1bda) (ReplayFast.packedGroup 6 0x1e2034c2b31dd1018e0c2818703ca1b7201cc06300b201a401c85bf004100e6025807100961e7452780230072026c0128cf71bbe38b46458ed9027e09b403f8573043e0eec225887d1d9d026e011804b0f3a026c4e08f6508aa37b204dc03900460a0498e89c11ebe0eec225887d1dde33ec6f186171de501a602c8063009603845278069004a041418380b705021a7c06d80390152026c05587e105a9038604692d880c7018c03c802301b501e66f08ecd037a01e4025808f0f3a3b9a047c28b025501e603c805880c7023c0258063079e06f2031c08f00c64b6c95582811ebe29cc6f04063811e3b7402c804b06f2018c047c10100950166047805901da010c6e88ea505023d7c07580e081db012c0768043256a1e7422f8ea9004a374475985a71ad103b6021804b004a37447358321021e35a2075c04300960b145398ea8811f010c753804b075e0384021808e81c3010c95a408f990a009c0708e2680b33a9c021c0590032010c047405980b2010e00080eb00ea08dc1b180431d2503ae0758019060d03ae5798024806b00d475240638082018c76640e38722106c224401586ba0052070c12f0095037e9958ea681b701c402540b58f8e0082025c04b1506036c0f386a1135e02d206dc6a103ce010c8528eac816b02d422f86a1004a14fc010860f087a067402784d68097079c02585bf0d41012e02586a101b6378c22a84ec81b71a8422b845b05de3bca025c33f0e761ef43508a7d05de41e402540d7a1361b2412440ab80564c92021c00101c50096021806f0049023e6bd85471b0100960de808f103e079c95786a5075e0d3405480b7004a4b62047c1bd03ce017c40f40438086023c00780ab226e111a06ac0ff151502c611f8350811f02ac0478043088e14fc3d88099150502ae04780430156008402f85bf103d02ae021808f226e207c3ce853f015606ec05883ab058a0ce41748ab708620d9c1fd8391093603546158bbb184241fc60e40d598aa312c18b8c348163023c01c80708157183c021408f8086023c2a48c27015644dc2a4808d1da9023e04780428157117c89b8020813344dc046408f80f2021689b8c1e80f3008422f806b811a3b32021cc0f1d5e4ad42a485411d4e3ab4162804280cf426c31b8183030e095436e4013802601ac0b7807906d20004045802f009202fc14d89bd199609a4243401380f201ac1098f83002635d40538af5184206941b08eea802701ac1b4801301164124044401380de01ac00990491bdd004e03582331f3a451422b8d3b00d608cc7bb80790782099c045838f033e06840d287cd086a3e748a2844f08ae11ec2188067041a1df419d801305120ce41e183bd06da0edc3988fc31bce19bc2b24079800211ca037c001003211ca035c0010a92128c00c8e7e80cf0aac121823a80c3069457a8f830de60064968821280b300046ae4025804a0482023c2071f423afc6e9814504da0abc16c9119014617d48348ebc808b000473a4035800239d400c8eda806300c41a68c0f1d5a3abc6b4824702f60dea018cea500623abc6078dd11d5a35a40708541051a11b412380e501163aac39e86b30e32032c539823b1d5203f41a08e26806305dc018803519d500c6018836100b2021201ac0351d5e3a9402286a102de3a9a022c0fb1d5a0a345718e26806b3aa47528eaf079637442348eac80630c2401a80ab0062030402380451eea023c1ed810d00c206b2022c047015600c40228205063605440f68091210e0f6c030c3650e55011e18480ab00620164047810d01aa011c194822903f1011e0f68323008d01660228205063a011e0e581f8808b0ca411181f8806b02ac018829b006a2a3c5504035844a081418d8a8c806700cc66c802518e500ce013867e802300042be400988be053404b815101810006000801100120114019809d063600d41d68fa506b20d8416181370e52140454e404580020044004804500663e941ac87290b5203040354033802200240198221149e079a019c01100120b4c27a8033008a35fc06f8ed88067011c00080090066199402c404780220024169801100024aec0088001008a002401a83ad008e0d9c1fd92850812411408a8060808b000400480b30021006e2d6860708861752008c01101720022008c0111ae600446bc85450206004600880b900361a8427a401b80de0d2c00080450b5e01bc00d849300ce102c7734067803601bc1a68189183e3b8c76f85ab013101164d98251003701bc1a5801b0172004200dc06f069a01e400d802d08be06246118de51dd633f413480e5069203c420582791dfa073c22c875f082a282c1b983431411006e03c802d00de0d3402280b1003637b40338de6816302c42058cca8163035c00040458e9e0112008c01100df002405c806e8127036c058406f8d42024c128403380de07740198255030d037e77985cb1bd9036e233847e813b071c0ee8249030e070c361409381da002405c86a101d502160558031085e3dd203cc2bb012500764de90d9017e0ecc00e406f838a43aa036c3a7093e01e2033c54504550006033800105a6019c008c34d0021019e03380010012293c97e810280cf0004004822100ce00040048a4f03ce00d41d68fa509b610c42878521013a17a403681311de23b5c275810880db3e942188a4f049601b4103873d01b5))) (q (q (ReplayFast.packedGroup 6 0xa62558028800f000c86c839b0056003422585b1088a001c01d81ab0a260224134803f1cee331c60f403f852a2bcc2ce403b807603bc7538de11ae60a3c60f403b893610b405f804909560acc75382fb1bc1001e015844508be023402a800f010635c473a8ed11d9a30740038c8a8057436410c800d888a120c19c80a5001900a614c81050e8900362e880bf000611142d8833909060e6c24d800d009200a453681e10902187c03481288053187c1d1400d8ba202fc001861f088a16c419c80a108be000400d8ea7001a08fc2ed9199030d003622283390736174405f8003000207ec7134003800626f2003c0290b21000e001800d08be4364003801b011a3b6a00dc4010f8e44dc1b34007817e001c00680a0800f000c00685b1088a10a400390d908020e1c2138489065e119c02a84250f8e4682001c0031d6a003600180f3001a436400d803100563a9a018c00f22be06e484d80d48057000c006801b0082117c32f8ea4803711141ad835f07ca29bc22f80bb08ea00fc27f84fb2109003600d800d01a2010200dc00d008203cc22291271c5e00ac01c400d8b7e00fc86c839b088a003400d80310f8e117c2d89127080200ec18e8fdf06ce12243d9849b12e229bc100851107be025c0ad8195033a016c11785d9047e18f43e585b900a61b8c0488de5010237a2048c7cb1bfa138c70740539e12014c7818081a19a16543c7877d0101016e3e58445224e117c02d8e451c820134721405b8b6211142ec823f0b72117c02d8df11e3a30bc3198d8280b700bc069874303163b440768ed4806300fc006801b088a436420085bf224e29bc22f8ea700620d7423f83e509fe112c27d809100b6061c11f8ea500da00bc3b78ddb0dc63b22036cdaf03d6352c2298bea806316fc222803f21b2100422f85b1224e003400d803b14de00c201dc09d06ce00ec4b8401b888a436420085bf224e29bc2d8845f002201b41b38031003600ee24a864f0bb2094c01d406da1b210041ae809280630c7c18e840106ce0744288818307be10ca008d2ef01ad0036222803f21b210041cd85bf0f96117c00680112636020c11383668023117c01884dc801b449c02485b108be0154753802f13ae1cfc3a480d30936109c225833f08fa3ae2001c45f0002000c00c84dc8007062422f8035001a0044001806d00263d246228d9906c2121479d406d8026000c008800d00da31141b08126800716c422280b3000e000c39f827b070e4362093cf3b0de63662036c445001a2f9c0368e02801b00042398001034600341ee812702560a7c86c8049073604c42258483093604b401780ee825b36640968f4882631bf44e0802f00ad04ae00180f8824f16c422280b300061cfc1ae818d04f502961c38006801b068c00685b1088a02941238b4704d23834095873f0f2641c43728fb90b123842052cda71a8e09a48ac906515d9000e00086f10e32049c09881331d0a1a2437881a3222a32dc05280031eae00a42148f48826700045ec8c570b063032098c3dd0006175c3788127025632bc73080290b823cea095c00102562f6460686f317cd04ae34486f1000243841348d47232a373a093c001137a02fc1b0870b0b7a356c71292271cc10416159810481770d7c1ad89f707c901b62da833900da12cc05d412587660bf2066ceaf08da1bc42ab824702fe3d740188eb3024a374204fceab013e00c475980790e7a0d2c87a8ea4813f3d7404f933702fd00ce1628032808f049c28690b7019900960128046825300941d44125804a103a090c0250511046e0128166823300942b74115804a0ee204ac0250129043e01283e0814f0094053410d804a055a084c025071d041e012830c820b00943134103804a0b42080c02505b1028e01280a281ff009415740fd804a1d92077c02522ad03ae012823281c700940ba40d3804a0dfa040c0250ac9017e01280ee806715441d5916301fa017c214845f01fe0054675811b006616d455b833901c60eec0408c1118360b1c5ee408181024c740754015885215441d580d302da09c400a832e81ff321407ec0af0ac103ee012832681f3009411a40f1804a42ea076c79b0f220ce41cd910e811700940d5808a81d70f8c75d40c9804a0322068c02507a900f6007930b08be02e4033834701f20d2418d8a1b065e04ec07580e7007a0342075c10713bd008e01c800f0172008c26f81d881cf055408f40e1801e183c0da81b7010e296c1a3814b0a4208241fc8a4281bf009413b40db836e153c36e86370c5d02de8f48707065901960128064815700940f440a9804a0a8204fcf8301370094109407f804a093a03cc025040d01c622d826d08a5012e13686b88087009453d4041826a340427185bf19f100e60458025808600942a4803908be3b5201cc039259e009201cc03925a6009201cc041007200942a585490a7e4a3c8ad4041804a152c2a48f0b007210340108043004a15241b4804b0f3a3b54020807108b200a41a582810c8a3be2038c02506d2012c05c80e680b33bac77886df1de5010e0218039004a1524025853f25a64c6c784809f079e4b3a021c4a3004900e601283690086037a012c07900b2012c01c80712616117c010879d004a37847738edd1dca09b422c87ad1ae501e6025803905d201c602c803908be008402581bd0c1e021c28e40398072) (ReplayFast.packedGroup 6 0x138c6b940519af6003c0068033007e023405f80130c3e0acc0d9805104be35fc2da80c3011a44dc00980f50f8e01e4271805f0e7a35cc131833f0aa24d6c06c8d791fda174a028c7c71aed00fe6b4800f001a00cc01f80611fb500fe7ed80030b7e00fc758403388be35c4019845f0a5602fc9c085630006038c76b403388be3a9473a8ed3226e1f1c22f80331da23074028819d0052060a028c45f00063b5c12580130a66098c0cd81f706a63b52019c45f0f8e3b440c2819d009a3b52006c00d001e05dc046845f021e35c2006c00d1ad100561598106801f005402d8033001e3aa200ac03300b2004c134811b00a201a400a807a80a3030407b80512061016e06080331ad6000481540159aea004c02d826900d2005473c405b802a0584019805980a235aa00ac033000200546b5403380663b3c0108189002a35d202ac22d087d00ce02a80210f8e01241a391370066013c0108d9f1b3601bc6ce404980424c34060804900ea015c2aa40559de6008489b860f008206740608c21008e35d2024c34706920104033832f01720c6c50d813b01cd011e009826d01ca476c2998697047e1ac435d8f77030e03748848047027a4352019c013001a003c0b0806b0c1e06743e38037188e312c0378c48802b005408b4029830206642858196802b3aa4009833b005214c40608015213601b407b90291dde30840388ef309a6016c3e48cfa802b1f1c00980150aa64c6c02c40158f8e14c404d877301d61e1c06080f71de23bac77a90291dde1654088819d0a5d003e000800d1cf20004295400d80a200ac05f817700c60034046803300c20122006c5570006091c05f845f02ee004c752800f00aa00342da8563002a0124061823b0e2e1c4435986d11f0601cc64583b714da074c21887a5239230da039c10b25da12ac76d406380c6117c7528177048e003c039824708be3b541f68ecc80e7000c12e80bf08be16fc057825f0ac61c140f78abc80c705dc04680cd1d590186753802f00850146015817700423aa201cc26900d100ae123801304d2028a014c005042a018a009c01308be00ac6f082031bbd004e0158029000237846df8d3b0026377c030834b1bc900a601c80811bcd006e1a380410c1e01cc9aa8029023e006c0288a42810300e46e881590f8e37940378de880fb01f407540758c1e06d40db840b00ea17b40cd8311041101f67bb8f9d212e098c864844b23f501d608e82550d21014e28184ff068901061a383f0807703ac0908f9d07f900e602980391ba200ac01d83b701720034010845f000602fc12e8049230637c45848df70ac6097c559403b8072374401d81770082008201dc0530072374401d8ddf069a183c1a381b5017a008c00ec45f01820074035c7c7043a0d1c027840b0079013e1a4879d08160cbc33280e0807712dc010403980a600040a3803b007200b46ef8ccb0816013a029c02b1bc2014c04680131ba1014e05c802b1bd237840e6916a809f00ac6ef81731bc100ee6f0802b805600546f3805300d600ec03a8de8807700843e3803b1be60d1c1a682d30c1e4d545f18c6f033a013c66983d902a6030203ac02100df1574307406da3da01b2031c063004101b68af81b9024501ae01d806a80a7014c0008dd080a700ec029806b9bc602a46f6405380a63742034c2470145014e01d82cf01f21c640298dc907823502029c0f90e3201d408683c11a7a0d345e2403b802a00ea01fd29901c500ee01d802b817e00ac2df8def1bd634ec6d882b301c500ee01d803f0aa64c6c6e8403f807600fc0298de700d21f1c6e84069807600fc0298dd100ae018c6ef8de51bd20d5498f804d049a0674977908d016e0662031c005075a0984092928507f6044c2f4405ba11a4bbc00285ad21360cb412a9245092a03041d8816b029e25bc06240578a2a05f2029c0211b7900fe01d803e802b14c42df8014807f05dc01f804188be37440468dde807f05dc0108dd08077000401d8dbe802b0014298801509bd00ee69d80a702122f7c0d283611bc900de8ed8695015500d6675852d007100a622f816b08e20d12003c12f000e003422e803500de3a9c01481731d4900d6037845d000e003401a8eb1036210c401b83171d6500de003800d079e3aa201ac029000e003422e83cf006a3b0c0758f77218e375a01ac007001a11740978eb308aa00e409c81aa8053001c239400d86f20152003c61f000e117c014800d006900a60039111098616dc001854f06f20a6c05c842b0ca2423c07482f10572077c031832d0dba08241488194801b001c888844b000204bc05c81ab1381001e0068001000d007638d8152801b02e4006812f01bd0036006833b043644dc2d780b9211a1f1c307801d06720a0c130401da37247d400d80da801b02e4006860f06920d1c04381b7036a12f406d82b70636472c18d830b10f5006e01b820100f900360978ecd01724bac01c4007825e02e40454003a1b20e6c015800d000616c4222845f000e0d844de80bf0912100400d8049005200740358ea6803b112c22f801d0e263d7c7ad833f1be23c545548e86803b0acc11e89f700ad006e1cd800100363a9c0148e26800f43641cd802b001a112c00185b1088a117c0038001137a02fc244801b1d4e27ec014806d1c51001e86c802b001a000c30f845f000e0ecc00e84fd08fd)) (q (ReplayFast.packedGroup 6 0x290c18d819b06020c2c02080c1023e04ec131801508620ce402e8059030d004600980170336098c001801b08b2004406383508023001c1a483470026003400b8a430636066c180830b0082000c20680c1023e04ec19784e50036007c0078101004202e41318da90162004c006801714860c6c001840d0042183c0db80111fbe007421880f0803f003c009800308b2003400b8a4305e6066c131840d0042183c0ce820f01fe007c05180eb00ca127433885fb0bfa0b2435d859b0b324ba4398401b80061034010860f002600340ce801b096a35fa00dc003081a0084006804280130024011802d0035008e00680231dcd0026003800d002e290c18d819b06020c2c0208003081a030408f813b000a1c6c004402380061034010800701820104307819d0046011c6b94023800610340428020803b48a43d385dd0f8a196a00cc19b04c6016200bc003081a004c0108019001a003c00b826d1e1201bc781401780b2005a00dc00700061034060802100820034307819d226e32ec68280471775006600c8007068e000c20680210c1e44dc05c9355003900660fa8003081a008400380170c1e06dc008821d007a096a00bc003081a008430780170dba08040118003081a0084003860f030e064c00b81b710f6107c02080c1023e411c19c84310006004c078800d00061034010800f019e01bc784401780061034010860f036e061c20f831b03c6079417580c1000e01040068003081a008489b801b023e014c0af400d800610340108007226e003c0068025002e2f440378bd2802f000c2068021004a44dc007801700de309a00bc003081a001c0248021226e005c0068025003216cc307807d18a10096001840d0042001c3078049001a06740128d7900523c02012c003081a001c024802a8033000c20680210c1e067400c8025005e3cfc0148d90805f00640128003081a0084307819d001e01bc7a280291b2500960128003081a00ae010800f00de183c0ce8f07005235ea012c007000600ec001840d0042183c0ce8f55005236aa00cc003081a00840039137001e0064012806f0076314a012c003081a008489b8c268033000c2068021226e003c61e806f187d005e02b8006801f003c0088efd004a006400b80070c1e06740088003081a012477d8d770053000c00980e523b61e542d140258032005c89b8032802f000400b40198002000c2068021002f0044755400f800e00040088003081a177c00780211cde05cc7538531013d003e00080111d5644dc0088c23001e00446bb400f8026183c0ce826d0006116434940078022003c7688001001e000c2068013000e177c08080170032008475885af004900660018013000e04040078ed70032005c009800704da000c22c85df0002003c00885af25923ae484d8fdf1b1200a421883390bb208fc11c87131d324adc619805b006100a6000800f1d72004c136800308b244649658757047e3a6480b92b71865009e009800308b203f421881188033005c0018013000e04041368459001e03fc07e80a30bea10c411f80ad00523cb200bc00f004e3b6a003c027001e3b6c0078ed5000e00040078003081a00847524007801e006401580171da600040078379000e38a2015c00f000610347958531000e3c7404a8e48803300640078ed8803302b411f80a304c616542d980190006026c3b9840d0c1e495c03b40298b5e1762013c019004e00ac001840d004205dc00780131daa0d5405686991ae24b9c01486528057003c76940278006103400c80210a6202e40078ecd001e000c975815c803f045400940198002003c7524001804e004c00086f3001e00640224001804e003c0088019000200ac7454019804e00bc00c801f069a00ce0088c22805f007c00080111cf5007e1a6802700260004379856d0026000401386f3069a09a400f8c00804f009c00982690191009e0008189001e00442018027034a0d346c340278002003c1a68d5e802f1b2c00140118006004c07d834b002e00447524019848e2bbc00940178032004c01c801680330d2c0018013002e172c0224017869600040078d5f06c2004c1a58269021a2f3200ac00301e2004a008c003081a02d2007c01301f6000a006c34700061034024804e8007000c000800f08be1374001801304d201a400180190026003400a8d80801b000c0098269001e02fc1c180a28007003c0068033007e01440018011011a1f1c00980991846183c0ce84b5002e02343e3802f004e3b7c0578c90802f0234307819d002603943e3930f002d004601b808d009616d4307819d009a44dc03c80f918520cdc5d582bf00222eea026c1030156098c7af87770cf60cfa025c013011e0234021d137185500de0468037047e010a01bc013030a067401b40438026039402180f90d6a1c6480f80ca80070144007800d006600fc0268003011a061411f80bf1c761b8c0094003811a1f1c00980bf0372017c5f98e5f01ca116c025824b0006397202fc08d0372067400980bf006e2fec36f800317f1013601f800f001a00cc04687c70b6a030c030805f0c3e183c0ce80bf1c66013429c8e2f0aaa0f0c98e80b903c1017e007800d0066018405f8e3d0b7e017a030c00f017e38da028c00f017e01446a6405f89c638ba02dc1b903f201b202cc23f01450146028800f1b0235ec00680330b7e) (q (ReplayFast.packedGroup 2 0x40b98e6a80130004002800f0006004c0808eb104da116407f8027014603f42fa85af047e10c42ee818723320ce2002c003081a0084003860f001a005c521831b0012001431582d3221600640c34009801a000c20680210c1e067489b80130012004400a8c43096a365a00ac003081a0084003800d002e) (ReplayFast.packedGroup 1 0x3f800b000600140008eb3000e0d241a38054800700040038005001e000c00981011d62002475382d3004e14843d88034801300242ef8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31538 : (runProg 6 (evenMask 217) (s31538,get4 s31538 0) p31538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h50 h51 h57 h66 h67 h74 h75 h85 h89 h98 h100 h110 h114 h115 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31538 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3995,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1191,Z4971,Z1191,Z1191⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R Z6794 u21 21) u85 85),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3077,(R Z7375 u75 75),Z3077,Z3077⟩⟩,⟨⟨(R Z323 u3 3),Z4182,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1419 32),Z5241,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),Z6954,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3324,(R (R Z7509 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨Z628,Z4402,Z628,Z628⟩,⟨(R u96 Z1599 96),(R (R Z5982 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,⟨Z3512,(R (R Z7679 u21 21) u85 85),Z3512,Z3512⟩⟩,⟨⟨Z920,Z4694,Z920,Z920⟩,⟨Z1897,(R (R Z6475 u21 21) u85 85),Z1897,Z1897⟩,⟨(R Z2783 u114 114),(R (R (R Z7237 u21 21) u74 74) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4043,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5064,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2122,(R (R Z6822 u21 21) u85 85),Z2122,Z2122⟩,⟨Z3115,Z7408,Z3115,Z3115⟩⟩,⟨⟨Z366,Z4242,Z366,Z366⟩,⟨(R u96 Z1457 96),Z5286,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,Z7003,Z2308,Z2308⟩,⟨Z3385,Z7558,Z3385,Z3385⟩⟩,⟨⟨Z668,Z4458,Z668,Z668⟩,⟨(R u96 Z1646 96),Z6134,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2515 113),Z7152,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3594,Z7777,Z3594,Z3594⟩⟩,⟨⟨Z991,Z4751,Z991,Z991⟩,⟨(R Z1945 u34 34),(R Z6613 u119 119),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2866,(R (R Z7279 u74 74) u119 119),Z2866,Z2866⟩,Z3823⟩⟩,⟨⟨⟨Z249,Z4090,Z249,Z249⟩,⟨(R u25 Z1309 25),Z5107,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u98 Z2164 98),Z6860,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3176,Z7455,Z3176,Z3176⟩⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4298,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R Z1516 u85 85),Z5435,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2339,(R Z7046 u74 74),Z2339,Z2339⟩,⟨Z3432,Z7605,Z3432,Z3432⟩⟩,⟨⟨Z736,Z4526,Z736,Z736⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6270 u75 75),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u49 Z2682 49),(R (R (R Z7184 u74 74) u75 75) u119 119),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3663,Z7810,Z3663,Z3663⟩⟩,⟨⟨Z1027,Z4805,Z1027,Z1027⟩,⟨Z1988,Z6742,Z1988,Z1988⟩,⟨Z2965,(R Z7311 u75 75),Z2965,Z2965⟩,Z3857⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4130,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1359 u74 74),Z5184,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2218,Z6892,Z2218,Z2218⟩,⟨(R u127 Z3250 127),Z7478,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4354,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z5603,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z7078 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3462,(R (R Z7662 u21 21) u85 85),Z3462,Z3462⟩⟩,⟨⟨Z777,Z4626,Z777,Z777⟩,⟨(R u100 (R u98 Z1860 98) 100),(R (R Z6401 u21 21) u85 85),(R u100 (R u98 Z1860 98) 100),(R u100 (R u98 Z1860 98) 100)⟩,⟨Z2750,(R Z7208 u74 74),Z2750,Z2750⟩,Z3708⟩,⟨⟨Z1137,Z4922,Z1137,Z1137⟩,⟨Z2025,(R Z6771 u75 75),Z2025,Z2025⟩,⟨Z3009,(R (R (R Z7335 u21 21) u75 75) u85 85),Z3009,Z3009⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4994,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6803,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3082,(R Z7381 u75 75),Z3082,Z3082⟩⟩,⟨⟨Z335,Z4198,Z335,Z335⟩,⟨(R u32 Z1426 32),Z5253,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6966,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩,⟨⟨Z638,Z4411,Z638,Z638⟩,⟨(R u96 Z1603 96),(R Z6034 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2459 48),Z7137,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3531,(R (R (R Z7683 u21 21) u85 85) u119 119),Z3531,Z3531⟩⟩,⟨⟨Z936,Z4710,Z936,Z936⟩,⟨Z1906,(R (R Z6482 u21 21) u85 85),Z1906,Z1906⟩,⟨Z2797,(R Z7260 u74 74),Z2797,Z2797⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4055,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1238 96),Z5069,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2131 u97 97),(R (R Z6826 u21 21) u85 85),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3131 u57 57) u63 63),Z7414,(R (R Z3131 u57 57) u63 63),(R (R Z3131 u57 57) u63 63)⟩⟩,⟨⟨Z379,Z4255,Z379,Z379⟩,⟨(R u25 Z1472 25),Z5303,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2314,Z7011,Z2314,Z2314⟩,⟨Z3397,(R (R Z7571 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z676,Z4471,Z676,Z676⟩,⟨(R u96 Z1652 96),(R Z6182 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2628,Z7160,Z2628,Z2628⟩,⟨Z3615,(R Z7787 u119 119),Z3615,Z3615⟩⟩,⟨⟨Z999,Z4762,Z999,Z999⟩,⟨Z1954,(R Z6638 u119 119),Z1954,Z1954⟩,⟨(R (R Z2891 u119 119) u128 128),(R Z7284 u74 74),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩,Z3829⟩⟩,⟨⟨⟨Z262,Z4098,Z262,Z262⟩,⟨(R u25 Z1316 25),Z5133,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6864,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3182,Z7459,Z3182,Z3182⟩⟩,⟨⟨Z478,Z4314,Z478,Z478⟩,⟨(R u32 Z1520 32),Z5439,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2343 u110 110),(R Z7053 u75 75),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3437,(R Z7628 u119 119),Z3437,Z3437⟩⟩,⟨⟨Z740,Z4535,Z740,Z740⟩,⟨(R u100 (R u98 Z1846 98) 100),Z6298,(R u100 (R u98 Z1846 98) 100),(R u100 (R u98 Z1846 98) 100)⟩,⟨(R u49 Z2693 49),(R Z7188 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3670,Z7817,Z3670,Z3670⟩⟩,⟨⟨Z1036,Z4818,Z1036,Z1036⟩,⟨Z1993,(R Z6751 u74 74),Z1993,Z1993⟩,⟨Z2973,(R (R Z7316 u75 75) u119 119),Z2973,Z2973⟩,Z3863⟩⟩,⟨⟨⟨Z300,Z4142,Z300,Z300⟩,⟨(R u25 Z1374 25),Z5197,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2229,(R Z6914 u74 74),Z2229,Z2229⟩,⟨(R (R u127 Z3260 127) u128 128),Z7488,(R (R u127 Z3260 127) u128 128),(R (R u127 Z3260 127) u128 128)⟩⟩,⟨⟨Z586,Z4362,Z586,Z586⟩,⟨(R u96 Z1558 96),Z5733,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R Z7091 u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3489,(R (R Z7666 u21 21) u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4638,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1871,(R (R Z6457 u21 21) u85 85),Z1871,Z1871⟩,⟨(R Z2757 u50 50),(R (R (R Z7215 u21 21) u74 74) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3726⟩,⟨⟨Z1141,Z4929,Z1141,Z1141⟩,⟨(R Z2029 u119 119),Z6779,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u127 Z3026 127),(R (R (R (R Z7339 u21 21) u75 75) u85 85) u119 119),(R u127 Z3026 127),(R u127 Z3026 127)⟩,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4022,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1206 32),Z5023,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6809,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3093,(R (R Z7394 u75 75) u119 119),Z3093,Z3093⟩⟩,⟨⟨(R Z348 u67 67),Z4210,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1440 96),Z5262,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R (R Z6976 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,Z7539,Z3339,Z3339⟩⟩,⟨⟨Z648,Z4426,Z648,Z648⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6066,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u112 Z2473 112),Z7142,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3553,(R (R Z7687 u21 21) u85 85),Z3553,Z3553⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4722,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1918 u97 97),(R (R Z6490 u21 21) u85 85),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2810 u51 51),(R Z7267 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4067,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z5083,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2136,Z6849,Z2136,Z2136⟩,⟨(R u127 Z3135 127),(R (R Z7427 u21 21) u85 85),(R u127 Z3135 127),(R u127 Z3135 127)⟩⟩,⟨⟨Z385,Z4266,Z385,Z385⟩,⟨Z1482,Z5332,Z1482,Z1482⟩,⟨Z2319,(R Z7027 u119 119),Z2319,Z2319⟩,⟨Z3417,(R (R Z7575 u21 21) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z695,Z4490,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6202 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z7168 u119 119),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3619,Z7797,Z3619,Z3619⟩⟩,⟨⟨Z1014,Z4773,Z1014,Z1014⟩,⟨(R u98 Z1962 98),(R Z6727 u119 119),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2927 113),(R (R (R Z7295 u21 21) u75 75) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3842⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4107,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1333,Z5143,Z1333,Z1333⟩,⟨Z2201,Z6875,Z2201,Z2201⟩,⟨Z3193,Z7466,Z3193,Z3193⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4327,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5450,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R Z7061 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3447,(R (R Z7654 u21 21) u85 85),Z3447,Z3447⟩⟩,⟨⟨Z764,Z4547,Z764,Z764⟩,⟨(R u100 Z1851 100),Z6325,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2713 113),(R Z7195 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3677,(R Z7839 u119 119),Z3677,Z3677⟩⟩,⟨⟨Z1040,Z4904,Z1040,Z1040⟩,⟨Z2004,(R Z6759 u74 74),Z2004,Z2004⟩,⟨Z2988,(R (R (R Z7320 u21 21) u75 75) u85 85),Z2988,Z2988⟩,Z3870⟩⟩,⟨⟨⟨Z309,Z4155,Z309,Z309⟩,⟨Z1395,Z5209,Z1395,Z1395⟩,⟨(R Z2238 u75 75),Z6932,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7496,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4374,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1570,Z5869,Z1570,Z1570⟩,⟨(R u48 Z2410 48),Z7100,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3496,(R (R Z7670 u21 21) u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4654,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1885,(R (R Z6463 u21 21) u85 85),Z1885,Z1885⟩,⟨Z2768,(R (R (R Z7229 u21 21) u74 74) u85 85),Z2768,Z2768⟩,Z3758⟩,⟨⟨(R Z1145 u85 85),Z4933,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u48 Z2039 48),Z6786,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u127 Z3044 127),(R Z7362 u75 75),(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u36 36),Z4035,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨(R u32 Z1216 32),Z5059,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2113,Z6815,Z2113,Z2113⟩,⟨(R Z3101 u128 128),Z7402,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z353,Z4230,Z353,Z353⟩,⟨(R u96 Z1450 96),Z5266,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R (R Z6980 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3357,Z7551,Z3357,Z3357⟩⟩,⟨⟨Z660,Z4442,Z660,Z660⟩,⟨(R u32 Z1642 32),Z6110,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R Z7148 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3561,(R Z7772 u119 119),Z3561,Z3561⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4736,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1923 u97 97),Z6571,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2852,(R Z7271 u74 74),Z2852,Z2852⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4078,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5097,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2152,Z6856,Z2152,Z2152⟩,⟨(R u127 Z3147 127),(R (R Z7431 u21 21) u85 85),(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z403,Z4282,Z403,Z403⟩,⟨Z1508,Z5422,Z1508,Z1508⟩,⟨Z2335,(R (R Z7037 u74 74) u75 75),Z2335,Z2335⟩,⟨Z3424,Z7600,Z3424,Z3424⟩⟩,⟨⟨(R Z721 u110 110),Z4506,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z6226 u74 74),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u100 Z2673 100),(R (R Z7175 u74 74) u75 75),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3645,(R Z7804 u119 119),Z3645,Z3645⟩⟩,⟨⟨Z1018,Z4785,Z1018,Z1018⟩,⟨(R Z1974 u110 110),Z6735,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2946,(R Z7304 u75 75),Z2946,Z2946⟩,Z3852⟩⟩,⟨⟨⟨Z288,Z4115,Z288,Z288⟩,⟨(R Z1355 u89 89),Z5157,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2205,Z6886,Z2205,Z2205⟩,⟨(R (R Z3207 u110 110) u128 128),Z7471,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z522,Z4339,Z522,Z522⟩,⟨(R u32 Z1534 32),Z5492,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z7069,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3455,(R (R Z7658 u21 21) u85 85),Z3455,Z3455⟩⟩,⟨⟨(R Z772 u75 75),Z4607,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u100 (R u98 Z1856 98) 100),(R (R Z6354 u21 21) u85 85),(R u100 (R u98 Z1856 98) 100),(R u100 (R u98 Z1856 98) 100)⟩,⟨Z2736,(R Z7200 u74 74),Z2736,Z2736⟩,Z3701⟩,⟨⟨(R Z1119 u21 21),Z4912,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2016,(R Z6763 u74 74),Z2016,Z2016⟩,⟨(R Z2996 u114 114),(R Z7326 u75 75),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3876⟩⟩,⟨⟨⟨Z316,Z4170,Z316,Z316⟩,⟨(R (R Z1410 u75 75) u89 89),Z5227,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2242,Z6943,Z2242,Z2242⟩,⟨Z3320,(R (R Z7505 u21 21) u85 85),Z3320,Z3320⟩⟩,⟨⟨Z621,Z4387,Z621,Z621⟩,⟨(R u32 Z1575 32),Z5958,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R (R Z7110 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3503,(R (R (R Z7674 u21 21) u85 85) u119 119),Z3503,Z3503⟩⟩,⟨⟨Z894,Z4678,Z894,Z894⟩,⟨Z1892,(R (R Z6470 u21 21) u85 85),Z1892,Z1892⟩,⟨Z2776,(R (R (R Z7233 u21 21) u74 74) u85 85),Z2776,Z2776⟩,Z3762⟩,⟨⟨Z1165,Z4957,Z1165,Z1165⟩,⟨(R u112 Z2058 112),Z6790,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3055,(R Z7370 u75 75),Z3055,Z3055⟩,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3998,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R Z1195 u85 85),Z4974,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2070 112),Z6797,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3078,(R Z7376 u75 75),Z3078,Z3078⟩⟩,⟨⟨(R Z326 u3 3),Z4190,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1420 32),Z5242,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2261 48),Z6956,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3325,(R (R Z7510 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z632,Z4406,Z632,Z632⟩,⟨(R u96 Z1600 96),Z5998,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),(R (R Z7115 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3514,(R (R Z7680 u21 21) u85 85),Z3514,Z3514⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4695,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1899,(R (R (R Z6477 u21 21) u85 85) u119 119),Z1899,Z1899⟩,⟨(R Z2785 u114 114),(R Z7257 u74 74),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3769⟩⟩,⟨⟨⟨Z194,Z4050,Z194,Z194⟩,⟨(R u96 Z1232 96),Z5065,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2125,(R (R Z6823 u21 21) u85 85),Z2125,Z2125⟩,⟨Z3125,Z7409,Z3125,Z3125⟩⟩,⟨⟨Z374,Z4243,Z374,Z374⟩,⟨(R u96 Z1458 96),Z5287,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2310,Z7004,Z2310,Z2310⟩,⟨Z3393,(R Z7563 u119 119),Z3393,Z3393⟩⟩,⟨⟨Z669,Z4459,Z669,Z669⟩,⟨(R u96 Z1648 96),Z6142,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2517 113),Z7156,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,(R Z7783 u119 119),Z3595,Z3595⟩⟩,⟨⟨Z992,Z4754,Z992,Z992⟩,⟨Z1948,(R Z6614 u119 119),Z1948,Z1948⟩,⟨Z2879,(R Z7280 u74 74),Z2879,Z2879⟩,Z3824⟩⟩,⟨⟨⟨Z251,Z4091,Z251,Z251⟩,⟨(R u25 Z1312 25),Z5116,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2165,Z6861,Z2165,Z2165⟩,⟨Z3179,Z7456,Z3179,Z3179⟩⟩,⟨⟨Z471,Z4299,Z471,Z471⟩,⟨(R (R Z1517 u85 85) u89 89),Z5436,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2340,(R Z7047 u74 74),Z2340,Z2340⟩,⟨Z3433,Z7616,Z3433,Z3433⟩⟩,⟨⟨Z737,Z4527,Z737,Z737⟩,⟨(R u100 Z1796 100),(R Z6274 u75 75),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2686 49),(R (R Z7185 u74 74) u75 75),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3665,Z7811,Z3665,Z3665⟩⟩,⟨⟨Z1028,Z4807,Z1028,Z1028⟩,⟨Z1989,Z6745,Z1989,Z1989⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7312 u75 75),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3859⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4131,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨Z2223,(R Z6902 u74 74),Z2223,Z2223⟩,⟨(R u127 Z3253 127),Z7480,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4355,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1549 96),Z5658,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z7082,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3464,(R (R (R Z7663 u21 21) u85 85) u119 119),Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4630,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1863 100),(R (R Z6402 u21 21) u85 85),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2754,(R Z7210 u74 74),Z2754,Z2754⟩,Z3710⟩,⟨⟨Z1138,Z4924,Z1138,Z1138⟩,⟨(R Z2026 u119 119),(R Z6773 u75 75),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z7336 u21 21) u75 75) u85 85),(R (R (R Z3021 u51 51) u57 57) u63 63),(R (R (R Z3021 u51 51) u57 57) u63 63)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z4014,(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97)⟩,⟨(R Z1199 u119 119),Z4996,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2076 112),Z6804,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3086,(R Z7386 u75 75),Z3086,Z3086⟩⟩,⟨⟨Z336,Z4199,Z336,Z336⟩,⟨(R u32 Z1430 32),Z5259,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),(R (R Z6973 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,Z7533,Z3333,Z3333⟩⟩,⟨⟨(R Z643 u9 9),Z4414,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1604 96),(R Z6035 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2460 48),Z7138,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3533,(R (R (R Z7684 u21 21) u85 85) u119 119),Z3533,Z3533⟩⟩,⟨⟨Z941,Z4711,Z941,Z941⟩,⟨Z1911,(R (R Z6485 u21 21) u85 85),Z1911,Z1911⟩,⟨Z2803,(R Z7262 u74 74),Z2803,Z2803⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4058,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1241 96),Z5070,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2133 u97 97),(R (R Z6827 u21 21) u85 85),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3132 127),Z7421,(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨Z380,Z4258,Z380,Z380⟩,⟨(R u25 Z1473 25),Z5304,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2315,(R Z7012 u119 119),Z2315,Z2315⟩,⟨Z3399,(R (R Z7572 u21 21) u85 85),Z3399,Z3399⟩⟩,⟨⟨Z680,Z4478,Z680,Z680⟩,⟨(R u96 Z1653 96),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2646,(R Z7163 u119 119),Z2646,Z2646⟩,⟨Z3616,Z7789,Z3616,Z3616⟩⟩,⟨⟨Z1001,Z4763,Z1001,Z1001⟩,⟨(R u98 Z1956 98),(R (R Z6719 u21 21) u85 85),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2892 u128 128),(R Z7286 u74 74),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z3830⟩⟩,⟨⟨⟨Z263,Z4102,Z263,Z263⟩,⟨(R u25 Z1317 25),Z5139,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2189,(R Z6865 u119 119),Z2189,Z2189⟩,⟨Z3184,Z7460,Z3184,Z3184⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4315,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1521 32),Z5440,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2344 u110 110),(R (R (R Z7056 u21 21) u75 75) u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3439,(R Z7629 u119 119),Z3439,Z3439⟩⟩,⟨⟨Z747,Z4539,Z747,Z747⟩,⟨(R u100 (R u98 Z1847 98) 100),(R (R Z6301 u21 21) u85 85),(R u100 (R u98 Z1847 98) 100),(R u100 (R u98 Z1847 98) 100)⟩,⟨(R u49 Z2698 49),(R Z7189 u74 74),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3671,Z7820,Z3671,Z3671⟩⟩,⟨⟨Z1037,Z4854,Z1037,Z1037⟩,⟨Z1996,(R (R (R Z6752 u21 21) u74 74) u85 85),Z1996,Z1996⟩,⟨Z2978,(R Z7317 u75 75),Z2978,Z2978⟩,Z3864⟩⟩,⟨⟨⟨Z302,Z4146,Z302,Z302⟩,⟨(R u25 Z1375 25),Z5200,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2232,(R (R (R Z6920 u21 21) u75 75) u85 85),Z2232,Z2232⟩,⟨(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R Z7489 u21 21) u85 85),(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩⟩,⟨⟨Z588,Z4363,Z588,Z588⟩,⟨(R u96 Z1559 96),Z5743,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R Z7095 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3491,(R (R Z7667 u21 21) u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4642,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1873,(R (R Z6458 u21 21) u85 85),Z1873,Z1873⟩,⟨(R Z2759 u50 50),(R Z7220 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3733⟩,⟨⟨(R Z1142 u85 85),Z4930,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2030,Z6780,Z2030,Z2030⟩,⟨(R u127 Z3031 127),(R (R (R Z7340 u21 21) u75 75) u85 85),(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z4026,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨(R u32 Z1210 32),Z5030,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z6811,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3094,(R Z7395 u75 75),Z3094,Z3094⟩⟩,⟨⟨(R Z349 u67 67),Z4211,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1444 96),Z5263,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),(R (R Z6977 u21 21) u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3351,(R Z7542 u119 119),Z3351,Z3351⟩⟩,⟨⟨Z651,Z4427,Z651,Z651⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6070,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2474 112),Z7143,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3555,Z7769,Z3555,Z3555⟩⟩,⟨⟨Z967,Z4723,Z967,Z967⟩,⟨(R Z1919 u97 97),(R (R Z6491 u21 21) u85 85),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2813 u51 51) u63 63),(R (R Z7268 u74 74) u119 119),(R (R Z2813 u51 51) u63 63),(R (R Z2813 u51 51) u63 63)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4070,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1247 96),Z5089,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2140,Z6851,Z2140,Z2140⟩,⟨Z3137,(R (R Z7428 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z386,Z4270,Z386,Z386⟩,⟨(R u25 Z1485 25),Z5357,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2332,Z7029,Z2332,Z2332⟩,⟨Z3418,(R (R Z7576 u21 21) u85 85),Z3418,Z3418⟩⟩,⟨⟨Z697,Z4494,Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6206 u74 74),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2653 u36 36) u51 51),Z7172,(R (R Z2653 u36 36) u51 51),(R (R Z2653 u36 36) u51 51)⟩,⟨Z3620,Z7798,Z3620,Z3620⟩⟩,⟨⟨Z1015,Z4775,Z1015,Z1015⟩,⟨(R u98 Z1963 98),(R Z6731 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2930 113),(R Z7298 u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3847⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4110,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1348,Z5144,Z1348,Z1348⟩,⟨Z2202,Z6877,Z2202,Z2202⟩,⟨Z3202,Z7467,Z3202,Z3202⟩⟩,⟨⟨(R Z485 u2 2),Z4334,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u32 Z1531 32),Z5459,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z7062 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3451,(R (R Z7655 u21 21) u85 85),Z3451,Z3451⟩⟩,⟨⟨Z765,Z4590,Z765,Z765⟩,⟨(R u100 Z1852 100),Z6327,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2724 113),(R Z7196 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3680,(R Z7845 u119 119),Z3680,Z3680⟩⟩,⟨⟨Z1041,Z4906,Z1041,Z1041⟩,⟨Z2007,(R (R Z6760 u74 74) u119 119),Z2007,Z2007⟩,⟨Z2991,(R Z7323 u75 75),Z2991,Z2991⟩,Z3871⟩⟩,⟨⟨⟨Z310,Z4158,Z310,Z310⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨(R Z2239 u75 75),Z6933,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7497 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4378,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1572,Z5879,Z1572,Z1572⟩,⟨(R u112 Z2428 112),Z7101,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3498,(R (R Z7671 u21 21) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4662,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,(R (R Z6465 u21 21) u85 85),Z1886,Z1886⟩,⟨Z2770,(R (R (R Z7230 u21 21) u74 74) u85 85),Z2770,Z2770⟩,Z3759⟩,⟨⟨(R Z1146 u85 85),Z4940,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u48 Z2044 48),Z6787,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3049 u115 115),(R Z7364 u75 75),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u100 Z185 100),Z4038,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u32 Z1218 32),Z5060,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2115,Z6816,Z2115,Z2115⟩,⟨(R Z3103 u128 128),Z7403,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z354,Z4234,Z354,Z354⟩,⟨(R u96 Z1451 96),Z5277,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R (R Z6981 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩,⟨⟨Z665,Z4446,Z665,Z665⟩,⟨(R u96 Z1643 96),Z6118,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2485 112),Z7149,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3566,Z7773,Z3566,Z3566⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4742,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1924,Z6574,Z1924,Z1924⟩,⟨Z2853,(R Z7272 u74 74),Z2853,Z2853⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5100,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2155,Z6857,Z2155,Z2155⟩,⟨Z3156,(R (R Z7432 u21 21) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z404,Z4286,Z404,Z404⟩,⟨(R (R Z1513 u85 85) u89 89),Z5431,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2336,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2336,Z2336⟩,⟨Z3427,(R Z7601 u119 119),Z3427,Z3427⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4518,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1765,(R (R (R Z6245 u21 21) u75 75) u85 85),Z1765,Z1765⟩,⟨(R u100 Z2674 100),(R (R (R (R Z7176 u21 21) u74 74) u75 75) u85 85),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3647,Z7807,Z3647,Z3647⟩⟩,⟨⟨Z1019,Z4791,Z1019,Z1019⟩,⟨Z1977,(R (R Z6736 u21 21) u85 85),Z1977,Z1977⟩,⟨Z2958,(R Z7305 u75 75),Z2958,Z2958⟩,Z3854⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,⟨(R (R Z1356 u74 74) u89 89),Z5160,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2209,Z6887,Z2209,Z2209⟩,⟨(R (R Z3208 u110 110) u128 128),Z7473,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z531,Z4342,Z531,Z531⟩,⟨(R u32 Z1535 32),Z5495,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R (R Z7070 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3456,(R (R Z7659 u21 21) u85 85),Z3456,Z3456⟩⟩,⟨⟨(R Z773 u75 75),Z4610,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z6374,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨Z2743,(R Z7201 u74 74),Z2743,Z2743⟩,Z3703⟩,⟨⟨Z1121,Z4915,Z1121,Z1121⟩,⟨Z2018,(R Z6765 u75 75),Z2018,Z2018⟩,⟨(R Z2997 u114 114),(R (R Z7328 u75 75) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3877⟩⟩,⟨⟨⟨Z320,Z4171,Z320,Z320⟩,⟨(R (R Z1412 u75 75) u89 89),Z5230,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2243 48),Z6946,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3321,(R (R Z7506 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z622,Z4390,Z622,Z622⟩,⟨(R u32 Z1577 32),(R Z5962 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2432 112),(R (R Z7111 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3505,(R (R Z7675 u21 21) u85 85),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4682,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1893,(R (R Z6471 u21 21) u85 85),Z1893,Z1893⟩,⟨Z2780,(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),Z2780,Z2780⟩,Z3763⟩,⟨⟨Z1167,Z4959,Z1167,Z1167⟩,⟨(R u112 (R u100 Z2061 100) 112),Z6791,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3060,(R Z7371 u75 75),Z3060,Z3060⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4002,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4979,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u112 Z2071 112),Z6799,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3080,(R Z7377 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z330,Z4194,Z330,Z330⟩,⟨(R u32 Z1424 32),Z5247,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2266 u36 36),(R (R Z6959 u21 21) u85 85),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3326,(R (R Z7511 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z633,Z4407,Z633,Z633⟩,⟨(R u96 Z1601 96),Z6002,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R (R Z7116 u21 21) u85 85),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,⟨Z3515,(R (R Z7681 u21 21) u85 85),Z3515,Z3515⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4699,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1900,(R (R (R Z6478 u21 21) u85 85) u119 119),Z1900,Z1900⟩,⟨(R Z2786 u114 114),(R Z7258 u74 74),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1235 96),Z5067,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2128,(R (R Z6824 u21 21) u85 85),Z2128,Z2128⟩,⟨(R (R Z3126 u57 57) u63 63),Z7410,(R (R Z3126 u57 57) u63 63),(R (R Z3126 u57 57) u63 63)⟩⟩,⟨⟨Z377,Z4246,Z377,Z377⟩,⟨Z1463,Z5293,Z1463,Z1463⟩,⟨Z2312,(R Z7005 u119 119),Z2312,Z2312⟩,⟨Z3394,(R (R Z7569 u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨Z670,Z4462,Z670,Z670⟩,⟨(R u96 Z1649 96),Z6158,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2519 113),Z7157,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,Z7784,Z3613,Z3613⟩⟩,⟨⟨Z993,Z4757,Z993,Z993⟩,⟨(R Z1950 u34 34),(R Z6615 u119 119),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2887 u119 119) u128 128),(R Z7281 u74 74),(R (R Z2887 u119 119) u128 128),(R (R Z2887 u119 119) u128 128)⟩,Z3827⟩⟩,⟨⟨⟨Z255,Z4094,Z255,Z255⟩,⟨(R u25 Z1313 25),Z5122,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨(R u98 Z2170 98),Z6862,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3180,(R Z7457 u119 119),Z3180,Z3180⟩⟩,⟨⟨Z472,Z4302,Z472,Z472⟩,⟨(R (R Z1518 u85 85) u89 89),Z5437,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2341,(R (R Z7049 u74 74) u119 119),Z2341,Z2341⟩,⟨Z3434,(R Z7619 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z738,Z4530,Z738,Z738⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6278 u75 75) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2687 49),(R (R Z7186 u74 74) u75 75),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3666,(R Z7812 u119 119),Z3666,Z3666⟩⟩,⟨⟨Z1029,Z4811,Z1029,Z1029⟩,⟨Z1990,(R (R Z6748 u74 74) u75 75),Z1990,Z1990⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7313 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3860⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4134,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u25 Z1362 25),Z5194,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2226,(R Z6903 u74 74),Z2226,Z2226⟩,⟨(R u127 Z3256 127),(R Z7485 u119 119),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z567,Z4358,Z567,Z567⟩,⟨(R u96 Z1556 96),Z5681,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R (R Z7083 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3465,(R (R Z7664 u21 21) u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4634,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1864 100),Z6414,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2755 u50 50),(R Z7212 u74 74),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3715⟩,⟨⟨Z1139,Z4926,Z1139,Z1139⟩,⟨(R Z2027 u119 119),(R Z6777 u75 75),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7337 u21 21) u75 75) u85 85),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨Z141,Z4015,Z141,Z141⟩,⟨(R (R Z1200 u85 85) u119 119),Z5007,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2083,Z6805,Z2083,Z2083⟩,⟨Z3087,(R Z7387 u75 75),Z3087,Z3087⟩⟩,⟨⟨Z346,Z4202,Z346,Z346⟩,⟨(R u32 Z1431 32),Z5260,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),(R (R Z6974 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R Z7535 u119 119),Z3335,Z3335⟩⟩,⟨⟨Z645,Z4415,Z645,Z645⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6053 u21 21) u85 85),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2462 48),Z7139,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3540,(R (R Z7685 u21 21) u85 85),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4714,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1912,(R (R Z6486 u21 21) u85 85),Z1912,Z1912⟩,⟨(R (R Z2808 u51 51) u63 63),(R Z7265 u74 74),(R (R Z2808 u51 51) u63 63),(R (R Z2808 u51 51) u63 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4062,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1242 96),Z5071,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2134 u97 97),(R (R Z6828 u21 21) u85 85),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3133 127),(R (R Z7425 u21 21) u85 85),(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨Z382,Z4259,Z382,Z382⟩,⟨(R u25 Z1478 25),Z5305,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨Z2317,Z7016,Z2317,Z2317⟩,⟨Z3412,(R (R Z7573 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z692,Z4482,Z692,Z692⟩,⟨(R u96 Z1655 96),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7166,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3617,(R Z7791 u119 119),Z3617,Z3617⟩⟩,⟨⟨Z1002,Z4769,Z1002,Z1002⟩,⟨(R u98 Z1957 98),Z6724,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2921 113),(R Z7293 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3831⟩⟩,⟨⟨⟨Z267,Z4103,Z267,Z267⟩,⟨Z1324,Z5141,Z1324,Z1324⟩,⟨Z2193,(R Z6870 u119 119),Z2193,Z2193⟩,⟨Z3189,Z7462,Z3189,Z3189⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4318,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5441,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2345 u110 110),(R Z7059 u75 75),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3445,(R (R Z7652 u21 21) u85 85),Z3445,Z3445⟩⟩,⟨⟨Z748,Z4543,Z748,Z748⟩,⟨(R u100 (R u98 Z1848 98) 100),(R (R Z6302 u21 21) u85 85),(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R Z2705 u21 21),(R (R (R Z7190 u21 21) u74 74) u85 85),(R Z2705 u21 21),(R Z2705 u21 21)⟩,⟨Z3672,Z7821,Z3672,Z3672⟩⟩,⟨⟨Z1038,Z4868,Z1038,Z1038⟩,⟨Z1997,(R Z6755 u74 74),Z1997,Z1997⟩,⟨Z2984,(R Z7318 u75 75),Z2984,Z2984⟩,Z3866⟩⟩,⟨⟨⟨Z304,Z4147,Z304,Z304⟩,⟨(R u25 Z1376 25),Z5202,(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2236,(R Z6924 u75 75),Z2236,Z2236⟩,⟨(R (R u127 (R Z3262 u119 119) 127) u128 128),Z7494,(R (R u127 (R Z3262 u119 119) 127) u128 128),(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩⟩,⟨⟨Z590,Z4370,Z590,Z590⟩,⟨(R u96 Z1560 96),Z5744,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),Z7098,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3493,(R (R Z7668 u21 21) u85 85),Z3493,Z3493⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4643,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1875,(R (R Z6461 u21 21) u85 85),Z1875,Z1875⟩,⟨Z2762,(R Z7221 u74 74),Z2762,Z2762⟩,Z3735⟩,⟨⟨(R Z1143 u85 85),Z4931,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u48 Z2032 48),(R (R Z6781 u21 21) u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z3032 127),(R (R (R Z7341 u21 21) u75 75) u85 85),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4030,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R u32 Z1212 32),Z5057,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6812,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3099 u128 128),(R Z7397 u75 75),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z351 u67 67),Z4222,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1445 96),Z5264,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 (R u100 Z2285 100) 112),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨Z3352,Z7545,Z3352,Z3352⟩⟩,⟨⟨Z653,Z4434,Z653,Z653⟩,⟨(R u32 Z1628 32),(R Z6102 u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2476 112),Z7145,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3559,Z7770,Z3559,Z3559⟩⟩,⟨⟨(R Z984 u115 115),Z4733,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R Z1920 u97 97),Z6569,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2841,(R Z7269 u74 74),Z2841,Z2841⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4071,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1250,Z5091,Z1250,Z1250⟩,⟨Z2143,(R Z6852 u119 119),Z2143,Z2143⟩,⟨Z3139,(R (R Z7429 u21 21) u85 85),Z3139,Z3139⟩⟩,⟨⟨Z400,Z4278,Z400,Z400⟩,⟨(R Z1490 u21 21),Z5368,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2333,(R Z7033 u119 119),Z2333,Z2333⟩,⟨Z3420,(R (R Z7577 u21 21) u85 85),Z3420,Z3420⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4498,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6214 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2671 100),(R (R Z7173 u74 74) u75 75),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3642,(R Z7799 u119 119),Z3642,Z3642⟩⟩,⟨⟨Z1016,Z4778,Z1016,Z1016⟩,⟨Z1966,(R Z6732 u75 75),Z1966,Z1966⟩,⟨(R u113 Z2933 113),(R Z7299 u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3848⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4111,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1351,Z5145,Z1351,Z1351⟩,⟨Z2203,(R Z6879 u119 119),Z2203,Z2203⟩,⟨(R (R Z3205 u110 110) u128 128),Z7468,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z518,Z4335,Z518,Z518⟩,⟨(R u32 Z1532 32),Z5473,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R (R Z7064 u75 75) u119 119),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3452,(R (R (R Z7656 u21 21) u85 85) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z766,Z4598,Z766,Z766⟩,⟨(R u100 Z1853 100),Z6350,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7198 u74 74) u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3697,Z7847,Z3697,Z3697⟩⟩,⟨⟨Z1095,Z4909,Z1095,Z1095⟩,⟨Z2010,(R Z6761 u74 74),Z2010,Z2010⟩,⟨(R Z2993 u114 114),(R Z7324 u75 75),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3874⟩⟩,⟨⟨⟨Z314,Z4162,Z314,Z314⟩,⟨(R (R Z1407 u75 75) u89 89),Z5213,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R Z2240 u75 75),(R (R Z6934 u21 21) u85 85),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3317,(R (R Z7503 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u75 75),Z4379,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1573 32),(R Z5887 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),(R Z7103 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,(R (R Z7672 u21 21) u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,(R (R Z6466 u21 21) u85 85),Z1887,Z1887⟩,⟨Z2774,(R (R (R Z7231 u21 21) u74 74) u85 85),Z2774,Z2774⟩,Z3760⟩,⟨⟨Z1147,Z4946,Z1147,Z1147⟩,⟨(R u48 Z2045 48),Z6788,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,(R Z7367 u75 75),Z3052,Z3052⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u100 Z186 100),Z4039,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u32 Z1219 32),Z5061,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2116,(R (R Z6820 u21 21) u85 85),Z2116,Z2116⟩,⟨(R Z3104 u128 128),Z7404,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z356,Z4235,Z356,Z356⟩,⟨(R u96 Z1452 96),Z5279,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2300,Z7001,Z2300,Z2300⟩,⟨Z3378,(R Z7553 u119 119),Z3378,Z3378⟩⟩,⟨⟨Z666,Z4450,Z666,Z666⟩,⟨(R u96 Z1644 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u112 (R Z2487 u110 110) 112) u128 128),Z7150,(R (R u112 (R Z2487 u110 110) 112) u128 128),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩,⟨Z3589,Z7774,Z3589,Z3589⟩⟩,⟨⟨Z989,Z4745,Z989,Z989⟩,⟨Z1934,(R Z6586 u119 119),Z1934,Z1934⟩,⟨Z2864,(R Z7273 u74 74),Z2864,Z2864⟩,Z3820⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4086,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5104,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2158 u34 34),Z6858,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3158,(R (R Z7433 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z405,Z4290,Z405,Z405⟩,⟨(R (R Z1514 u85 85) u89 89),Z5432,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2337,(R Z7044 u74 74),Z2337,Z2337⟩,⟨Z3428,Z7602,Z3428,Z3428⟩⟩,⟨⟨Z724,Z4519,Z724,Z724⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z6246 u21 21) u75 75) u85 85),(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7179 u74 74) u75 75),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3649,(R Z7808 u119 119),Z3649,Z3649⟩⟩,⟨⟨Z1022,Z4799,Z1022,Z1022⟩,⟨Z1978,Z6739,Z1978,Z1978⟩,⟨Z2959,(R Z7307 u75 75),Z2959,Z2959⟩,Z3855⟩⟩,⟨⟨⟨Z293,Z4123,Z293,Z293⟩,⟨(R (R Z1357 u74 74) u89 89),Z5173,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2212,Z6888,Z2212,Z2212⟩,⟨(R (R Z3210 u110 110) u128 128),Z7476,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4346,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z5506,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z7076,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3458,(R (R Z7660 u21 21) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z774,Z4611,Z774,Z774⟩,⟨(R u100 (R u98 Z1858 98) 100),Z6378,(R u100 (R u98 Z1858 98) 100),(R u100 (R u98 Z1858 98) 100)⟩,⟨Z2748,(R (R (R Z7203 u21 21) u74 74) u85 85),Z2748,Z2748⟩,Z3704⟩,⟨⟨Z1133,Z4916,Z1133,Z1133⟩,⟨Z2021,(R Z6766 u75 75),Z2021,Z2021⟩,⟨(R Z2998 u114 114),(R Z7330 u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4174,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1413,Z5235,Z1413,Z1413⟩,⟨(R u48 Z2248 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3322,(R (R Z7507 u21 21) u85 85),Z3322,Z3322⟩⟩,⟨⟨Z626,Z4394,Z626,Z626⟩,⟨(R u32 Z1578 32),Z5970,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u127 (R u112 Z2433 112) 127),(R (R Z7112 u21 21) u85 85),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,⟨Z3506,(R (R Z7676 u21 21) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4683,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1894,(R (R Z6473 u21 21) u85 85),Z1894,Z1894⟩,⟨(R Z2781 u114 114),(R (R (R Z7235 u21 21) u74 74) u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3764⟩,⟨⟨(R Z1172 u21 21),Z4961,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u112 Z2064 112),Z6792,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3061,(R Z7372 u75 75),Z3061,Z3061⟩,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4006,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4985,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z6802 u119 119),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3081,(R (R Z7379 u75 75) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z334,Z4195,Z334,Z334⟩,⟨(R u32 Z1425 32),Z5250,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),Z6964,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3327,Z7531,Z3327,Z3327⟩⟩,⟨⟨Z634,Z4410,Z634,Z634⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6030,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2456 48),(R (R Z7117 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3528,(R (R (R Z7682 u21 21) u85 85) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4702,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1905,(R (R Z6481 u21 21) u85 85),Z1905,Z1905⟩,⟨Z2791,(R Z7259 u74 74),Z2791,Z2791⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4054,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1236 96),Z5068,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2130 u97 97),(R (R (R Z6825 u21 21) u85 85) u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3130 u57 57),(R (R Z7411 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z378,Z4254,Z378,Z378⟩,⟨Z1466,Z5298,Z1466,Z1466⟩,⟨Z2313,Z7009,Z2313,Z2313⟩,⟨Z3395,(R (R Z7570 u21 21) u85 85),Z3395,Z3395⟩⟩,⟨⟨Z671,Z4470,Z671,Z671⟩,⟨(R u96 Z1650 96),Z6162,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z7158,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩,⟨Z3614,Z7785,Z3614,Z3614⟩⟩,⟨⟨Z995,Z4760,Z995,Z995⟩,⟨(R u98 Z1951 98),Z6634,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2890 u119 119) u128 128),(R Z7282 u74 74),(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩,Z3828⟩⟩,⟨⟨⟨Z261,Z4095,Z261,Z261⟩,⟨(R u25 Z1315 25),Z5127,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u98 Z2176 98),Z6863,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3181,Z7458,Z3181,Z3181⟩⟩,⟨⟨Z475,Z4306,Z475,Z475⟩,⟨Z1519,Z5438,Z1519,Z1519⟩,⟨(R Z2342 u110 110),(R Z7050 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3436,(R Z7627 u119 119),Z3436,Z3436⟩⟩,⟨⟨Z739,Z4534,Z739,Z739⟩,⟨(R u100 (R u98 Z1845 98) 100),(R Z6282 u75 75),(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R u49 Z2692 49),(R (R Z7187 u74 74) u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3668,Z7815,Z3668,Z3668⟩⟩,⟨⟨Z1030,Z4817,Z1030,Z1030⟩,⟨Z1992,(R Z6750 u74 74),Z1992,Z1992⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7314 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3861⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4138,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u25 Z1371 25),Z5196,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2227,(R (R (R Z6905 u21 21) u74 74) u85 85),Z2227,Z2227⟩,⟨(R (R u127 (R Z3258 u119 119) 127) u128 128),Z7487,(R (R u127 (R Z3258 u119 119) 127) u128 128),(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩⟩,⟨⟨Z580,Z4359,Z580,Z580⟩,⟨(R u96 Z1557 96),Z5720,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),Z7089,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3488,(R (R Z7665 u21 21) u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4635,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1869 100),(R Z6434 u119 119),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2756 u50 50),(R Z7213 u74 74),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3719⟩,⟨⟨Z1140,Z4928,Z1140,Z1140⟩,⟨(R Z2028 u119 119),(R Z6778 u75 75),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z7338 u21 21) u75 75) u85 85),(R (R (R Z3025 u51 51) u57 57) u63 63),(R (R (R Z3025 u51 51) u57 57) u63 63)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨Z158,Z4018,Z158,Z158⟩,⟨Z1201,Z5008,Z1201,Z1201⟩,⟨Z2084,(R (R Z6806 u21 21) u85 85),Z2084,Z2084⟩,⟨Z3088,(R (R Z7388 u75 75) u119 119),Z3088,Z3088⟩⟩,⟨⟨(R Z347 u67 67),Z4206,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1432 32),Z5261,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R (R Z6975 u21 21) u85 85),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3337,Z7536,Z3337,Z3337⟩⟩,⟨⟨Z647,Z4422,Z647,Z647⟩,⟨(R u96 Z1606 96),(R (R Z6054 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2471 48),(R Z7141 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3542,(R (R Z7686 u21 21) u85 85),Z3542,Z3542⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4715,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1917,(R (R Z6489 u21 21) u85 85),Z1917,Z1917⟩,⟨(R (R Z2809 u51 51) u63 63),(R Z7266 u74 74),(R (R Z2809 u51 51) u63 63),(R (R Z2809 u51 51) u63 63)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4066,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1244 96),Z5077,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2135 u97 97),Z6848,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3134 127),(R (R Z7426 u21 21) u85 85),(R u127 Z3134 127),(R u127 Z3134 127)⟩⟩,⟨⟨Z383,Z4262,Z383,Z383⟩,⟨(R u25 Z1479 25),Z5314,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2318,Z7026,Z2318,Z2318⟩,⟨Z3413,(R (R (R Z7574 u21 21) u85 85) u119 119),Z3413,Z3413⟩⟩,⟨⟨Z694,Z4486,Z694,Z694⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6198 u74 74),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R Z7167 u119 119),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3618,Z7794,Z3618,Z3618⟩⟩,⟨⟨Z1005,Z4772,Z1005,Z1005⟩,⟨Z1960,Z6726,Z1960,Z1960⟩,⟨(R u113 Z2924 113),(R Z7294 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3832⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4106,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1327,Z5142,Z1327,Z1327⟩,⟨Z2200,Z6872,Z2200,Z2200⟩,⟨Z3191,Z7465,Z3191,Z3191⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4322,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5448,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2346 u110 110),(R Z7060 u75 75),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3446,(R (R Z7653 u21 21) u85 85),Z3446,Z3446⟩⟩,⟨⟨Z749,Z4546,Z749,Z749⟩,⟨(R u100 Z1850 100),Z6314,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2712 113),(R Z7193 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3675,(R Z7837 u119 119),Z3675,Z3675⟩⟩,⟨⟨Z1039,Z4870,Z1039,Z1039⟩,⟨Z1999,(R Z6758 u74 74),Z1999,Z1999⟩,⟨Z2985,(R Z7319 u75 75),Z2985,Z2985⟩,Z3868⟩⟩,⟨⟨⟨Z308,Z4154,Z308,Z308⟩,⟨Z1380,Z5203,Z1380,Z1380⟩,⟨(R Z2237 u75 75),(R Z6926 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7495,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z591,Z4371,Z591,Z591⟩,⟨(R u96 Z1561 96),Z5745,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2408 48),Z7099,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3495,(R (R (R Z7669 u21 21) u85 85) u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4650,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1879,(R (R Z6462 u21 21) u85 85),Z1879,Z1879⟩,⟨Z2764,(R Z7226 u74 74),Z2764,Z2764⟩,Z3756⟩,⟨⟨(R Z1144 u85 85),Z4932,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u48 Z2038 48),Z6784,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u127 Z3037 127),(R (R (R Z7342 u21 21) u75 75) u85 85),(R u127 Z3037 127),(R u127 Z3037 127)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z4034,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R u32 Z1215 32),Z5058,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R Z6814 u119 119),Z2110,Z2110⟩,⟨(R Z3100 u128 128),(R (R Z7399 u21 21) u85 85),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z352 u67 67),Z4223,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1446 96),Z5265,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 (R u100 Z2286 100) 112),(R (R Z6979 u21 21) u85 85),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨Z3355,Z7549,Z3355,Z3355⟩⟩,⟨⟨Z657,Z4438,Z657,Z657⟩,⟨(R u32 Z1629 32),(R Z6106 u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2481 112),Z7146,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3560,Z7771,Z3560,Z3560⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4734,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1922 u97 97),Z6570,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2846,(R Z7270 u74 74),Z2846,Z2846⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4074,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u25 Z1255 25),Z5094,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2146,Z6853,Z2146,Z2146⟩,⟨(R u127 Z3145 127),(R (R (R Z7430 u21 21) u85 85) u119 119),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z401,Z4279,Z401,Z401⟩,⟨Z1502,Z5418,Z1502,Z1502⟩,⟨Z2334,Z7036,Z2334,Z2334⟩,⟨Z3422,Z7598,Z3422,Z3422⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4502,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u100 (R u98 Z1749 98) 100),(R Z6222 u74 74),(R u100 (R u98 Z1749 98) 100),(R u100 (R u98 Z1749 98) 100)⟩,⟨Z2672,(R (R Z7174 u74 74) u75 75),Z2672,Z2672⟩,⟨Z3644,Z7801,Z3644,Z3644⟩⟩,⟨⟨Z1017,Z4779,Z1017,Z1017⟩,⟨(R u98 Z1969 98),Z6734,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u113 Z2936 113),(R Z7301 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3849⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,⟨(R (R Z1354 u74 74) u89 89),Z5146,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2204,Z6883,Z2204,Z2204⟩,⟨(R Z3206 u128 128),(R Z7470 u119 119),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z519,Z4338,Z519,Z519⟩,⟨(R u32 Z1533 32),Z5491,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z7068,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3454,(R (R Z7657 u21 21) u85 85),Z3454,Z3454⟩⟩,⟨⟨(R Z771 u75 75),Z4606,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u100 Z1854 100),(R (R Z6353 u21 21) u85 85),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2734,(R Z7199 u74 74),Z2734,Z2734⟩,⟨Z3699,Z7848,Z3699,Z3699⟩⟩,⟨⟨Z1114,Z4910,Z1114,Z1114⟩,⟨Z2014,(R Z6762 u74 74),Z2014,Z2014⟩,⟨(R Z2994 u114 114),(R Z7325 u75 75),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3875⟩⟩,⟨⟨⟨Z315,Z4166,Z315,Z315⟩,⟨(R (R Z1409 u75 75) u89 89),Z5217,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2241 u75 75),Z6937,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3319,(R (R Z7504 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z618,Z4386,Z618,Z618⟩,⟨(R u32 Z1574 32),Z5951,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R (R Z7109 u21 21) u85 85),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,⟨Z3501,(R (R Z7673 u21 21) u85 85),Z3501,Z3501⟩⟩,⟨⟨Z883,Z4674,Z883,Z883⟩,⟨Z1891,(R (R Z6469 u21 21) u85 85),Z1891,Z1891⟩,⟨Z2775,(R (R (R Z7232 u21 21) u74 74) u85 85),Z2775,Z2775⟩,Z3761⟩,⟨⟨Z1148,Z4953,Z1148,Z1148⟩,⟨(R u48 Z2050 48),(R Z6789 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,(R Z7369 u75 75),Z3054,Z3054⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4042,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u32 Z1221 32),Z5062,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2119,(R (R Z6821 u21 21) u85 85),Z2119,Z2119⟩,⟨Z3105,Z7405,Z3105,Z3105⟩⟩,⟨⟨Z365,Z4238,Z365,Z365⟩,⟨(R u96 Z1456 96),Z5280,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2304,Z7002,Z2304,Z2304⟩,⟨Z3384,Z7555,Z3384,Z3384⟩⟩,⟨⟨Z667,Z4454,Z667,Z667⟩,⟨(R u96 Z1645 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z7151,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3591,Z7775,Z3591,Z3591⟩⟩,⟨⟨Z990,Z4746,Z990,Z990⟩,⟨Z1944,Z6602,Z1944,Z1944⟩,⟨Z2865,(R (R Z7274 u74 74) u119 119),Z2865,Z2865⟩,Z3821⟩⟩,⟨⟨⟨Z247,Z4087,Z247,Z247⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R Z2162 u34 34),(R Z6859 u119 119),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3163,Z7453,Z3163,Z3163⟩⟩,⟨⟨(R u65 Z450 65),Z4294,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1515 u89 89),Z5434,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2338,(R Z7045 u74 74),Z2338,Z2338⟩,⟨Z3430,Z7603,Z3430,Z3430⟩⟩,⟨⟨Z735,Z4522,Z735,Z735⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z6247 u21 21) u75 75) u85 85),(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2681,(R (R Z7180 u74 74) u75 75),Z2681,Z2681⟩,⟨Z3651,Z7809,Z3651,Z3651⟩⟩,⟨⟨Z1024,Z4800,Z1024,Z1024⟩,⟨Z1980,Z6741,Z1980,Z1980⟩,⟨Z2962,(R (R (R Z7308 u21 21) u75 75) u85 85),Z2962,Z2962⟩,Z3856⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4126,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5183,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2217,(R (R Z6889 u21 21) u85 85),Z2217,Z2217⟩,⟨(R u127 Z3249 127),Z7477,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4351,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1547 96),Z5592,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z7077,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3460,(R (R Z7661 u21 21) u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z775 u75 75),Z4614,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u100 (R u98 Z1859 98) 100),Z6394,(R u100 (R u98 Z1859 98) 100),(R u100 (R u98 Z1859 98) 100)⟩,⟨Z2749,(R Z7206 u74 74),Z2749,Z2749⟩,Z3706⟩,⟨⟨Z1134,Z4921,Z1134,Z1134⟩,⟨(R Z2024 u119 119),(R (R (R Z6767 u21 21) u75 75) u85 85),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2999,(R (R (R Z7334 u21 21) u75 75) u85 85),Z2999,Z2999⟩,Z3879⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4175,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1418 32),Z5236,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2249 48),Z6953,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3323,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3323,Z3323⟩⟩,⟨⟨Z627,Z4398,Z627,Z627⟩,⟨(R u32 Z1580 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2434 112),(R (R Z7113 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3510,(R (R (R Z7678 u21 21) u85 85) u119 119),Z3510,Z3510⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4686,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1896,(R (R Z6474 u21 21) u85 85),Z1896,Z1896⟩,⟨(R Z2782 u114 114),(R (R (R Z7236 u21 21) u74 74) u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3765⟩,⟨⟨Z1180,Z4962,Z1180,Z1180⟩,⟨(R u112 Z2065 112),Z6793,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3075,(R Z7374 u75 75),Z3075,Z3075⟩,Z3994⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31538 ok31538)
