import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s33543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 9003074048749571244070) (lf 57349)) (node (lf 10920724719606218145800) (lf 7600896314765679738910) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59929625469003) (lf 1157532865903755278) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 675616911664529420) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 3506557) (lf 1062957271581818948) (lf 5033385995)) (node (lf 16443187381) (lf 7822230230848925761582) (lf 16443187381) (lf 16443187381)) (node (lf 14027399313) (lf 141298385141798) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461525) (lf 675618012786769934) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252850312) (lf 9372062961325334003728) (lf 135255768875116) (lf 7674638256168252850312)) (node (lf 8389107757) (lf 9150666024534118629430) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061472918) (lf 1062964971585765458) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732084845) (lf 10066542614) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 9297933718055750565916) (lf 1286173) (lf 1286173)) (node (lf 1459212463588810756) (lf 9372026973210245202010) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9298154428528259072156) (lf 891787497707880456) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3244303) (lf 13288128538) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 1062958370958917682) (lf 4630618117)) (node (lf 7315234829) (lf 7896134291938117009438) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 747686058896179222) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 91268860657676) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112709673787531) (lf 1080973874818842696) (lf 115462009143366) (lf 112709673787531)) (node (lf 135802505322663) (lf 9150422825756193669166) (lf 135802505322663) (lf 135802505322663)) (node (lf 8043744303020015894674) (lf 10805428274) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523800631) (lf 1125977980355690510) (lf 8523800631) (lf 8523800631))) (node (node (lf 17044108140551) (lf 8043492068447412797464) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228309039) (lf 8043744288718243676218) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 17249026170) (lf 14564368585) (lf 14564368585)) (node (lf 9445872510601273245884) (lf 1062931982679687190) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52231030431771) (lf 7600896313666168111132) (lf 52231030431771) (lf 52231030431771)) (node (lf 5302181895) (lf 882794046778015752) (lf 5302181895) (lf 5302181895)) (node (lf 14967038111) (lf 9127215112) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 15838576666) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3178861) (lf 15838576690) (lf 4764917767)) (node (lf 105015105872015) (lf 9371783751342576058408) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 141298384551962) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735119) (lf 7748515293456293724172) (lf 8523735119) (lf 8523735119))) (node (node (lf 17043571204103) (lf 9371648630159615164432) (lf 9002956974950468698186) (lf 17043571204103)) (node (lf 12416639145) (lf 9371909855430677545006) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206597) (lf 1157559257807093828) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280234678) (lf 107761669537806) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782161559) (lf 7896044216647034552344) (lf 118209782161559) (lf 118209782161559)) (node (lf 516153) (lf 9371927884122838220872) (lf 516153) (lf 516153)) (node (lf 67626072629275) (lf 630578717978099720) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056893) (lf 115458787917846) (lf 1056893) (lf 1056893))) (node (node (lf 270367) (lf 9371900838335818137628) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 1157503178955145228) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105567) (lf 8707754990291166740488) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 91266847490086) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 891820485741428804) (lf 110512261177481)) (node (lf 11879702673) (lf 9150503889449974857772) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 134151224066074) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 945832894944395276) (lf 16846315731) (lf 16846315731))) (node (node (lf 113811198697611) (lf 8043564121643404345360) (lf 129756465823826) (lf 113811198697611)) (node (lf 67623924949019) (lf 8855392017465150701620) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415315) (lf 945866983227408458) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702429936701104186) (lf 8707809036785230168078) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 119307280507017) (lf 6862900449926877265948) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515681) (lf 9372062994310682837068) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 78074452492296) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 107756703334426) (lf 3326211) (lf 3326211))) (node (node (lf 125356406538372) (lf 7379481342685233922078) (lf 125356406538372) (lf 125356406538372)) (node (lf 113813212455051) (lf 17248124940) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925315) (lf 9127706632) (lf 1925315) (lf 1925315)) (node (lf 3326259) (lf 8707773021182350671910) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1125991174495911974) (lf 1138821)) (node (lf 11342766217) (lf 8855274911780210950174) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939109294114947084) (lf 10805690382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 675616917301673996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3506559) (lf 1098986069003452484) (lf 13624270987)) (node (lf 31339772796967) (lf 6863008546213539004462) (lf 31339772796967) (lf 31339772796967)) (node (lf 185823237144659) (lf 1125991177113255974) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040563618513076) (lf 82472901722126) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1946361861) (lf 6862891440528599253016) (lf 16778215534) (lf 1946361861)) (node (lf 12685107357) (lf 9372080996614564446262) (lf 12685107357) (lf 12685107357)) (node (lf 5973401673) (lf 1157559258746617938) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419804) (lf 1125982378402201622) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237069837) (lf 7600842270470639566876) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111478853765) (lf 88520082333708) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376087583) (lf 74774172876808) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 1107994367903711258) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 945866977925742642) (lf 13221568645)) (node (lf 12684992653) (lf 8043735266125826129950) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629901) (lf 909815645481811990) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 882782497342373900) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112710479126669) (lf 5756068777307456864272) (lf 129755660517446) (lf 112710479126669)) (node (lf 1107989974287310998) (lf 9371864819434403758126) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1744981) (lf 141303753916466) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 8707610878401625505806) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447000599) (lf 7527046284777389129752) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341871) (lf 9150566947541339553850) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 1157562559026380908) (lf 14564270233) (lf 14564270233)) (node (lf 69827243663423) (lf 1125982378402398230) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86441664369572614550798358) (lf 9150422815860589019164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 113263121064130) (lf 945844441561317384) (lf 113263121064130) (lf 113263121064130)) (node (lf 778333) (lf 1125974681821003784) (lf 778333) (lf 778333)) (node (lf 3244315) (lf 16778215450) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 16778215474) (lf 40133852209159)) (node (lf 104465417232526) (lf 9372080988917983051816) (lf 104465417232526) (lf 104465417232526)) (node (lf 114912858267791) (lf 107762944606234) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991998988336) (lf 9224254819355742208012) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 43433863553039) (lf 7379409277394614468624) (lf 135253487173706) (lf 43433863553039)) (node (lf 12416622745) (lf 9150666020136072118318) (lf 12416622745) (lf 12416622745)) (node (lf 1098997070630109380) (lf 1157562556342026308) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872528070710259286072) (lf 7453376396575170412558) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118209782210711) (lf 9371864807339775852568) (lf 118209782210711) (lf 118209782210711)) (node (lf 1056817) (lf 7896161338824648720460) (lf 1056817) (lf 1056817)) (node (lf 121510733439179) (lf 7748263089678137262088) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 134150485868566) (lf 2105597) (lf 2105597))) (node (node (lf 1319071) (lf 9298140883638609985564) (lf 1319071) (lf 1319071)) (node (lf 972891882211819716) (lf 141296639623180) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2105565) (lf 8707773004689676255240) (lf 2105565) (lf 2105565)) (node (lf 3162411) (lf 107763280150566) (lf 3162411) (lf 3162411)))) (node (node (node (lf 900812294115631236) (lf 3473785) (lf 9002920942854914785348) (lf 900812294115631236)) (node (lf 16174686381) (lf 8855392013067104190508) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 141304022384666) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 129751768203276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837190414786698) (lf 9371765723749927010320) (lf 137453047332946) (lf 927837190414786698)) (node (lf 137451705696443) (lf 8855274924974350483510) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976631495) (lf 1062960573539254346) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140459) (lf 9530359822) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 7969822190145161576584) (lf 7895918118056491204636) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105505) (lf 9150666037728258162766) (lf 2105505) (lf 2105505)) (node (lf 6241820701) (lf 675614712641273864) (lf 6241820701) (lf 6241820701)) (node (lf 3482023) (lf 129749620244506) (lf 3482023) (lf 3482023))) (node (node (lf 30239724199943) (lf 8855220868584682405918) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 1098966829160628236) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941733) (lf 1062924286232985608) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 115459861659686) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3293515) (lf 13153894450) (lf 1597579)) (node (lf 12416524425) (lf 7600959365160463040542) (lf 12416524425) (lf 12416524425)) (node (lf 121509793849541) (lf 88520216395790) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441399271468) (lf 891789696731136012) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 24740957921293) (lf 878304192388087836) (lf 9224480030123436720196) (lf 24740957921293)) (node (lf 65424633258007) (lf 9150404811357684154414) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605092925651) (lf 108862456250418) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298276040562678857908) (lf 78068681228302) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5704687641) (lf 8043483061248158040088) (lf 9224471044914414518380) (lf 5704687641)) (node (lf 16980091061) (lf 8855355991966666555450) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 901153) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 91269531746326) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853224588) (lf 7822230220953321111580) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 7822338331541218279556) (lf 137449759055994) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6375989279) (lf 7231871349203642138632) (lf 6375989279) (lf 6375989279)) (node (lf 3178773) (lf 111058056986650) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1107996566926999602) (lf 1006706695)) (node (lf 1433647) (lf 9150566932148176764958) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 88520753266710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 9395650572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6346382602072256233604) (lf 9371630615761105649680) (lf 137452242026566) (lf 6346382602072256233604)) (node (lf 3825655833) (lf 9150512897748741242926) (lf 3825655833) (lf 3825655833)) (node (lf 64327672045637) (lf 909834887673495620) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775308983) (lf 909805195020877838) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832446984199) (lf 7822230218754297856024) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819325087) (lf 9298239979323086733370) (lf 12819325087) (lf 12819325087)) (node (lf 51133398212635) (lf 141304022384750) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204578889951) (lf 882787997719232534) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 122606218043535) (lf 9371846795140289593372) (lf 122606218043535) (lf 122606218043535)) (node (lf 48933166964805) (lf 88519813742600) (lf 48933166964805) (lf 48933166964805)) (node (lf 761937) (lf 107761266884616) (lf 761937) (lf 761937)) (node (lf 3375389) (lf 135247849963546) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 134148204118066) (lf 40134926082057)) (node (lf 7583703087) (lf 9371729710346070769708) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 115459526115354) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663525040) (lf 8707754992490189996044) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 81605370723237347941498886) (lf 9371702673355143708688) (lf 9076861044835752968266) (lf 81605370723237347941498886)) (node (lf 16711622809) (lf 9372062977818008420398) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 13288874054) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 891790798927478798) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419859607) (lf 9150666008041444212760) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564849) (lf 9298113888429124780108) (lf 1564849) (lf 1564849)) (node (lf 138003407855819) (lf 9224002615577585745928) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 9003074039953478221846) (lf 3187075) (lf 3187075))) (node (node (lf 12148121769) (lf 9372080982320913285148) (lf 12148121769) (lf 12148121769)) (node (lf 1663051) (lf 882794047046451212) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 9224281838754483224584) (lf 1777825) (lf 1777825)) (node (lf 3309867) (lf 108862791794726) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 8707809066472044118084) (lf 1006739467)) (node (lf 1378133375436881971) (lf 9298140892434703007788) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448525) (lf 909818394999078950) (lf 14027448525) (lf 14027448525)) (node (lf 1675407238955171892) (lf 137448349712396) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9346855575561) (lf 9371846788543219826704) (lf 9224435001823744327762) (lf 9346855575561)) (node (lf 4094124085) (lf 7822338321638029361206) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 1098989370558283850) (lf 135804116164759) (lf 135804116164759)) (node (lf 138004481663163) (lf 1062927584767868942) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 50031738724379) (lf 9297870667660967264284) (lf 50031738724379) (lf 50031738724379)) (node (lf 1663171) (lf 9372081009808703979598) (lf 1663171) (lf 1663171)) (node (lf 14832853197) (lf 7305586267904576503816) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 909834881834975258) (lf 3178761) (lf 3178761))) (node (node (lf 10846928735012546469894) (lf 7896017198347805163550) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8634004080183119200394) (lf 1157562552583929868) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974959) (lf 9076897037348888281096) (lf 974959) (lf 974959)) (node (lf 3473729) (lf 9076743931454231822374) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 872488965) (lf 3359055) (lf 1126007667169984562) (lf 872488965)) (node (lf 163831125213194) (lf 7822338308443889827870) (lf 163831125213194) (lf 163831125213194)) (node (lf 121509793849485) (lf 1157560353694859278) (lf 121509793849485) (lf 121509793849485)) (node (lf 130307900154029) (lf 1125976880844062732) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217805837) (lf 981891931754414110) (lf 909835983762571334) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 7822257252446690033710) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410953375891) (lf 141301337702450) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827109511223) (lf 9529671694) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1243039678521868292) (lf 6862900447727854010392) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 4228341815) (lf 8855364999165921312826) (lf 4228341815) (lf 4228341815)) (node (lf 14564384981) (lf 17248977012) (lf 14564384981) (lf 14564384981)) (node (lf 139104664527069) (lf 891795194289471510) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 34636696870935) (lf 8043600157037493141532) (lf 34636696870935) (lf 34636696870935)) (node (lf 1630279) (lf 725162012505718792) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 882780298319118344) (lf 17114587355) (lf 17114587355)) (node (lf 3211543) (lf 1062964968028782618) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1543626759) (lf 3473761) (lf 115456103563314) (lf 1543626759)) (node (lf 7449468943) (lf 9372026940224896368670) (lf 7449468943) (lf 7449468943)) (node (lf 43435743043599) (lf 1157560354231730198) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584210991) (lf 1107962482066341900) (lf 7584210991) (lf 7584210991))) (node (node (lf 7527046286980775231620) (lf 6862891436130552741904) (lf 1107994367904038982) (lf 7527046286980775231620)) (node (lf 3825541145) (lf 9150539919346505515054) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 1157554859760517188) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371822294) (lf 78072707956750) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10256777044239291965446) (lf 7600878297068635340824) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325175) (lf 9371864833728054919240) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 1157562559697469558) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118423230) (lf 108861718052886) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 999903581619609750) (lf 9371864809538799108124) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12101460473106039095304) (lf 1107974028146950152) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 106390194915959185433296928) (lf 9224254817156718952456) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490077) (lf 882796790993535014) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 1126035154961088562) (lf 79791760605869319544422404)) (node (lf 7583703081) (lf 9371783753541599313964) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 129753177489434) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846332147) (lf 111060070252556) (lf 16846332147) (lf 16846332147))) (node (node (lf 113810124972175) (lf 9371720687753653223440) (lf 1126010965705211978) (lf 113810124972175)) (node (lf 4228341811) (lf 7379535397975390371892) (lf 4228341811) (lf 4228341811)) (node (lf 65426781003799) (lf 108862456578118) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 111060204470286) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 3825410071) (lf 6346391615862070296604) (lf 3825410071) (lf 3825410071)) (node (lf 1548465) (lf 9371927886321861476428) (lf 1548465) (lf 1548465)) (node (lf 1126021967399051466) (lf 7231763262812585050120) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3260675) (lf 11140382746) (lf 3260675) (lf 3260675))) (node (node (lf 15369412781) (lf 8043555122140730982430) (lf 15369412781) (lf 15369412781)) (node (lf 1486237360156401674) (lf 1157536164304470028) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1925349) (lf 9002956938666584981512) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 9076689888258703278118) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1812062219) (lf 3342715) (lf 13154238532) (lf 1812062219)) (node (lf 1482805) (lf 9298276000423524368428) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 17248337958) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028053) (lf 1125976880844750860) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072136) (lf 8855364976076177129488) (lf 9224471030620763357266) (lf 82209907429036952849072136)) (node (lf 4094074925) (lf 9371900852629469298742) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 1126010968322555978) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372081034554964132026) (lf 1125977980356378638) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404224882845128286218) (lf 6862963500321660567580) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 46734412128261) (lf 9150666042126304673878) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353237) (lf 9076473698983914684424) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 1107993268392067098) (lf 3244301) (lf 3244301))) (node (node (lf 11678318759) (lf 8043600158137004769310) (lf 11678318759) (lf 11678318759)) (node (lf 44535388921925) (lf 747686058359308302) (lf 44535388921925) (lf 44535388921925)) (node (lf 974887) (lf 7453124193896525578252) (lf 974887) (lf 974887)) (node (lf 3178821) (lf 134151559610406) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 9224434977634488516646) (lf 90117)) (node (lf 1333096279248805896) (lf 7822257243650597011486) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 59928551710733) (lf 891801246435426318) (lf 59928551710733) (lf 59928551710733)) (node (lf 137454793089226) (lf 675616913275142156) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 614411) (lf 3539325) (lf 9003074065242245660740) (lf 614411)) (node (lf 16443220149) (lf 9150395804158429397038) (lf 16443220149) (lf 16443220149)) (node (lf 16174948497) (lf 1098969579348983846) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461493) (lf 7231799294908138962958) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7674638256168252833928) (lf 9372080975723843518480) (lf 137454792163436) (lf 7674638256168252833928)) (node (lf 8389107741) (lf 9372026953419035902006) (lf 8389107741) (lf 8389107741)) (node (lf 9076798001593970114710) (lf 1157554860700041298) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732084797) (lf 1062931982679490582) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1946378253) (lf 9371720694350722990108) (lf 1946378253) (lf 1946378253)) (node (lf 1459212463857246212) (lf 9298276037806919712880) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 6376087639) (lf 945830694041632776) (lf 6376087639) (lf 6376087639)) (node (lf 3293455) (lf 1062958370958917658) (lf 3293455) (lf 3293455)))) (node (node (node (lf 565253) (lf 3293523) (lf 108859033698354) (lf 565253)) (node (lf 11068532865974057410572) (lf 8043708244528061857822) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629957) (lf 1157516373765963798) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 747674511339733004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112710479093899) (lf 1144026468625399884) (lf 8707809067571555745862) (lf 112710479093899)) (node (lf 135801968320663) (lf 9297996778346138517550) (lf 135801968320663) (lf 135801968320663)) (node (lf 8929188018558074372242) (lf 17247879218) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 747675606824828942) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650343447) (lf 9371657641756916432920) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 9298122885732774887482) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 141303082762348) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 82470754467862) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 7822257242551085383708) (lf 34636696838159) (lf 34636696838159)) (node (lf 5839052807) (lf 1157532865501102088) (lf 5839052807) (lf 5839052807)) (node (lf 17114587343) (lf 1062924286098292744) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 901146) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3244397) (lf 901170) (lf 4765048839)) (node (lf 855780697969049742) (lf 9371864816135868874792) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 10804936730) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735087) (lf 107761535320076) (lf 8523735087) (lf 8523735087))) (node (node (lf 25839664226311) (lf 6346391609265000529936) (lf 129755928952906) (lf 25839664226311)) (node (lf 12416639129) (lf 8855419035764380090414) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 1107993271278157892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 882783599672721422) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488019) (lf 8043618169236979400728) (lf 100615985488019) (lf 100615985488019)) (node (lf 516145) (lf 9372026963314640552008) (lf 516145) (lf 516145)) (node (lf 104576584825608357357961290) (lf 7231754255613330292744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056889) (lf 945838392502534166) (lf 1056889) (lf 1056889))) (node (node (lf 270365) (lf 8043744272225569259548) (lf 270365) (lf 270365)) (node (lf 119310502125705) (lf 725162012774154252) (lf 119310502125705) (lf 119310502125705)) (node (lf 1826977) (lf 9224263824355973709832) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 1107976775717503014) (lf 3424553) (lf 3424553)))) (node (node (node (lf 110512261243017) (lf 3408249) (lf 7748542345840383574084) (lf 110512261243017)) (node (lf 16174686383) (lf 9371864818334892130348) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 141303619682330) (lf 7583965263) (lf 7583965263)) (node (lf 1126035163149394130) (lf 9002956940865608237068) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 113811198828687) (lf 8855220860888101011472) (lf 14093762642) (lf 113811198828687)) (node (lf 8254873627) (lf 9298140896832749518900) (lf 8254873627) (lf 8254873627)) (node (lf 135804250415303) (lf 1157540566511796298) (lf 135804250415303) (lf 135804250415303)) (node (lf 1702428837122097210) (lf 945833994456023054) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 828750302635278472) (lf 7526983236581629083676) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2105529) (lf 9372081008709192351820) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 8707502788712033533960) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 108856349179930) (lf 3350935) (lf 3350935))) (node (node (lf 125356406571140) (lf 7600842271570151194654) (lf 125356406571140) (lf 125356406571140)) (node (lf 129207314784459) (lf 1157554856002420748) (lf 129207314784459) (lf 129207314784459)) (node (lf 133056612303042) (lf 134149546344456) (lf 133056612303042) (lf 133056612303042)) (node (lf 3359031) (lf 909818391576526886) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 891820483057057842) (lf 1204357)) (node (lf 97318121824393) (lf 9150422816960100646942) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 17248141326) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 747674506507796492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 111060205011083) (lf 3539327) (lf 1107993268392411204) (lf 111060205011083)) (node (lf 34638307680295) (lf 7600878309163263246382) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505580115) (lf 1157562554328760358) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040563618382004) (lf 675618016813301774) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3557007385) (lf 7526974227183351070744) (lf 137455463252086) (lf 3557007385)) (node (lf 16980091067) (lf 7822320309438543102010) (lf 16980091067) (lf 16980091067)) (node (lf 8120901719) (lf 1157560358258262098) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658419772) (lf 747680004871340054) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280076) (lf 8043564128240474112028) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747289221) (lf 2105377) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054863) (lf 1107960283042889736) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 1126008766681628698) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155205) (lf 3490135) (lf 13556596786) (lf 1155205)) (node (lf 15906349229) (lf 9371900839435329765406) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132676) (lf 1157540563022135318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167084) (lf 891789696731332620) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 112711552868493) (lf 6641512492847125954576) (lf 13288456262) (lf 112711552868493)) (node (lf 1107986675685179542) (lf 7822347324439237607470) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 64327135158341) (lf 137449758998578) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775538359) (lf 9224119712466432475150) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 30238650327047) (lf 9371720692151699734552) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 9298140900131284402234) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 135250735710318) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711704186634616894) (lf 7748515298953851863062) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86441664369572614550798350) (lf 9297996768450533867548) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117661167575234) (lf 10805641224) (lf 117661167575234) (lf 117661167575234)) (node (lf 778329) (lf 7305793433487435923464) (lf 778329) (lf 778329)) (node (lf 3277083) (lf 129749754937370) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 129749754937394) (lf 13745036271621)) (node (lf 104465350049934) (lf 7527055302971760164908) (lf 104465350049934) (lf 104465350049934)) (node (lf 122609439695047) (lf 108862456250394) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161132323012656) (lf 7453376395475658784780) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 43433863667727) (lf 7526983229984559317008) (lf 137452510462026) (lf 43433863667727)) (node (lf 16711622837) (lf 9298239972726016966702) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653364932) (lf 909835987185123398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710125068344) (lf 7748524301755060109326) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 819742003801809042) (lf 7896134288639582126104) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 96718788214909369626001440) (lf 8043735291414593568844) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003542139091) (lf 76974940848136) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 135249997512726) (lf 2105593) (lf 2105593))) (node (node (lf 1319069) (lf 9371927859933582409756) (lf 1319069) (lf 1319069)) (node (lf 7969930299079227113608) (lf 747686058225090572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810593) (lf 909801898902110216) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 882796793812254758) (lf 3195179) (lf 3195179)))) (node (node (node (lf 900812294652502148) (lf 3506553) (lf 9076707919149887209540) (lf 900812294652502148)) (node (lf 11879653521) (lf 9371900847131911159852) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 141298384650278) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 9396142092) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354318991) (lf 8043618164838932889616) (lf 1062964968163213394) (lf 927837191354318991)) (node (lf 137451705696443) (lf 9297996782744185028662) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804653068499) (lf 1157554860163170378) (lf 135804653068499) (lf 135804653068499)) (node (lf 139105067229403) (lf 134149948997646) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 972878685320454280) (lf 8043492070646436053020) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 9445588753034933305504) (lf 9298239990318203011150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369933) (lf 6124994647185017716744) (lf 8389369933) (lf 8389369933)) (node (lf 3514795) (lf 7382384666) (lf 3514795) (lf 3514795))) (node (node (lf 3691372583) (lf 6715425577628246376478) (lf 3691372583) (lf 3691372583)) (node (lf 120410416439435) (lf 1157559254048997388) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443547845) (lf 9003074032256896827400) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 8707809049979369701414) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 107759522054194) (lf 1597587)) (node (lf 828759099802173576) (lf 8043681222930297585694) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 130305886871749) (lf 141296774529038) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 9395453964) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42333143965709) (lf 963877533110681628) (lf 7748542346939895201862) (lf 42333143965709)) (node (lf 65424633159703) (lf 9297978763947629002798) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211795902611) (lf 111061479538738) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 882783596853805070) (lf 2023543) (lf 2023543))) (node (node (lf 3557007365) (lf 9371648634557661675544) (lf 1126034055449444462) (lf 3557007365)) (node (lf 12684992669) (lf 9298077849736501100602) (lf 12684992669) (lf 12684992669)) (node (lf 8120901705) (lf 1319022) (lf 8120901705) (lf 8120901705)) (node (lf 139105067245805) (lf 8707610882799672016918) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990895282853224588) (lf 8043591149838238384156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8412634141899923931268) (lf 725156514947497992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523603999) (lf 7748380183268449107976) (lf 8523603999) (lf 8523603999)) (node (lf 3277077) (lf 1098989367538040858) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1126010965704917042) (lf 1543577607)) (node (lf 3154436111) (lf 9298140884738121613342) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 141297311399958) (lf 1695823) (lf 1695823)) (node (lf 9298240007367613317292) (lf 1062926485121548300) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7526974222789667537028) (lf 5829873768000938803216) (lf 1062958371093446726) (lf 7526974222789667537028)) (node (lf 8120639543) (lf 9298086850338686091310) (lf 8120639543) (lf 8120639543)) (node (lf 7852433477) (lf 13154656324) (lf 7852433477) (lf 7852433477)) (node (lf 140204310421719) (lf 945833992576712718) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256632915856673923078) (lf 7896017195049270280216) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 17114325179) (lf 9372026955618059157562) (lf 17114325179) (lf 17114325179)) (node (lf 67626206978075) (lf 1108019659557224564) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578889919) (lf 9076680872263355498518) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 122608365592727) (lf 8043699236229295472668) (lf 122608365592727) (lf 122608365592727)) (node (lf 40136939708425) (lf 141296371875848) (lf 40136939708425) (lf 40136939708425)) (node (lf 1056857) (lf 882780301137838088) (lf 1056857) (lf 1056857)) (node (lf 3391773) (lf 137447141654554) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 135247849963570) (lf 79790579942186610048679940)) (node (lf 3288702993) (lf 9371765739143089799212) (lf 3288702993) (lf 3288702993)) (node (lf 999913480378728646) (lf 141301337702426) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 140753663295664) (lf 891789699415851020) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 81605370723245044522893318) (lf 6420241635954756255760) (lf 9224434997425697816650) (lf 81605370723245044522893318)) (node (lf 1531963) (lf 9372080992216517935150) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 13288611910) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058410315055288) (lf 9002902898769591320590) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963870386419851410) (lf 9372026936926361485336) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564833) (lf 9371900864724097204300) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675210) (lf 5534662808028219293704) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 91262820859930) (lf 3195139) (lf 3195139))) (node (node (lf 11611218053) (lf 8043537107742221467678) (lf 11611218053) (lf 11611218053)) (node (lf 50033081294923) (lf 1157532865769537548) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105553) (lf 115457848393736) (lf 2105553) (lf 2105553)) (node (lf 3326251) (lf 8707755006783841157158) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1812045835) (lf 3244411) (lf 945863681269973060) (lf 1812045835)) (node (lf 168228903354419) (lf 9371927868729675431980) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448521) (lf 1157536166049300518) (lf 14027448521) (lf 14027448521)) (node (lf 139104664576213) (lf 1062926485256241164) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898505) (lf 7600977371862391160848) (lf 1108000964973805650) (lf 44531361898505)) (node (lf 4094124077) (lf 7896125297933001785398) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 1157559258209747018) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034555501134042) (lf 9076861011850404134926) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 32437673615371) (lf 9371657643955939688476) (lf 32437673615371) (lf 32437673615371)) (node (lf 1728707) (lf 9371927890719907987540) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 7748308125674411048968) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 945863679390810138) (lf 3211529) (lf 3211529))) (node (node (lf 100617059377319) (lf 8043591150937750011934) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058123378647646346) (lf 725162012908371982) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 909383) (lf 639588114645499916) (lf 909383) (lf 909383)) (node (lf 3506497) (lf 9224317884044176670758) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 73733) (lf 3457359) (lf 909835981346619442) (lf 73733)) (node (lf 163831125229578) (lf 8043699237328807100446) (lf 163831125229578) (lf 163831125229578)) (node (lf 130305886871693) (lf 1125988427059118094) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 747674507313201164) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017446539126980612) (lf 900827139535339566) (lf 9002920943954426413126) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 7896044228741662457902) (lf 101717107859607) (lf 101717107859607)) (node (lf 133605092909203) (lf 1318962) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 1062927584632979470) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243039680132481028) (lf 7600770210677578252312) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 4228341807) (lf 9298086856935755857978) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 16510099574) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131196) (lf 909809593067388950) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882915351) (lf 9371765730346996776988) (lf 52228882915351) (lf 52228882915351)) (node (lf 47834058006599) (lf 88519813054472) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 891787497708077064) (lf 14967070879) (lf 14967070879)) (node (lf 3277079) (lf 115456103563290) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 1098993765584617522) (lf 2617368583)) (node (lf 61026049777679) (lf 9298275992726942973982) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556239) (lf 1125988427595989014) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 1125976880844259340) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980976582788) (lf 7600761199080276983824) (lf 1126008766681956422) (lf 7527046286980976582788)) (node (lf 8120639529) (lf 9298113871936450363438) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 107762944950340) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371822262) (lf 7305793436785970806798) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 87421443301523) (lf 9371765728147973521432) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226783) (lf 8855365006862502707272) (lf 12819226783) (lf 12819226783)) (node (lf 67626072694859) (lf 5239505895649074839560) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153061708849987774) (lf 111060741341206) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 999903581619609742) (lf 8043708243428550230044) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12101460473106039078920) (lf 1125988426656464904) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827037) (lf 7453376393276635529224) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 891803990382493734) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110510650499205) (lf 3309941) (lf 7453376426261984362564) (lf 110510650499205)) (node (lf 7583703057) (lf 9371846803936382615596) (lf 7583703057) (lf 7583703057)) (node (lf 999913480378695822) (lf 141303082745882) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16443662547) (lf 909804097925365772) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198713999) (lf 6715398548333900709904) (lf 9076897073632771997770) (lf 113811198713999)) (node (lf 4228341787) (lf 7822257255745224917044) (lf 4228341787) (lf 4228341787)) (node (lf 103367511432038939215052822) (lf 1098987171535028294) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 8707773007988211138574) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 5972893719) (lf 6420178592157042720796) (lf 5972893719) (lf 5972893719)) (node (lf 1548449) (lf 9150666036628746534988) (lf 1548449) (lf 1548449)) (node (lf 1126020867820241098) (lf 7305550239107557474312) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3285391) (lf 1062940778772611098) (lf 3285391) (lf 3285391))) (node (node (lf 98967590600836) (lf 9371720695450234617886) (lf 98967590600836) (lf 98967590600836)) (node (lf 1486237360290619402) (lf 945844441829752844) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1990885) (lf 9076743914961557405704) (lf 1990885) (lf 1990885)) (node (lf 3227955) (lf 9224263840848648126502) (lf 3227955) (lf 3227955)))) (node (node (node (lf 122891) (lf 3375485) (lf 134153572876356) (lf 122891)) (node (lf 3825639475) (lf 9372062976718496792620) (lf 3825639475) (lf 3825639475)) (node (lf 16174948557) (lf 1062940782329954342) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028021) (lf 9076897039547911536652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849055752) (lf 9150666003643397701648) (lf 9224480037820018114642) (lf 82209907429036952849055752)) (node (lf 4094074909) (lf 9371909859828724056118) (lf 4094074909) (lf 4094074909)) (node (lf 8191327264458147414166) (lf 1157562556744679498) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 747680004065935382) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10404368998033204142090) (lf 7527046286976412385308) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1459212463857270853) (lf 9372026971011221946454) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832803997) (lf 9224047651573859532808) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 1126007667169984538) (lf 3293453) (lf 3293453))) (node (node (lf 12215189671) (lf 9371765731446508404766) (lf 12215189671) (lf 12215189671)) (node (lf 59928820162635) (lf 1157516373229092878) (lf 59928820162635) (lf 59928820162635)) (node (lf 581671) (lf 7748272099076415275020) (lf 581671) (lf 581671)) (node (lf 3227973) (lf 135251071254566) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 1098969576329035814) (lf 90119)) (node (lf 11879653543) (lf 7896044219945569435678) (lf 11879653543) (lf 11879653543)) (node (lf 59928820162629) (lf 909815644944941070) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 7231799293808627335180) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3359103) (lf 9076861041537218084932) (lf 9597722763)) (node (lf 134153036562613) (lf 9297969756748374245422) (lf 134153036562613) (lf 134153036562613)) (node (lf 1728595) (lf 1157559255793827878) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 7305586271203111387150) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 5829873772398985314328) (lf 16375513198) (lf 14161207443)) (node (lf 12685107381) (lf 9298276005921082507318) (lf 12685107381) (lf 12685107381)) (node (lf 1777753) (lf 115459526344786) (lf 1777753) (lf 1777753)) (node (lf 68727329366109) (lf 82470754271254) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4093878299) (lf 6862972507520915324956) (lf 4093878299) (lf 4093878299)) (node (lf 117111747322053) (lf 9372063014101892137072) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087631) (lf 9127018504) (lf 6376087631) (lf 6376087631)) (node (lf 3375377) (lf 108859033698330) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3342675) (lf 1098987168514752562) (lf 9463472261)) (node (lf 11879686285) (lf 8855364983772758523934) (lf 11879686285) (lf 11879686285)) (node (lf 121509793800333) (lf 88520752775190) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 9002758782482003574796) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835723) (lf 963886881576763476) (lf 945864780781600838) (lf 112711552835723)) (node (lf 855785096552431766) (lf 9371783754641110941742) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8929206032956583854226) (lf 141303619682354) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 7231871352502177021966) (lf 7986667575) (lf 7986667575))) (node (node (lf 47830836387863) (lf 6641602569237720039448) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341879) (lf 9371909862027747311674) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 1157559260491448428) (lf 14564368537) (lf 14564368537)) (node (lf 69827243729007) (lf 1098960780235522070) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 52228882882575) (lf 8043618171436002656284) (lf 52228882882575) (lf 52228882882575)) (node (lf 118211393167559) (lf 891801246032773128) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 74774173073416) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 16375513114) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3309933) (lf 16375513138) (lf 1122313)) (node (lf 104465417232550) (lf 9371927866530652176424) (lf 104465417232550) (lf 104465417232550)) (node (lf 114912858300615) (lf 8657453082) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438094895) (lf 882782500161093644) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 25840603766799) (lf 6715326490739862650896) (lf 13556891722) (lf 25840603766799)) (node (lf 16711622839) (lf 9298140893534214635566) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 1157560357318737988) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 66528305946681) (lf 9076680867865308987406) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118208171532435) (lf 9371783742546483036184) (lf 118208171532435) (lf 118208171532435)) (node (lf 499761) (lf 8855365009061525962828) (lf 499761) (lf 499761)) (node (lf 104576584825608357357961242) (lf 7305541231908302716936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056881) (lf 129752439291926) (lf 1056881) (lf 1056881))) (node (node (lf 270361) (lf 8855419025868775440412) (lf 270361) (lf 270361)) (node (lf 114912455598217) (lf 1157507577001721868) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810649) (lf 7748542312855034740744) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 1125991174495420454) (lf 3457321) (lf 3457321)))) (node (node (node (lf 756688309946753156) (lf 3424633) (lf 111063828348996) (lf 756688309946753156)) (node (lf 11879686313) (lf 8855364991469339918380) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 141303753916442) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 9076743917160580661260) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908618) (lf 9371729694952907980816) (lf 134154512400466) (lf 783713206245908618)) (node (lf 12752224443) (lf 9372026952319524274228) (lf 12752224443) (lf 12752224443)) (node (lf 119311441649815) (lf 13557309514) (lf 119311441649815) (lf 119311441649815)) (node (lf 1702429936633724986) (lf 9002956941965119864846) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 972865490711134344) (lf 7600770212876601507868) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1450145) (lf 9298140911126400680014) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 639585921259388936) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 111055640870938) (lf 3416479) (lf 3416479))) (node (node (lf 1368103) (lf 7822203200455068467230) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 88520082178060) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443613413) (lf 135249057988616) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 9002920926362240368678) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 909834881834975282) (lf 1597573)) (node (lf 101716168335497) (lf 9297996769550045495326) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323595) (lf 1062938032275816462) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 76969169600524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 963877532842246168) (lf 1126007667170328644) (lf 1155085)) (node (lf 30239992635415) (lf 7896026214343152943150) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505596499) (lf 107762944606258) (lf 185823505596499) (lf 185823505596499)) (node (lf 9150688575524852891828) (lf 9076473702282449567758) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 5704491033) (lf 7600761203478323494936) (lf 1108015258624966764) (lf 5704491033)) (node (lf 12685058221) (lf 8043681238323460374586) (lf 12685058221) (lf 12685058221)) (node (lf 5973401625) (lf 1157562557281550418) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 7231871356900223533078) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103364831715468) (lf 9371729701549977747484) (lf 103364831715468) (lf 103364831715468)) (node (lf 125907840311429) (lf 141303753916449) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523604055) (lf 1125974681820807176) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 13556596762) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 111058056986674) (lf 13221601413)) (node (lf 15906218125) (lf 8043744273325080887326) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 10805755926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 909804095509250060) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552835717) (lf 7526956208386795044880) (lf 134153707094086) (lf 112711552835717)) (node (lf 9076653869361651826838) (lf 8043708253324154880046) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704933445) (lf 141304022384690) (lf 5704933445) (lf 5704933445)) (node (lf 140204444672215) (lf 882783596854001678) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836371463) (lf 7600842268271616311320) (lf 47830836371463) (lf 47830836371463)) (node (lf 12819325111) (lf 9371927876426256826426) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 141303753916526) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186097745982) (lf 107762206408726) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 86441664369572614550765582) (lf 9371783744745506291740) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 117661570228418) (lf 17248092168) (lf 117661570228418) (lf 117661570228418)) (node (lf 778321) (lf 7453367386077380771848) (lf 778321) (lf 778321)) (node (lf 3293467) (lf 1099008059235991578) (lf 3293467) (lf 3293467)))) (node (node (node (lf 22541666230281) (lf 3408241) (lf 1108015258624950322) (lf 22541666230281)) (node (lf 3288719405) (lf 7600842279266732589100) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 111061479538714) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132188794928) (lf 7748524300655548481548) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 81604190059559036492267526) (lf 8043492064049366286352) (lf 1062960570116702282) (lf 81604190059559036492267526)) (node (lf 12416524441) (lf 9372026949020989390894) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716100) (lf 945864784204152902) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905775554777) (lf 108861181181966) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 963857191877664914) (lf 9150566928849641881624) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564861) (lf 8855392030659290234956) (lf 1564861) (lf 1564861)) (node (lf 122610245066955) (lf 630578722004631560) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105585) (lf 137449020801046) (lf 2105585) (lf 2105585))) (node (node (lf 1319065) (lf 9372026939125384740892) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 1157516373094875148) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777873) (lf 9002920909869565952008) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 9076680881059448520742) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294652559497) (lf 3539321) (lf 9224281871739832057924) (lf 900812294652559497)) (node (lf 16174686377) (lf 9371909854331165917228) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 1157532867514368038) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 134149814779916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927837191354310794) (lf 9371783738148436525072) (lf 9003074072938827055186) (lf 927837191354310794)) (node (lf 16778756283) (lf 9371783759039157452854) (lf 16778756283) (lf 16778756283)) (node (lf 135804116164807) (lf 111061479833674) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067163867) (lf 135249460641806) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 32437673631771) (lf 8855148809891132719132) (lf 32437673631771) (lf 32437673631771)) (node (lf 1614019) (lf 9372026966613175435342) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 675614714251886600) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 135247849472026) (lf 3547567) (lf 3547567))) (node (node (lf 3154436103) (lf 6862999530218191224862) (lf 3154436103) (lf 3154436103)) (node (lf 8634058124478226456770) (lf 1157560353560641548) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007269) (lf 9224434961141814099976) (lf 2007269) (lf 2007269)) (node (lf 3408193) (lf 945847188595556390) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 106662426919044) (lf 3457357) (lf 1098986069003108402) (lf 106662426919044)) (node (lf 3959808045) (lf 9371846796239801221150) (lf 3959808045) (lf 3959808045)) (node (lf 112713566560397) (lf 1098966829294845966) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 1062926485121351692) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42334217707533) (lf 981891931620196380) (lf 111063962566726) (lf 42334217707533)) (node (lf 93694038668630720082395158) (lf 9371765740242601426990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120410819158163) (lf 141300800766002) (lf 120410819158163) (lf 120410819158163)) (node (lf 8523817079) (lf 891790796242763790) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704491013) (lf 6420178589958019465240) (lf 1126035154961088622) (lf 5704491013)) (node (lf 16980091053) (lf 9371864826031473524794) (lf 16980091053) (lf 16980091053)) (node (lf 5973286937) (lf 1056878) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 747680008897871894) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1302559) (lf 9371756723147742019612) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 1157502079175065608) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967070935) (lf 91268592222216) (lf 14967070935) (lf 14967070935)) (node (lf 3293461) (lf 1126010965704917018) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 14093533234) (lf 2617319431)) (node (lf 7449468967) (lf 9371927861033094037534) (lf 7449468967) (lf 7449468967)) (node (lf 52232104534087) (lf 1157559254720086038) (lf 52232104534087) (lf 52232104534087)) (node (lf 8523751535) (lf 76973196328972) (lf 8523751535) (lf 8523751535))) (node (node (lf 7527046280383705464964) (lf 6420169578360718196752) (lf 9003074066341757288518) (lf 7527046280383705464964)) (node (lf 3825639449) (lf 9371873826633658515502) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 17248583748) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805995245751) (lf 9529868302) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777031044749778950) (lf 8043591147639215128600) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819292335) (lf 9298276008120105762874) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 1157560360539963508) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061709118619870) (lf 9224254824853300346902) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 855771900802154638) (lf 8855355975473992138780) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 44535120437257) (lf 1098966828892192776) (lf 44535120437257) (lf 44535120437257)) (node (lf 729121) (lf 9002893888271801679880) (lf 729121) (lf 729121)) (node (lf 3440925) (lf 1126034055449444378) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760533807327459983364) (lf 3506545) (lf 137447141654578) (lf 79791760533807327459983364)) (node (lf 7583703085) (lf 7527109346167288709164) (lf 7583703085) (lf 7583703085)) (node (lf 8191291231262545068174) (lf 1318938) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011597390000) (lf 9076689873965052117004) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 96216999387275) (lf 6862963493724590800912) (lf 1098989367538335818) (lf 96216999387275)) (node (lf 4094124059) (lf 7896026217641687826484) (lf 4094124059) (lf 4094124059)) (node (lf 65426781003847) (lf 17248600134) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410180837560) (lf 9224263827654508593166) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1253401) (lf 9298275989428408090648) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 8855419052257054507084) (lf 2105535) (lf 2105535)) (node (lf 999920078253867210) (lf 6124958618387998687240) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 882796790993436698) (lf 3227907) (lf 3227907))) (node (node (lf 15369347241) (lf 6862963501421172195358) (lf 15369347241) (lf 15369347241)) (node (lf 1486237360290627659) (lf 891801246301208588) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1712289) (lf 8707809033486695284744) (lf 1712289) (lf 1712289)) (node (lf 3391789) (lf 891803993067012134) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106507) (lf 3277179) (lf 9224317900536851087428) (lf 106507)) (node (lf 168229171789875) (lf 9150666019036560490540) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948559) (lf 945847192018108454) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 9224434963340837355532) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44533509398537) (lf 9371864802941729341456) (lf 1126015363751723090) (lf 44533509398537)) (node (lf 4094124061) (lf 9371864823832450269238) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 1107996569813041226) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372081034555501134010) (lf 9224434964440348983310) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 50029859659787) (lf 6862945485923151052828) (lf 50029859659787) (lf 50029859659787)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 82472499068936) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 13153894426) (lf 3326217) (lf 3326217))) (node (node (lf 100067236446375) (lf 6863008537417445982238) (lf 100067236446375) (lf 100067236446375)) (node (lf 8634058124478159274122) (lf 88520215707662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 909351) (lf 7231763265011608305676) (lf 909351) (lf 909351)) (node (lf 3522881) (lf 129753513033766) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 4630585349) (lf 3162451) (lf 945864778902454322) (lf 4630585349)) (node (lf 1417261) (lf 8855355976573503766558) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1157562552718147598) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 7305658327697637818380) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 81000834017453136196747268) (lf 1144021519950659638) (lf 9076707920249398837318) (lf 81000834017453136196747268)) (node (lf 135802102669479) (lf 8043618181331607306286) (lf 135802102669479) (lf 135802102669479)) (node (lf 133605361344659) (lf 2105394) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147447) (lf 78072707760142) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039680132513796) (lf 7822131139562495524888) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 4228341791) (lf 9371873833230728282170) (lf 4228341791) (lf 4228341791)) (node (lf 16711885015) (lf 17248993398) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 945838390623223830) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696870927) (lf 7379535384781250838556) (lf 34636696870927) (lf 34636696870927)) (node (lf 5839069255) (lf 747686057956655112) (lf 5839069255) (lf 5839069255)) (node (lf 14967038159) (lf 909801896485994504) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 1098993765584617498) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1108000964973576242) (lf 4764852231)) (node (lf 91277957943850287122137102) (lf 9371765736944066543656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 1157562553255018518) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 7305793435686459179020) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 7822122127965194256400) (lf 9224471024023693590598) (lf 1171471)) (node (lf 8120639513) (lf 9371900848231422787630) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 141300398407748) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516011702) (lf 7453367389375915655182) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100615582834835) (lf 7527109335172172431384) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114325167) (lf 9371873840927309676616) (lf 17114325167) (lf 17114325167)) (node (lf 50033349713947) (lf 5534653800828964536328) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 9002920917566147346454) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843072142) (lf 9371873816738053865500) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614661) (lf 1157562552315494408) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827033) (lf 7748524298456525225992) (lf 1827033) (lf 1827033)) (node (lf 3490079) (lf 909818389160411174) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001325701) (lf 3342709) (lf 108864805060676) (lf 92919001325701)) (node (lf 11879702701) (lf 8043699245025388494892) (lf 11879702701) (lf 11879702701)) (node (lf 999912930287337614) (lf 10805428250) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846348531) (lf 9002920912068589207564) (lf 16846348531) (lf 16846348531))) (node (node (lf 96217938911371) (lf 7379481334988652527632) (lf 9224471026222716846154) (lf 96217938911371)) (node (lf 3959840795) (lf 8043618184630142189620) (lf 3959840795) (lf 3959840795)) (node (lf 103367511432038389123694614) (lf 1157559257941311558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727731871803) (lf 909805197436993550) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 5972893705) (lf 6641539521041959993372) (lf 5972893705) (lf 5972893705)) (node (lf 2105533) (lf 9372026965513663807564) (lf 2105533) (lf 2105533)) (node (lf 1126021967331868874) (lf 7453124191697502322696) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293443) (lf 91266847391770) (lf 3293443) (lf 3293443))) (node (node (lf 125356406571176) (lf 6715398556030482104350) (lf 125356406571176) (lf 125356406571176)) (node (lf 120410416455883) (lf 1157540562351046668) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876163) (lf 9224317867551502254088) (lf 1876163) (lf 1876163)) (node (lf 3277107) (lf 7748542329347709157414) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5033287691) (lf 3391869) (lf 135253084520516) (lf 5033287691)) (node (lf 4094074931) (lf 9372080991117006307372) (lf 4094074931) (lf 4094074931)) (node (lf 14027432081) (lf 1157554857747251238) (lf 14027432081) (lf 14027432081)) (node (lf 136905641205973) (lf 9224470992137856385036) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 79724190736521) (lf 9372026932528314974224) (lf 15838593132) (lf 79724190736521)) (node (lf 8389107765) (lf 9298140897932261146678) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571222) (lf 14094180434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372076526007534436538) (lf 82466727739414) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10404369013426366930954) (lf 7822194192156302082076) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 11953868503918762827780) (lf 9298276023513268551766) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16980353229) (lf 747672307484540936) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 909835981346619418) (lf 3326221) (lf 3326221))) (node (node (lf 12215238823) (lf 7379535385880762466334) (lf 12215238823) (lf 12215238823)) (node (lf 59928551710789) (lf 88520215904270) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 78074720927756) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 137450094542886) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 141837671120900) (lf 3539273) (lf 1107976775717994534) (lf 141837671120900)) (node (lf 12416524455) (lf 8043618172535514284062) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 945844441963970574) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 82472767504396) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3383707) (lf 9224434994127162933316) (lf 13624254603)) (node (lf 1499191) (lf 9371756733043346669614) (lf 1499191) (lf 1499191)) (node (lf 1522266157846528083) (lf 1157560355305472038) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618513108) (lf 7453160223793056235534) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14094090387) (lf 6641530511643681980440) (lf 16509747310) (lf 14094090387)) (node (lf 12685107373) (lf 9372062982216054931510) (lf 12685107373) (lf 12685107373)) (node (lf 5973401685) (lf 141301337931858) (lf 5973401685) (lf 5973401685)) (node (lf 68727329366077) (lf 1098960780235325462) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6241361947) (lf 7527055294175667142684) (lf 6241361947) (lf 6241361947)) (node (lf 125907840344261) (lf 9372081028500401651824) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604059) (lf 1062924286098096136) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 1098987168514752538) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122437) (lf 3359063) (lf 1126008766681628722) (lf 1122437)) (node (lf 15906250925) (lf 9371873817837565493278) (lf 15906250925) (lf 15906250925)) (node (lf 130305886822541) (lf 141297310908438) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 9076545758776975998988) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293082253) (lf 1144046259834699888) (lf 9224317901636362715206) (lf 95118293082253)) (node (lf 1107989974287311014) (lf 7600959373956556062766) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8929206034056095482002) (lf 135250735710258) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204444672243) (lf 91268994875406) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 30238247673863) (lf 6862963498122637312024) (lf 30238247673863) (lf 30238247673863)) (node (lf 4228243487) (lf 8855419042361449857082) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 1157560360003092588) (lf 16711885001) (lf 16711885001)) (node (lf 69827243663455) (lf 1107967979624480790) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 52231030431767) (lf 8855274910680699322396) (lf 52231030431767) (lf 52231030431767)) (node (lf 963883583378350274) (lf 909815644542287880) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587295) (lf 1107960283043086344) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 16509747226) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 16509747250) (lf 13745036271623)) (node (lf 96768768655502) (lf 9372026945722454507560) (lf 96768768655502) (lf 96768768655502)) (node (lf 114912858300559) (lf 17247387674) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722499121) (lf 9076680866765797359628) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43432789811215) (lf 6862900443329807499280) (lf 134153975529546) (lf 43432789811215)) (node (lf 12416622761) (lf 9371927869829187059758) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716114) (lf 1126007669787672644) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950812216) (lf 9224254820455253835790) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118209782145171) (lf 7822338305145354944536) (lf 118209782145171) (lf 118209782145171)) (node (lf 466993) (lf 9371873843126332932172) (lf 466993) (lf 466993)) (node (lf 104576584825608357357895706) (lf 7453115184498247565320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105599) (lf 10067230742) (lf 2105599) (lf 2105599))) (node (node (lf 270353) (lf 9150566931048665137180) (lf 270353) (lf 270353)) (node (lf 119310502109321) (lf 88520081489932) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810641) (lf 111059801817096) (lf 1810641) (lf 1810641)) (node (lf 3522857) (lf 7453367402570055188518) (lf 3522857) (lf 3522857)))) (node (node (node (lf 900803498022609028) (lf 3449251) (lf 909834884250943556) (lf 900803498022609028)) (node (lf 11879686289) (lf 9371873825534146887724) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 137449758998554) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867093) (lf 9224317869750525509644) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927828394321764490) (lf 7822230214356251344912) (lf 135254024044626) (lf 927828394321764490)) (node (lf 137451705696443) (lf 8043618185729653817398) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804250415255) (lf 17248632906) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204713140467) (lf 129751902421006) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 972878685320454294) (lf 7822131141761518780444) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105521) (lf 9371927887421373104206) (lf 2105521) (lf 2105521)) (node (lf 8389369941) (lf 9076437670186895654920) (lf 8389369941) (lf 8389369941)) (node (lf 3449251) (lf 409626) (lf 3449251) (lf 3449251))) (node (node (lf 30239724216359) (lf 8043564129339985739806) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206375243915) (lf 141296640311308) (lf 129206375243915) (lf 129206375243915)) (node (lf 15906676933) (lf 137448081276936) (lf 15906676933) (lf 15906676933)) (node (lf 3522871) (lf 9076707902657212792870) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3260747) (lf 945863679390810162) (lf 1204363)) (node (lf 11879653513) (lf 9371783745845017919518) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082829) (lf 1157554856136638478) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639371844329504812) (lf 882782497342177292) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 15944059559947) (lf 878288799225069596) (lf 9224471022924181962820) (lf 15944059559947)) (node (lf 65424633258023) (lf 8855256906177794457646) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 141300398063666) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298262528114529304756) (lf 747675606019424270) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3556974597) (lf 7822122132363240767512) (lf 1126029657402884204) (lf 3556974597)) (node (lf 12685058205) (lf 8043699252721969889338) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 17248911468) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792889672121417788) (lf 7305658333195195957270) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120958896832669) (lf 6862999529118679597084) (lf 120958896832669) (lf 120958896832669)) (node (lf 8412670172896167502018) (lf 141304022384673) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376054815) (lf 747672308289945608) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 1062960569982205978) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1613957) (lf 3490139) (lf 1098989367538040882) (lf 1613957)) (node (lf 1062952877965025420) (lf 8855419026968287068190) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854109071898132620) (lf 17248206870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 945832893065084940) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552966797) (lf 7895891089861657165840) (lf 135253218738246) (lf 112711552966797)) (node (lf 1107989974220062870) (lf 8855364992568851546158) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852433491) (lf 891820489163980868) (lf 7852433491) (lf 7852433491)) (node (lf 140204444672183) (lf 891790796242960398) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 6715425574329711493144) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 9150666026733141884986) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978131) (lf 137449758998638) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138711701987074490430) (lf 8707745990788493377558) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014031999119) (lf 8043681221830785957916) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 1062938031873163272) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 7748515291257270468616) (lf 761945) (lf 761945)) (node (lf 3326235) (lf 1126029657402867738) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 1126029657402867762) (lf 40133852274697)) (node (lf 3288719377) (lf 8855220876281263800364) (lf 3288719377) (lf 3288719377)) (node (lf 122609439694991) (lf 141300800765978) (lf 122609439694991) (lf 122609439694991)) (node (lf 140753663525072) (lf 108861046964236) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 81605370651179753903570950) (lf 9371657637358869921808) (lf 9003074068540780544074) (lf 81605370651179753903570950)) (node (lf 16711622825) (lf 9298276001523035996206) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 13288128545) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 8707754993589701623822) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870386017198226) (lf 9371927857734559154200) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564857) (lf 9150539935839179931724) (lf 1564857) (lf 1564857)) (node (lf 138003676356819) (lf 9076428662987640897544) (lf 138003676356819) (lf 138003676356819)) (node (lf 3162371) (lf 1062931982814380054) (lf 3162371) (lf 3162371))) (node (node (lf 1319057) (lf 9372062967922403770396) (lf 1319057) (lf 1319057)) (node (lf 972891882211803272) (lf 88520081686540) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2105561) (lf 9076707886164538376200) (lf 2105561) (lf 2105561)) (node (lf 3260715) (lf 7748524314949199642662) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138699) (lf 3187075) (lf 115461874925636) (lf 1138699)) (node (lf 16174686353) (lf 8855419034664868462636) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 891803996489564198) (lf 7583965201) (lf 7583965201)) (node (lf 1675405039931916340) (lf 135249326424076) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1187857) (lf 7600959357463881646096) (lf 9076861049233799479378) (lf 1187857)) (node (lf 16778772667) (lf 9371846809433940754486) (lf 16778772667) (lf 16778772667)) (node (lf 118211661586583) (lf 141300801060938) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578791643) (lf 137448483930126) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 50029859676187) (lf 9150296715071022415900) (lf 50029859676187) (lf 50029859676187)) (node (lf 1630403) (lf 9372062995410194464846) (lf 1630403) (lf 1630403)) (node (lf 14832853205) (lf 7231799291609604079624) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 891820483057057818) (lf 3383707) (lf 3383707))) (node (node (lf 3691307015) (lf 7822230222052832739358) (lf 3691307015) (lf 3691307015)) (node (lf 8043708269824413548682) (lf 1125988426924900364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876165) (lf 1107960283043577864) (lf 1876165) (lf 1876165)) (node (lf 3440961) (lf 9002956955159259398182) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1089541) (lf 3539277) (lf 1107993268392067122) (lf 1089541)) (node (lf 163830319906826) (lf 7600977379558972555294) (lf 163830319906826) (lf 163830319906826)) (node (lf 130306960629963) (lf 1157559254183215118) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639725) (lf 76973196132364) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740957888517) (lf 878304192522305566) (lf 8707773038774536716358) (lf 24740957888517)) (node (lf 93696104730989123407855638) (lf 7600896323561772761134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133605361377491) (lf 115459526115378) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511255) (lf 945833992576516110) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5704687645) (lf 6641539518842936737816) (lf 5704687645) (lf 5704687645)) (node (lf 16980091037) (lf 8043708259921224646714) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 2105454) (lf 8120901657) (lf 8120901657)) (node (lf 139105067180221) (lf 882787994900512790) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 17044242358287) (lf 6863008536317934354460) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412670172895966150788) (lf 725157614459142152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070927) (lf 9076545756577952743432) (lf 14967070927) (lf 14967070927)) (node (lf 3326229) (lf 14093533210) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 1062964968028782642) (lf 4764803079)) (node (lf 7449600047) (lf 9150666011339979096094) (lf 7449600047) (lf 7449600047)) (node (lf 61028197556295) (lf 1107974029086474262) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 1098955282677383180) (lf 7584211023) (lf 7584211023))) (node (node (lf 7527046286980976582794) (lf 6641530507245635469328) (lf 1098987168515080262) (lf 7527046286980976582794)) (node (lf 8120639541) (lf 8855392014166615818286) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771155) (lf 1062957275004371012) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 1062927584633176078) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044238889312262) (lf 6863008534118911098904) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819292319) (lf 9372080998813587701818) (lf 12819292319) (lf 12819292319)) (node (lf 52232909905947) (lf 1157562559563251828) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099733975230) (lf 7453376400973216923670) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 999887088878010510) (lf 9298077833243826683932) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 48933166948361) (lf 1157559253780561928) (lf 48933166948361) (lf 48933166948361)) (node (lf 1056849) (lf 9076680864566774104072) (lf 1056849) (lf 1056849)) (node (lf 3473693) (lf 1126035154961088538) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 1126034055449444402) (lf 79791760605864921497911300)) (node (lf 3288670225) (lf 8043618180232095678508) (lf 3288670225) (lf 3288670225)) (node (lf 936862535504150670) (lf 2105370) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577896691) (lf 9224263826554996965388) (lf 16577896691) (lf 16577896691))) (node (node (lf 113809185431691) (lf 7600833256674315042832) (lf 1107996566927294538) (lf 113809185431691)) (node (lf 67624059232283) (lf 9371765743541136310324) (lf 67624059232283) (lf 67624059232283)) (node (lf 47834326425623) (lf 1062958374515998790) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056315) (lf 7748542316153569624078) (lf 2056315) (lf 2056315))) (node (node (lf 1677910025) (lf 6198817663272125448220) (lf 1677910025) (lf 1677910025)) (node (lf 1548473) (lf 9298140910026889052236) (lf 1548473) (lf 1548473)) (node (lf 1126021967399051474) (lf 639585917232857096) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3252619) (lf 891803990382395418) (lf 3252619) (lf 3252619))) (node (node (lf 12148121733) (lf 7527046288075924013086) (lf 12148121733) (lf 12148121733)) (node (lf 1486230763086635018) (lf 909815644810723340) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9445732885817342951584) (lf 945830695921139720) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408175) (lf 9002902911963730853926) (lf 3408175) (lf 3408175)))) (node (node (node (lf 5033271307) (lf 3309947) (lf 129755526299716) (lf 5033271307)) (node (lf 168229171806259) (lf 9372026947921477763116) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448465) (lf 1157540564095877158) (lf 14027448465) (lf 14027448465)) (node (lf 134706483601589) (lf 1107962482066833420) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 82209907429036952849072140) (lf 8043708236831480463376) (lf 9076897078030818508882) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 7896134305132256542774) (lf 8389107771) (lf 8389107771)) (node (lf 135804116066455) (lf 1157560357721391178) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372081034555501002938) (lf 1107963581578461198) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50031738740763) (lf 8043537106642709839900) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 9150566962934502342742) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 675614718278418440) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 107759522054170) (lf 3178765) (lf 3178765))) (node (node (lf 100067236446375) (lf 7600878300367170224158) (lf 100067236446375) (lf 100067236446375)) (node (lf 1679437) (lf 141296773840910) (lf 1679437) (lf 1679437)) (node (lf 974919) (lf 7305550241306580729868) (lf 974919) (lf 974919)) (node (lf 3547567) (lf 11140972582) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 106501) (lf 3227987) (lf 13288128562) (lf 106501)) (node (lf 3288702989) (lf 9298077834343338311710) (lf 3288702989) (lf 3288702989)) (node (lf 114912724033677) (lf 141297310711830) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 7748380185467472363532) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95117487743115) (lf 927851487487967304) (lf 9224281872839343685702) (lf 95117487743115)) (node (lf 105015642742935) (lf 8855274920576303972398) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929206034056162730178) (lf 141303082745906) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440148023) (lf 1098956382188814350) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 7895918115857467949080) (lf 1237015) (lf 1237015)) (node (lf 8523341883) (lf 8043735281518988918842) (lf 8523341883) (lf 8523341883)) (node (lf 14564384921) (lf 16778535034) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513899808129212) (lf 10066739222) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882915343) (lf 7527109337371195686940) (lf 52228882915343) (lf 52228882915343)) (node (lf 4899528711) (lf 88519813251080) (lf 4899528711) (lf 4899528711)) (node (lf 17114587351) (lf 945830694041829384) (lf 17114587351) (lf 17114587351)) (node (lf 3375385) (lf 1126015363751493658) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 1126015363751493682) (lf 2617434119)) (node (lf 97318524477583) (lf 8043618178033072422952) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330831) (lf 91270269943834) (lf 61029271330831) (lf 61029271330831)) (node (lf 62129856700463) (lf 7453367388276404027404) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 17043571204107) (lf 8043483056850111528976) (lf 115462277578826) (lf 17043571204107)) (node (lf 12416639157) (lf 9150548926545760272430) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 1098986072023400516) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371592886) (lf 7748515294555805351950) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 118207768879251) (lf 7822257240352062128152) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325151) (lf 9298140907827865796680) (lf 17114325151) (lf 17114325151)) (node (lf 67626072694811) (lf 6124949611188743929864) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056895) (lf 9076707893861119770646) (lf 1056895) (lf 1056895))) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 725157614727577612) (lf 119310502125765) (lf 119310502125765)) (node (lf 1827025) (lf 108860778528776) (lf 1827025) (lf 1827025)) (node (lf 3522847) (lf 11140481062) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 8707755023276515573828) (lf 110511187435657)) (node (lf 11879702697) (lf 8855355984270085161004) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 17247879194) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 115458116829196) (lf 16577880275) (lf 16577880275))) (node (node (lf 113810124955787) (lf 7527055287578597376016) (lf 9224480033421971603530) (lf 113810124955787)) (node (lf 8254873651) (lf 9371864822732938641460) (lf 8254873651) (lf 8254873651)) (node (lf 119311441748167) (lf 1107994370789785670) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 115458251046926) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 84628054252200188107210760) (lf 6715326497336932417564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515697) (lf 9298276018015710412876) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 7748272096877392019464) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 1107976775717404698) (lf 3318163) (lf 3318163))) (node (node (lf 125355869667460) (lf 6862972508620426952734) (lf 125355869667460) (lf 125355869667460)) (node (lf 129206509478091) (lf 10805673996) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990891) (lf 129751499767816) (lf 1990891) (lf 1990891)) (node (lf 3309875) (lf 111061815083046) (lf 3309875) (lf 3309875)))) (node (node (node (lf 221195) (lf 3416479) (lf 137452107808836) (lf 221195)) (node (lf 7852171315) (lf 6862999539014284247086) (lf 7852171315) (lf 7852171315)) (node (lf 16174948553) (lf 91270270533670) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 6124994650483552600078) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850316) (lf 9298275985030361579536) (lf 134156257230956) (lf 7674638256168252850316)) (node (lf 4094009373) (lf 9371927874227233570870) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 17248698450) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 891795194289274902) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426501148682) (lf 8043555121041219354652) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1459208065542299652) (lf 9298239996915272777818) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14832738461) (lf 882780298318921736) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 945864778902454298) (lf 3211535) (lf 3211535))) (node (node (lf 1384489) (lf 7527109338470707314718) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 882794047180668942) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 9002650696090946486284) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 1062940778907402278) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p33543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71c3a58b070e7a0da44fd52018e921d1c58483030ada1d34581846f04b6071c3a58b070e7a0da4333850f13f71b2c43188650eca1d9c3d98789106e062c07b85b9033e02f48e889faa3ef063c4cd5169823e1d243a38b090e7a17041b483550ada0c0c2dc834b034e06e44fd4afb868e1d1c3a58b070e9a2c0c3a48b09113a174c2e785c9242618243038a5315ea4804907920b085610c4043808d015602bc474899b038e096c2b6830315da1e1c3b287b3031647dc262850b0a2e2bec49d849322d24832900c7470e962c1c2e7836906c60af49089200a41f2eb43a3874b160e2be428787491612199c39e86cb10d21da43e288650ece1e243a68b032426181c57a860914a60d1c2e985c9241e2bb421883871a32080c348921583a228f2576c08d015623a40e38aeca4270d1c687521185760af451e80631275483e12c825b147a0184474520d8b9e0da41b1816aa4170d1c3a3874d16061d24584838524132bd43038d0ea3ef0d1c3a3874b160e1d34581874916121cf42e985cf0b920da41ae84cd031e19944cd86cb240e060c43286090c0e1d9c5298af50f1210c405588e904b62bb623780fa868f1d1c3a58b070e922c242e785c9068e179c2f28d190cce133457c4347a3ee1d1c3a58b070e9a1d242e785c90c522bb41a3850f0a262be457783850989469612d846f0c990bf617e8710868f2bb43a6874923ee18a431587470b920da41ae9209068e46944cd43478c0a1d1c3a58b070e9a2c0c3a48b090e7a173c1b483630ada0c0c388920710fa0d1c15d82bd0eca28f449d884d02d61934031846b15dd48263a3874b160e1d2458485cf0b92199433384c715f1481e181856d0d961c44902c86323cb21fc43e4aed8e9a1d248fb86290c5618143a3874b160e2c0c584873d0b920da41ae8aed147a0aec12c9203240a1b2c43188650eca1d9c43e884f0c9a16c4237871111d20c0c05591e4a40b1d343a491f70c521d1c3a58b070ba6173c1b483630a16143c289851715f62be4577893b070a059c27783c8a4071d243a3874b160e2c241b1835d0cca19a41428ad6a40305ac49d51ff8ba60da41b380ab02051ffe41887fe95db1d343a491f70c561d1c3a58b07161222741ae835523fa178c33081d115ae19a48f58aeca3fb196c2f14aff99ce34843a385c90b82154c67f853b15fd47ee69091f999ce14ec67f51f78e8e1d2c2ef91f58d7647ce68e85f11a2d47c664e82df1a412bb61738aeca3df05c48f6c6dd18d147ae69b82df194947a63a687490ba617242f4802f0c5618cc2ff842ca3cf17241b4835d032147960c8899aa3c7318c5f587470b920d741b481910306266a8f0c07d07ad477e16f914ca3bb1234410c007104221243ac51db82ae476600380590e9e1dc64378770a3af13bc1d651d58a76122a8e9c7470b46175a4c0d1d305ee0bcc4c051d392f20c044d551c388f2470a8e8c3550b8206ea8e7c575061e47360e5818ea38b11cc8e251cba36e155248ac0c9018e24528e4c6590bc5471e12e822ea38b0e941e651c3870a0f2a8e0c521098d46c61b684730b2e46f48d885d707ba14841cb4bd397a22f4c1b551bf870a15dc21646558e9a19528dec56f0ae20e5a8ddc91b018a24b28dcc7ed069546c623991b10bad46de25084a3142319842ac49e19422032406389e0942328440628aa6a36b0db41ca51b38cae1aea0dbc1c9036d46c61df8454a35f197435c51ad85be09da8d5c76d107d46a63b38864a34f16e43d9887f10694696057819090771dac41d85b8910b221c442479990e21e628d1c5270da546860bf919f903e1ea642f87a8a33b1214083519b8bfa18c28ccc5fd0c59465e32e85e2a32b17a42f7842a82c707340b141b5839206d28c9c385079d46462fe85e2a31f1dac3f9518d8b3615528c5c32d05c946261b78014a30f21243e7518587ae44ce8998218a307179c2f14169839a05a28c0c017002945fe1ec917d901a207a8bdc5f51c6945e642f8780874f0dbc1d3517787ee0f62397c73f0e5d45d643f87b2a2e71d1432591718696214442987f08eb7000c0bf87ab0eb6203c1ed516f903e21ce42f8872a2db17b42f14827910e209a425c84b110e20621d6c36f0759210643788408ea31f243a888410c211e6e424879aa2d70d9c1aa8244a2d3174c2e48015005200942185167a27a0f6a8b2c07f0ebe44923aac755000d458e03d82330435452689d87a88fa702148a447638ec61f4a3afc7d10ebb001c3af875ca2c30f6c89991248eff21c43bf515f89de054a406c85f10191fe63fc886f0fb145762fa8d16a29f1d343a4914ea2b70dc40168415072d4566897881c8f2321bc3c8515780e6060c0be51558cd2199c8a9c2752296122a411c831104545464248820a29f104c314514d891a09dc8a5c82310621f7a69acd35095633128a4c02d0029451e0c1801f023945161468c38a2870a3c13b477790de1dda8a0c8490fb944fe1ec913d800e203489dc85f0ea944e63518ad0a26f020c1ec5135a2620dfa899c7d1102320c44085131901244be43787f8a25b1d2c3a384ed0d7144ae04280fd01d144a63a6874715862b1c31d83da8bc300942f09127810a0052892c07f0435448e42f87cc99df317c677853d1a0d44862f085df223f13bc253511d8c1618345bf511b846a30ca88cc07f046a086a88bc3a50791) (ReplayFast.packedGroup 6 0x1d2c5c2836306ba1994334828515c92bb62e7836906c600940b54adf86d20d8c2e7816695531d243a3874d170e1cf42e985c90b820da4554808d014a028c04280a1010e29dc4e691d111fa10ac180856d147211b456f8b810ab217f42f4862a95bf070c0b7858915af469c0c54aa98e9a1d1c2e985c906d20d9c1ae842d07ca02241f08b8101fe06448e88b6d11fa273451c80c702de2fda3d2c86b107a1e92531c0890029294e66a8ce7086e345a17ec66905f91d5e3ab8cb48f1716e43d08867106d1da63b4878a948708244514a3d8e961d243a386570d721aec34484cf050e09e44dcc489229609ca3e6c74b0e8e1f324cdc291014d25263a5874706c60d5415282a70cae1f3627b86b88eaf1d5c5d642598e9a1d243a382590f9a2e1a47ac5df0d0d228e2f681e090d333141fe8cf6909f1a7c5bd47cd8c1629f212cc74d0e8e09623abc3b319a918ce15e920680a31d343a38953148e2d0c0288bac88d732a48a28c8684b3181c3068a7684ab1db43c74237846e1d1c3a48b630e9a2d7412a921114c5095612a8c9d0e8e0d741aa8d2105ce0b7c58a425584aa345c12c82310c6509663a38255109e11ac12c81d91146178c3008ce70106327410e827906ce0d545548217048a1f343ab81fb0fb60a1c139484f88d60d8c1ae82848c6708d40fc8c7888d71d2c3a38b6104aa18cc015874916c62b7c0f08669068f17b468c42558c6600ac046874711461d2c5b0874916c61d345ae873d068e2ce4235825514c607440ea8adf072619a468c884d8e961d242e785c90d121a2c32d84c484ab0954304884c868f18cc04687470e922d8c3a68b5d109e011403088f5038e096c23780fb0f0e1d943ea886915be07445318609068d21a63a3884f00c621a44a4484f8c6600ac3a385d30b9e0da41b38363133623d4080808513f626e405c81d1109e2b7a4fdc3690b920d740c7499b8c6600ac2e4836906ba03bc4cd81d1031e02ea4cdc7470b9e0da41b18adf133621a63a385c906d20d740858868909f05ac08589488e07174c1b4836700c2040a319c35d046e0d9c3a3874d16ba1d245b18d0f0c1208bc53142598cb633fc3a388a30cee47dc5a984ad196908de3a3874d0e920d741aa82370bca18a42fe82e723e22c5211bcd190e8e1d2c5b0874916c618cc3a6862f0c0a2d7439e836706aa07440ec8a430c520aec12c85fd1716345c690870313f6011410187c30ece1fbc427834b0c9a08dc231846f15522d1c47a80db049127ee4fd86330e9a1d24317874703a2290c2e985cf06d20d9c1b18103175a23d4026899b82d62522319c7490e9a1d1c3a58b6116c62b7c4cd86690bd218a42fe85ff0c6634da4fdc7490e9a08b4317499b8e9a1d2c3a485e50d12177c3144869831e26e2428c76910a118ce36b87470e922d8c2e485c106ba0d541758559162a1b745ac462f8c66176431748058e961d1c35d469190d2214c402468b8d22176c3454995845a18aa474c11f0f8d2276088810d1329200e01280148f8f17041b4835503710dde0138014814f1d343a587490e8e1cf42e785c916122c0c5838afb15de11ac289837715fe029c52982550c1219344278767100622743e383ba913b266c0468747113a24ec57d8aef0ba60da41b38045009e040c474499b8e8e1d345818afb15de11ac3a48b09014e294c304873d04aa2136326884d0eca1f541a3c3010445029e3a3874d16060d1c3a48b09014e48223e3c3750999029e3a3874b160e227449d82bd038a2bec57785130e9a2c0c23589fb014e02bc055899b11d2096c57687890f161d9c3b487a10fe220e48b4815e814f27ec3a3874b160e1d2458480a70cd22b5c44e893b057a1d345818afb15de144c23583470ba61724218837503a20eec51e880704b2080c3b687c6814f1d1c3a58b07113a24ec15e8aff0e9a2c0c57d8aef0a2611ac1a3874916121cf42e985c91a4a1b2c303886915ea1da440289fb0776029c1ba843093f71d1c44e893b15f62bbc022804f23fe23a244ec7470e9a2c0c3a48b0915fe0d1c9018d250c0e2bd44fd8377113a173c2e4836906c613342638167005e041400a80a523c527ee3a3874d16060d1c3a492131611029e04687470e9a2c0c3a58b0715f62bbc289846b0e7a0af436588650ece27ec0e287891336029c474825b01f527ee04687470e9a2c0c3a58b0715f62bbc289874916121cf490389fb0c0e23a40558af495ff19943a3874d16061d2c5838afb15de144c1a387491612174c2e48d0f0c12181c5298af515fe10c404680ab015e23a44cd920f13f52bfe3a3874d16061d2458483470e962c1c57d8aef1a1e181c57a860914a619941bb8513097a17ac900808d082a02ac0578aff11d2266c32c89fb0d120aec90a52018e8e17241b4835d17c2064c4cd8af98306315a1bbc7470e962c1c57d87491612227457c866706ee00bc900521394a648463048d0ea4030e542f58d1886ef1d1c57c85c90ba60d1c3a3874916121d345818afb15de0ddc57a8431011a1d2c5838d0f0c12294c05580af11d2266c900920f85760adc51e81d115ad0dde3038377197147de2f5802f072d2bee1a387470e9a2c0c3a48b0924122bec02287470ba6173c2e4836906c60d741e7838515f205ac49d810d23ed483600e837ea417021c00a49fb8e921d1c58483030ada1d34581846f04b6)) (q (ReplayFast.packedGroup 6 0x3fc0fa808b0ece0f941f083e7049221343f7884f8bca18aa426c5c906ba0da40c880510e921d1c42689d10c12260a426c36923a2174c1b380ff00a21d243a3884d0c12240c5698b71012203245e0484d80a21d1c5338a5113b629cc31f816f18bd1fbe1b383550492174c1b480ff0e8e2f8c6078d23047223944c6809114a11d9e3a68749046e18bc12c87668fdb316c0c18be28c9b45c432647e782e205b451a47e385c245320fac36f0e9a1d242e985cf06ce0d741aa808b045e17fc2f2914f0c520f8412481f5075207e43e2c209079d07d62e4835d06d206441aa836705ca022c3a68749045e17fc2f2862907ca1d1c37c82490f76252405381f503ce320411c8bfa83eb0d741b3822f011617fc2f2914f109a174c1b3836901fe1d1c0e881f511a11eee3a387c513191dae171821883eb0d9c1aa835d045e022c2ff874d0e92179431483e104921d1c1f282e50df207440fa81f9129107d6053805104b611bc0e385c906ba0da40c8836706aa09240fa876b0f761f143f1818318811f8e3a4874703ce08d45228a4914821f5636e8d308f8b1d243a38ad3158e47bc55247bb8e8e2f045e68bf1179208cc1718aa48ed701443a587490e8e273c4e889ad137a263415982f7063218fc8b947678e8e0d9c1ae8be3045e1d9c460809911b11d9e0498095130504ee63c8d1d051e3272028c74d0e8e17241b4835d00a204ec0c889cc8ecb0f0403345918bfa1be22c7cc4f08062f22190c2b306420d2a22fc3030ada1c3490286c684030d741aa860105d5063e2f783948277014457c8be080a31d343a3813b12a601443dd413f82de47b2028c36306ba0a1409f874d0e8e063c2e980510b9e1f541e681f903f61d94523876b14721d2c5c2813b12a60af428b81c50e922e1c39e836306aa19942f5820105521a4c32b86b90d8e1a1c1d28865070a2db43b382370b22117c41b858e840304fc0f287470e961d345c2813b12a60af428b81c5114e047c3f188fd009a095c0af82010f46214c3e247e38ba60da41b381010fc61f4c0a383ac8fab063c015813b00ca03f40c7813f06ce0d541264765831e0144015813f0276174c2e7836706aa0f3c03280fd049b09240fc4051805604ec0358050844713b4154418f80561d1c3a6876b147204fc09d8953011a17241b4836306ba0a142f6820903a2199453b8223049a029c09183010faa1d940a5800f031e273405c841515fd1f563a5874723651d963a3874b0e9a2e142e785c1187213f442743018e961d2425e865b0d0d09363a3874d027e0d741aa81f3159a085457a42238e921d1c3a68b8714ee0c04015876b147204fc3a58b850276254c15e8517038a0234453873d0ba6173c1b18355079e2d0c3ab83a907561f9c0f98acd064e09341a587ed0fde1d943b387d510ca088c36382590d2608dc1548aa9028e00523f3c7490e8e1d345c383010ed628e409f874b170a04ec4a982bd0a2e071439e80a703fa048c19187e311fa094c02787a18696057c3f788670f411f8e2e9836906ce036c080476b8f621d343a388a706c60d543b587e70552050c3f147e78ed604fc2e0836906aa0a8c0dc476b814e1ec43a3874d114e1dac3f1c02b00291ece3f7834a8ed71d1c3a5874d170a17041b483550ed61a7c5bd814503711ec61b4808523a11dae2e0836906aa06e408f813f03ca1d1c3a5874d170a04ec4a982bd0a2e1d245c3873d0b920da41ae83550f62063c33289cd0d8e15b4181886110c61dbc3b287e310fa0a643868319160504fe3a68747114e1d2c5c2802b027e1dac00a87b31472050c0a280a716f61afc34f915d190d1ece3a3874d027e00ac453876b002a04ec4a987b10cca1d2c5c282bd0a2e1cf43d9876510c61b2a3d9c7490e8e1d345c3835d027e00ac453876b002a17241b4818f139a0c0c2b6813b12a61ec43328105038a023439e85c10f6621f40c5870d02de1b5c2ab8b808ed71d343a4874706d20d9c1aa808515da090c8e88acd1472031447e80a1013e08dc31782590ed631f23d8c7470e9a173c2e4836906c60d740828285098e063c44e8b74827f00ac3a3874d0276254c453836306ba1ec43f38aed002a2b94142874d0e961d243a385cf0b820d8c1aa85ed027e0a9434380a702522dec249880509f92b963a687470f772b943a3874d0b920da41ae87ba827f1d343a385cf0b820d8c1aa86570cb60ab427e813e95db02148ae8bfa8fcf1ec43a3874d0276254c2e0836906c60d5405e81bd1472048c15280a68f77063c08589cc8f63308c3a6874722d6446c566476b8e9a1d1c1b38355017a08cc1218acc8b1f15ac2dc450b8f42219c3c4413f96f604a4053413b95be163c08f874d0e8e1d245c3874b170a1cf409d89fb027e04f40828a39139a2dec05386bf0a161a7c159832318ca342c654816f02da4554363915d10da0a643b687e68b1f2bb456f811f011a1d343a388a706d20d741aa8015010a021c4fd91d1139a28e45778aff014e05045bd858f15f61d243a3874d170e0c0c2b681c30e7a0d741aa818b0f621ee43b7876b0f7622040d4870d063a2c0e36b82eb16652bfe3a487470e9a2e1c181856d03861cf42e485c106462bfc0c587b10f721dbc3b587bb110206a438685890dae15645c04aff8e8e1d341ae835515f705b457ac2e51665221e44387e295df1d1c3a68749170e) (ReplayFast.packedGroup 6 0x1d1c54b8ab515662a2c36d8a4d949a322a414c81b10a620a2546c4cf050e1afa53ec667157921d64248874947b47c451e4a7b8e9a1d2455786091565266e1aa8363054e266c6904a738b9217042ac4a25944a27445394a778a7e2cb2539c749014e289436d8afc905f1d343a4805116fe1b6c59345438a861cac417883d1111296639286e494af315c6738a4f810215041ed4a4d995a0a3461e4a4996de2ac431e8b68948f13143434a3981064582235ca39184611ac1488c6a948b1b948b7848c9337266c68e4a41935a1d343a38b190c7a2c7251ec74d0e961d1c54b8aa515422a7c54486990c7634b251cc46b051e0a4c6134a27953e1b6c56548fd8e961d1c47e499b9a2e30bc64e8725133523f647e8a270d321a5c5464a278e8e1d2c47e80a70d3e2b0209dc36306aa0a9c09d80a6944b1d240538ae70db22baa4e8c6df0dba1fba4e7c98d16ce1b6c5b2498d8e921d1c58b8b1d0db22c6a479c0832309238e0b78a5691bf18ec47180c713d12356527863b14991db64bc809311a90da61b380bd06aa09241e885c90b820d7417585590eda0da454b8b17047223ca1b4c3d10b9217042ac8369017a474421d88f3140e032c54e476d87a217242e0855906d202f48e887490e8e237c11c843b131a2ad45598aad0db61db24e6ca570db629c24decbf1080634a24d6c6450c7e0142479cc5f0a8234c246fcc5f05c634c2465c8df11e6032c46548e1935a233406588e0935b031c06489e6931b1d343a38a27144a18f44f148f996ae2d543048a5c8f631ec43a68749155e28945b580c511f2028404f8b450c1a2992477caa7167a18f459d47a793c223ba3c0c1970072034c003913b0f010aee1dc82bb0f4d254e33986810bc5251613380fe9207166439d49018b3e13e247eca9122722afa478c4790ae2175a325c7450c9523b624080fe91cb1a142bc871c91a31d24165867b0da1064e0e58192914f099c117489d86061c3a43ec1410586201a432c5e70725218e2f3839690c316ec2df842e909f146c2ce84730bad2136003914902f1206604383ee900f147c0b346338cba1bd21cac391072a179c21745918c6616423f7cc9d0e921d1c1ae835505ca315c16e8b368fdb0a140f147e78cbe44b23c7c415010e02ca1ddc51708de096c0e3804f01f60eec3c782bb8fee201a101c2bb04051f5642a878d907a1e323dfc25b08de03da3dcccd5185e135c67f476f89de05323b3c36f00520f041c943018bd60c021c6c657147a12a43434259907a1ee2111c6570bc508561e0806a827f04fc0ebc35d06aa0b920d5c5eb0bc506460c889cb135a05dc4b941918fce283c0b78b2c827f17241ae8369032204fc1b7874b0e92174c2e083670356088c2ac85570cb617b43448687092a005401381d7042a040c3b34223835617241ae8369032204fc1b7874b0e921d1c2e985c106ce196437a85d90c0217f43438555085e08bc24784950ece0eac00a805b020508562e985c907c60f9c218838d060106ae0d587490e8e196437b41ab8b920d741b481910e8e174c1b38355035647c4596821501fe47444768a0f02de2fdc06282490f7508563a391f1165a17241ae8369032206ac09f85cf0b820d8c1aa821518d20964627853b18a607d40b381b9183e25145078123024a029c1118b2484b30dbc3a587490ba6172422683ef07ea17642ef85ff07521a1c1c28430842b02f43a38749166e0c0c2b68b2d0cca0e64028873d0b820da41aa816f141e06e40fa82151a1a1c3429e853710f633ec3b7844d10322c742318440842b14fc0c18bdc83eb0dbc082865b223d06ae3a4874713a2272c4d686dd042a0b74656413f8cca1d1c2e4836906ce0d741aa819103ea022409f822f05ca18cc2c881ab0f7e1eec06e8259139626b44b98177042909661ae8367045e0d5417286330b221d1c12c8b2d141e05bc62b47bf86ba0d5417285c906d2064402887470f7e1f5458e863f17ce060c62f47d58b920d741b4819106aa0b943df874700a208540b88b670c7e060c5f347bf8e8e01443a489d1137a272c4d6863f0fa906ae1ae835505ca02243198591017a1d243a380df01c21eec0d589d112e6272c4d686dd0edb05dc63445918e921d1c2c846338e921d1c2e485c10ab215542fe86610de906ae1ae835505ca18143a487470356164412c41ab83861d243a3873d166e2cb4507856d06061c442c4832702de220c0d583218eda1efa12cc7470fce085663482df188d04fe0fa8089017a17241ae836903220024332836f0e9a1d2c3a487470ba617041aa87ed0bb2177c34382590c0a18bc2fe842d237e1564175830107520eac06b80df01c21eec3f7813f06422f645e48bdd042a14f459643218e961d243a3873d0b9e0da41b1832102d60244480890311e222c42898632827f1d243a38a7d13b629cc09f8a588643070c02882510e961d243a3873d0b9e0da41b1804500ce059c0a080a7109a11bc04880f914fa29ec3c68303231e0c82426c74b0e921d1c39e8901120623c41598513240d1fbe3a38983042a26b212cc08906de174c2e4836906ce10bc11b876704b2040c06b8ceb17c60ea41ff83c119711fb604485c906ba0da40c887470ba60f9c21782370ece09643f680d701aa263402887471a4618fc4de43e78e9a1d2442741f58b920d741b481910e9a1d242e9836706aa))) (q (q (ReplayFast.packedGroup 6 0x49161d98d84a48711d41d45241806a228a91fc80d07b148f61638212a477133c1d65239804633ac57f494588fa2512911c4d9244548de0418c4f0fa21f7c59952358056449a919c37b075e0eac8c3c4cf230d48c6110809aa45f1224916c3af2457133c1d546a5a31e1a94871522990261d8c4079141005e17bc599522788e21162912c3f7072d45168a2881295832b040fe5223852204da910c2dd1599487e1c184a9094948763ff8382a43700740198754a4330ff41c152178066470e3aa9173101a470a3fcc7f904e9485613b916da2821d6205dd17105220b748b640b78176002405b5213826e3cc2908c3350491483e16e8f76a41b1bf4379830b0e41482616e8276a40f0c443905203852209da48ac76707820fdc48a47dd84321f7413a42af87820eaa155c2af069e0aaa900c17701a547fe25e91b4a3ef13a42eb51ef8a5a129425491ed99d60e0a8f4c0230ec1478e2f584bd072d47463e887ff10220dfc8e1cb5707ad44b62fc912ca37f469425251bd8a96153c2eb51bb805a0e4a8dbc6fb0e420d3439d51b38bf23f228d5c4bd234f128c8d2c00b072d468e33084a6a31f17e47fb51878912207c40e880d225e0f5c5ab837aa30b0ebc1d4517399d60dfa8b8c03300361d628b7c3db22fa122a8b6d14104ed2d9e29e8b66a2d345f41ed47838f061f428b0c8210911453e10b88df91be1f423bec77d100145261d683ab08660ebc89a83d6a28b1d8c10b513b80520f048da46f9877a0ea237bc6f90bbe1bda89cc239042d3c562f88f14a25b17dc2f88fd4a2430a3c566511f8f7a0d2a88dc443103620d2675d12f000d320600f875c98fb08cc10b4c4f805e208c408853d226e122c1fb84a9160d311e0ff81de987b08240ed46a58d4a309e2fb90aa98471f4410b413782ae006c01981370f361d62352d0430d4a2d747d14c1f80621d72607c75d0fbe09ca451c01b0ec11a9626786a5075a10cc42c8fa285030a0410388a297ef09fc1394bd98bde22725e6c6e70bc52f0610281f8971720dc3ec4b878bde2e160158425072d2e0600d875c96ff0ff49064b7b81e2026a48ac91507512bfe1fe84ad15fd2dd614381fc96e30f6c5b7c4cf16db10cc1d64b698a7a0ea41d58433099e2d9e1ed917d10a52d9629e885322fa44da5b1c0330eb92d861d7837e937312bc13f89b896bb020c29e885305ba207c8a69123050e086c5acc23103f92d5e1d7843307512d5632c87150df521fe256887e96a700c407880190eaa1de404d4b47806235d242cc08310b12d0e0ff8b39846207e259bc36d0cb206aa599c2dd165b09d410c8b2584f208740f14b1d86de21ba58cc307045d2c562558488961320ec4444b078bde0e5a581c5ef005e0e5a57fc0230705184611084030c21245621983d691bf208c244489d805e078a43fc02310e312248ac838290df19648b6485f88060f5a42cc53d05ba0f6c13b88578fc2204a429c53d0919212640883da9087214441a483d8c8a237a1cac36d0729117e3a0845e90630dcc8db482b922a46ea10ac02904291cb63a0889c85fb1d0c17e46cb8e861b2a364c7430d91062e0e1818a8e571cfc395470b8e7e1cb2363c7430d8d071e3a0870a81f7071c07d40f7838e03da0afc1c502bd1c363a0870c8e231d0438847098e821c22387c7410e1d19263a286488fd320f441547bd907a1ef23b0c7e90ec11f863f487e08f5f1fa43d7479d8fd21e723cbc7e90f2d1df63f4877c8eeb1fa43ba47ad90621eb23cac8310f291dee418877a9037214c40d481590a62052416c87f105920fe42488588f5721243d5479390921e4a41cc85f10851de642f87788ee721c43b9483790de215a2dcc83f0b7120d641c85b8906720dc2dc47f3906a16e23f8c8330b710d2e3f9834a8e9f1fc41a540078e9e001a3b0c761000d1d4e3a980068a871d042c386d90ac6150a3e9c36d0fa506a60e081a881f3071c07c41ad838206b2481c747120523963a488e495fb1d2c8d14945839e2512476c1cf11d91e3e016878e900f0734403418f805e063a432c36d10c920661b8881895f70c1c8e3486386da218a3dfc1c70f7d2be63a291a49487009c5214af5805647a2577c36d23792bb629091c295cb11e48df4103839e040a080c1cf02010e4e1b6839281ff073c07f418d839606321f8c37107e106f60e481bc837307240dc46538e9a194a328c74d0ca1193e3a6864e87230db41c8439786da0e5a251c373094512861b984a0893f0dcc24f438f86da0e3a1d5c36f07550ea61b783a8894b0dcc25244a786e6129a1f6c37107d90fd61b883f482d707340b54165839a05920b3c1cd02cd0fbe1b883ee87e70dc41f947218e921c8236ac74b0da91cee3a3873a8da71d2c36946d18e961b4243ec105224106ee0e481ba8e731d1c39c47378e8e1cda39ac7470e691c7e3a4871e8e3b1d2438e471b8e921c6a433c1cd10f91f0e43387c295a709dc3ee82188feb0d2c2dc91ab0fe91fae3f5834a8fef0d2c3fb87f4959b09dc10d87dda30e1f7222ec08501fa02d222bc0fd01cd092e22e85bf08ad091e123835104951e0603c878095830a1c13b4abf99aa17cc68b47598eb2001a319c7490e8e18ca4e7c63b165926364c689d1139d2ac6028874d0e922ac255ac7011a31273e3a48747139d2ac658c86db16d52aa607880d08f0720c43c14aa78e92) (ReplayFast.packedGroup 6 0x266e2fa8c8a91fb2afc3a4899b11fa13dc2778a3d1526289469048fd8e961d1c47e86bf1a3928f62878d170bb61d243a685df0c522afc2e485c109ee13bc94d8a3d0e4a2894662841319ee154c29d8ac4947b322c69c828f1959289668b850f0bb61d243a685df0c5217242e087250db2331420985530c6a2b0a4cdc50f1a2e176c3a4874d0bbe18a455f874b0b9217044cd87e70cae28945208a4d0c6a2b2c56486d9147a2b0c64784130aa529fe1ee85529483329461a828d190928f636c928f18560a3463b4a258e961d245488a931a4233fc68c8c9d0db24a3a4cdc74d08d62a3a3ddccff09563462287c74d0e92176c2ef86290e8e0d741aa8a410a1e1eec1ee87c585ca1bda3ddc50f0cc22fec9498d1706ba0d5417285c906ea173c261899b0f8a1eec54b47c58f8a12ac64c82dd18a5266e3a68747157a2adc31d8aaa8f8b329416e8c628a1f2fec2ed87490e9a177c3148a4108364a4c1ba8d170c562afc3a385cf0b920d741aa82e7133607440e987c50d261f9c261850f075a1ad427b81fd154e4a1c3dd91eb0c821fbc3348a868f771d343a3929f1549143e1ae835505ce1d2c3a483dd23ce1eec8f88a9d14fe2a645518aa1130a0adc335850f0db2117a3e2c36f0cc61f141d583a909364a523e2c5d30b9e1f141ae835505ce0dbc1b182a7147a0f741f083a5002a23f40828d3908d6289251ec35d06aa0b9c51e499b86ba0d5417385db0e921d342ef862914824a4c1ba8abf0ba6173c1b181f918f2198c94e899a98f307e495083ab07521ad427b83dd18f2348464e8c2f051a2892950c5db0ba6173c1b1835d253b0f3c013828503c1266e1d584ef13352fee2ed87490e9a177c3148a4108364a4c1ba8d17157e4a7495092a317f52dee0388b7a97f7174c2e78bfb041207f41e783ab0d6a4a342778662a5472afc52085db0e921d342ef862908364a7495083750c560dbc2e985cf06c60d5432e92a303fa0aa40e98209079e0eac1d4814725294a8e5fd8d16a543022422680e90e060ea294ec1f922ba31e25a9c07116a52a063348a80a537342c3928d0ca533155c1fa5297804e0f3a520cabf06ea176c3a4874d0bbe18a42e985c9085a18ac05580ad014a4a641b78015015e345c2e0835d06aa4a7432e855305ce4a5c94d8459075a1ad48f881fd14822a9c3dd929f8c762a7a94dc36f002a4a5c2e0835525354a5e3a587470ba6170427b86bf075a050c94b529d957e0dd42ed87490e9a177c31485d30b9210b431580ab015a029494c929306ba0d5433182e50b214a6e0dc80e4a5330dbc00a85d30b820d5424d810525314a4e1ba874d0e92176c2ef862b0c52174c2e49293045a10b294cc1b9075a4a5e0728458a527176c3a4874d0bbe18a420d86570cb2345c9498abea52b0f8400a5293827e4a4669087251a392a3e31a8a8ea51f1b6c8aa528d86c60d541544c1d8b820d54075814903712fee11c823517f50da61b48c1c91ab1d343a388d4a5170fdc3175289841207e2943c9ad0e9a1d2c3a38ac90c762b42532c5fd10dd29462f4862891ab299446a8a5094cb26b43a6874714ca18f4533528580ea085a66ac5f319a94a0e2ff83f0a5030b14369527f8ade156293ec02f0725287e189822e936f287c0b689b6a4f7091c124825f03f549e619d81ba80c7018c166816a98032ffc60085d6a4ef03b4073927584c2040a939c23116e949c61048db0a4df0f3c2df84fca4db10dc1eb526b866a0aa2934c80d07ad1f760ef81e1043a09e43ee512185ba4482933c3af075530b66178c2d06d5499628f816aa4c717c425852618e1a48a68f291b8a31f006c6ba4d15a246486a688c3fd07060f64254852d0949309e3af821894871de43aa491583f61a961188287159912c6258802b1cd6100c110802f20f2005c0418c2723a2498410c44b1922a41e435292611a22410c613918f07fa020c25891051a2a1f3c8e89141003a09d46f08279148534561408d131a2e020c10d8219046208740fc81fd03c60824102828704f20a0c6f0836b04e20a7c8a091711e8d3446352891520f249842f69105208612c6613918f0bee0ff404184b10fa21f3c408914107ae480c21991d71e8d12c668a8d110106086c11881f903fa082414384b11bc147de01091c2922b1a941b986610bde178c6898d17010648a493187d11022309c8fb89151bc249947a38b8180662e02932c373020a13bc8eb887d002a0eac07091b0a4c7020c10d92619f460b748215229846247de6898d170d4a1a4c8c78c2703f207f4103828723ee441482192290f9e45049048fa2a453020c9148e6b0442086416e8fa2a45317bc6898d1701063e8c9148b3305ba1f6410c883724c20f5c21983ad075213a426f83bd0bae12e45c352618bde08740f1827907ee183458384a90ce147de2f7866106e612f40c783bf077a2bf48de8687093e1c548fb4c47843a311a92fc265045d446e1888284896300741fe82770fbe1ffc408875d16fe0e0c1eb83d900620ed41db84b10b0a446a92ec4b30705496e21991d6a4b31d643d5817aa4af06e40765255861a09741b552078062470a5eec6fd0dea15cc9034bdb97ba2f6c1b5525398a631441b552518ebe085a927c4ab0ce149361e08212a46713e40a65187a4661fec40683d70866461c1d6524b800e44bc90c52498a4a059a923c2690ca9)) (q (ReplayFast.packedGroup 6 0x2a6453dc13f14f52a661fb8a9384722aaa547cd2d0fce341a53ecbc5026e2e5252bd15d188231dc6398a5181022da24d6c7e723e5266e1fb876706412656349872a91fb197427e48f38b920d740428192905f009c104806a87cf009c1f345918e921d1c2e485c106ba15548c586f6864333ec1fe8cc8835306a419085b887a7133c246413b94fa339c41785e702762afc1b788f30bc617f41e983af15260fdc2c884330462020c15388130ec647c410d48f3905e0f4c1d78a9307ee04ec55f85e70b2210cc118874d0e92177c31588df843a2aaa417cabf07a60ebc1d5882f09ee47ca417c13b157e16442e98a7d0b821164070836f105e005455f859108662bd455e8cb4905f237c2ef882e91bf2654528482f954e04ec41781f30e961d1c8fa482f94fa17a4005813b157e0f4c1d781df153208b494687e711f916468c283d287cf08240ef43d3957e2a9c53e8ce711be01bc00483e7027608c42e4836706ba0d5468b8249010a038406e8c5703262f841d683a9099e0f045d6801911e60f4c5b28cff23ae30bc01987610eaa204c891821b151e0b4c2c88d2087a7315c53e8ce707ce179c3a687490e8e0d741aa83f707a60e5c31485fd1a420bac55c81910c7620ba479c8df010a2f8453e8ce700120f9c2f3874d0e92295c4cd48df957e0f9c2f3836d0e9a1d2c3a4874711e610cc0178015135a109c31488df0bbe2b1635c91f2935b0f9c0178aa717c226b452bc3e70bce04ec118874d0e961d243a388130ec64a1410e862b03be177c0f991f4935b29f467383e70bce1d343a4899b854e0fdc31485fd14ae3482479c13b07ce0d9c1aa83ad075209241e0802f07ce0db42e985c106ce0d5400a88df084e040c47948df899e29f4673808307ce179c09d82310e9a1d243178397043a12a4249821711be33fa1f3c13b0ba6173c1b38355158a0f9c21983a90492266c1e78ac9010a26b2564ca7d19ce020c65a813b04621d343a485d30b922f8421683ff004218bc8e8821d250926b61b78015075a17041aa80fd11e7039c0a281b887cf0f9c53e8ce7135a1fec5628cb50e9a1d248f987e70f760dec1fb8abd0c5d0f9e53e8ce7135a1fec562836f196a1d2c3a485e507ce177c34384a900460e021f3c5e50e9a1d241f385e30c52087432c83f723e223ca4d6c083027608c43a687492246203410b89ad054d2b1653e85d30b82114c56285cf0ba60f243a68747167a2cec563c6351a2d2b1653e8a52957b29f46738083027608c410e822d042e2f843e883ff10220a9a55dc37f225e1f2255cc5c90b82123c2a94aab81062aaa55bc5e50bc52aae8a283d6954f45ac09d4aa186ba0d541754a9986ce0d540fd8244952f0dfc89882a6932b1d343a485e91329294653e874d0e92174c2e4842d14a12a4e2f3927c95231d243a38b0d16821b6c59f4a8f827608c43a687490106085c10d821d13a245dc3174a8787ee0dfa319c35d06aa0b943194a7d94fa2afa542c75f04352a0e67f914d193929f62f48a7d0bfe0dc42f1865d23e529f62ff813b06e20d9c1aa8249011211342f183ad07ea125c53e4a8190ea1f3a53ec5c90b82022494c4a4d889a0922524c5ff06e2289a336c36f0bc504ee55f836f027619b42ff8a26948348b424348fd99ce2f8462b8cff00ee2da2336c7470e9204ec33685fd0de617242e085551492290455f87e711f929263a387490cda17f409d86f506ba462c0fe466d8cda3482520c66d02762afc1b78d31147b17f4513c5e90bc519b63368d16944b1d343a48a26935b0874945499b8ba6173c94b4805a3ca1fca336c6d706ba0d54173813b157e1d343a587490e8e17242e085f1133626b43f388050d72154c14384cf0cda325467191df0db204fc31a8aca935b266c65482df027e1d3431a8a9e909321243e8499b8e8e266c65482df027e2a924cdc6d7157e17242e087e70aa619b4673470387ee12a4581466d82762afc40287470e961ae426782870fce1d343a480830cda341c64c82df159a2b4c13b89ad043a1f7c317881107ee0a9a336c0830a76477c651848d103e20341ed89ad225119ae943874d0e961d1c524450f8d6a4a32153c08307ad04ee68b813b027f190c31c805082771d343a485db0bbe18ac3148abf0e961d1c09d81f90a1e109c33587ef15a204fc1538d188cd719ac2ed87490e9a177c314850f157e04ec0fc81fd1a2e18ac10e874b06c60d543368b370cae0aa4381838503a21a2a381c30125360dbc1d5818f099e051c254838b002a01bc8a7466d8a1e2afc1b785cf0b9219b41d5818f0922131a336c5db0e921d342ef86290a1e104c679842717d601dc55f813b03f207f4315821d07ee0f043818bb70032085c3e8877b1022026c1eb80f10866305c60e83ac8cd7143c55f813b03f207f43a687490bb6177c31586290e9647cc35a81d107560e143368acf150a19ac55d466d8cda2a0455c466d8cce19b2287c50f196919b63368a82854f19a40e88a868277143c2ed87490e9a177c3148abf0e961d1c2e785c9054e1fbc568899b02761f9c32b8a250e8e17242e084130aa647ec563413b854e04ea512ccc1098629f2153c2a71337197468b88fd8bea17c464342a78a1e345c55f836306aa23f415387e7133628942fa8c6c944b176c3a4874d0bbe18a42e485c106ba0d54209855305d247e454e86db1589) (q (ReplayFast.packedGroup 6 0x1d2c3a485d30b820d8c1aa89fb0346075c38280a30a1e1f9c33082a9034a457424a84990d0e0eb4219845908d607f411880db016602c41fb88de88d70d8c1ae828506aa0aa4643846b18d6321434b86c48e0f0a1c26789b88a1f047c05088e913f6068c0eb850f0e0b0e34673874b0e8e020c5398c690e0a343438387b1151a0e346868a7319ce2afc3d884cf075a10cc42c8cac8f63339c29e808316260e3455f83470ba60d9c2468b6716ca207c21983f71336448c05988f902022cfc10b4707871a34346738abf0b9e170427e8d39075a1a5c2198b668e0b2a841c68abf0fce34e434c8abf0fce339c1c6808316261d343a4836306aa47c41548cad15d62ba43048ad28d8b09fc56a445f9366286c0b68b0e83af27ec474845f0346028c0eb850f86ba17243a487470b820d541dd41d78cc206941b3835d027608bc1a3874b0e920d8c24a86870fd906963a4874706ba0d543e241a3823e028447489fb034a117c1b3835d027608bc2e985c9085e01bc5898abf19ce1d243a385c103ae1bdc2aa87e70346199c2018bed0d2e143a333c74d0e92191c3338aa71621199e3a68749136e182450e816d1369191e52a897b02da275a0d1cabf0fce068a287c13b0ba617242178b13157e339c1a38403168a2fb43b3869914f9117e1c68bf10276339c4de85c90b82156463485d3085e2c4c1b3835d06aa08bc1758a5d04420f5c0bb8a5487af25644ec817113a90da633083ba8383155437b41a5810a339c5898abf06d20f5c0e081a487af0da42e087490e8e17241ae8355090a0eee2aa87c486d3174c2e08459071a0da46734259891e15520e0c08506ce0d5412485d30b8211640508b1319ce070410e864118161ec431e8aae83830d9c1aa82490ba6170422c8ce711aa070421d8c0a83830d9c1aa82490ba6170422c8a7b1625069e6738b13157e06962588a8e83471a5463240a981fa019a053c13b0ba6172421787d30855028e8c48abe8143047c2e0835515be06e409d85d30b922c4c11b842f011a01443f78609071a1d1c39e845f01460284491891312560704181856d031602ac3db825922ea22c43b4888104b611bc3df870d034606941a586c50fe50286051845f0276174c2e48b13046e10bc046842b00a21fbc304838d0e8e1cf40e282bd0a2e028405381a3034a02a40d383030ada062c12c91750696191c3f941a7930602ac46040a9834a00e4673807d0a2e07142e985c902762c4c11b842b06ea10bc0468b3d0fde01443a3873d04b611bc1dd80c707ae204c05488350ed2228c07d40a98ada159c4d883851381029e1ba808d13b625cc05583030ada233c0c583bb04b2285444083850e1a199c51540a18146117c09d85d30b922c4c11b842f011a01443f786090e8e02844ed897301560c0c2b688cf03161efc3b487b68143145c15e81c50ba6172409d8b13046e10bc04680510fde047c39e8123024a029c05080ab0152096c23787bf0f121da48d486cb0e0e1c143a781a7106902a628b82bd0ba6172409d8b13046e10bc04687ef0e8e2304181856d03164a343da869323521b22050c5d30b9204ec5898237085610bc016808d00a21fbc304838d157e0dbc3a385cf130629b4181856d03161edc12c876911021efc38688d90cca199c0508a6b002a124c26340a38ba6172409d8b13046e10ac1ba842f011a01443f78609023e2afc1a3874b0e921d1c05180af0152276c49588d9024604941dd80a714da296c28783a5070a1a1c53380e714d6031c3338c1688bf17241ae91cd15ea1fbc2e485c10aaa253c22f866719fe339c04085d30b9204ec589823708562afc3a38b690a7a0e145b9494f99ce020408f8abf0b9e170434984fd075a10cc67f84d916cd117e2e485c10aaa1fbc1c68ce70e8e117c29e8cfe88bf272c4a782bd0a2e117a537c231158108de59e823694bb1d343a488f914ba29c43038a6e91f308743a68749223a23e24d6c02f03bd0e3655f89ad19ce1b5c2e485c10aa633fc29d91f30276343c3a4836306ba32741c68d19050a1c0413f8ae2871b0d1c3a5874907192f8e00d8be18066476a1e9c3db08660f4c1d6448796de121a5e2c2e304352ede1718c5695670a341394aaf8e9a1d245598aab0c0e2aba5d6c13b1a4e08845f64b958ffe0e025b5cb2b02da27225afc4ef094d2d462a082e314710c8609d83211a5129865308b5a969b2d443048b4c91f31d343a488f8968b0d9c1b1835d06aa2d142018bd307fa2d1609d8cb907fe2f8a22ec02508b92d0611b874d0c6a297a530c74b0e922d7c3048a6095c314f42454a69901a294e04083da8f7746a441943478276343c3dd834719cd076657081d914d11eee2f78d17196a0ff452987bb23e5294e2e983470b92465411b874d0b82114c529863516891eee2e983470b92465411b85ef196a17b43a685cf0fce130c3dd863516992cee8999136868f0d1c68b4acb80f603421a3cb3b16260d1c3328ab50e021d343a4836706aa04fc31a864119aa2dac5268aca8fc714fc3f14b3f846203b241cc8390c1d2cf602886070fdd2ad655a87ee967747cc69085d90c652c4e09d8d0e948b1c945224b0d8be2349a57ac9ad157d1e0e3c180d295a328144fa81291231283e36c8a0e959301e48b94abd89320eb255cc087082a0fc2553c60b0c122c4a54cc5d306ce0d5412485c108b2) (ReplayFast.packedGroup 6 0x4ec06c8d2100a247cc64f82df034a195c6928d1706ba0d54173874d0e961b648aa8635165d036602891f31a2e0d741aa82e70cae34840508367158e0acc38085f3027e190466e80d9149a2ac2159d1f11a42345c394872706ba0d5402891f305ce069424280a10e9a1d241b38b310c7a18ec5518b1b048a09240f280bd089a038c50682b30d6a0a8c3dc8b2285671d243a58b350d261d1c2e785c10d7e2bac27d82b3023e0a640d687bd0fc906961908051034a197c9488d16834b0c84690813b00a20d741aa8d031a0e0c0432b8d0905ce326416f81a486430144690813b1a1e33fc32d8ab486034a6c683423796d628ca100c16f1355070609d8c5b1a421d1c2e485c11a06155c53b4051827601446918c9f027e04ec0288c5b0276014469082df0e961d1c03f8acd050e1aec58640a79046216a028cd1701420dc41a385e31a42029c29680a106ba0d540e086d900a208dc1ef82e70c6e26320e0cd21014e2744050874d0e9207041008b30838318d43f740a79a42029c1ae835505ce2edc0d2c7010fde1d343a481a38c6a2cc2053c74b0e8e2b1405391f282d31f8413a40a7899e34843a587470d760a1c0538ca523be34243f385f319b9029e3a587470d76029c4a48abe81b3289402840a78e960d1c3a486870e8e1aec14384cf06ba0d541738d210546029c3f38bb71505029e2e985cf0b8213ec180848f10ce0f24548882f0ead028e10481fa81430c84051802b01b22afc05180a701421f9c589823719ce04ec1b3835d045e2d140d1816881b300bc05140a78276174c2e4842f005a10aa050c0a300561d243a385c90b8202840e085cf014604ec013802f0ba6074c1e78abf15f607e452b40a18146029c58980d9044202820b4c74d0e962982050cb130e9a297c11b80a1162608dc673874d071a05a2050c0a1157e339c32e87cd098630ca06cc0a3014e2c4c11b8ce70e9a03641c68be681b30d541b3836306ba2f6c3a687490b9e17240178bd3098a12b45a640a799ce00bc5a240a3814e03640518b13157e0dbc6738347027617242e0836706c60d741aa8015034a021411783430806163c5a2876706d215545ed853d14b90da655f85cf06c613bc8eb80df02d605321a1c347157e0dbc0518015034a0da42f1836706ba04ec042822f11e62c4c053823701b2339c3a6834323ae21f406f86f10cce2f2462f822107190d0e06c8abf01460dbc00a81a506d21f341b3835d027602141178b13014e08dc673874d0b9217042aa8a5d19de0e341108342871b130c52f43698e921d1c2e485c106ba0d541b4434399ce2c4c9318bec834f088494241a5957e03642e985c108b2475c1aa87490e8e17241ae83ba814f036405180a7157e174c6738b130b8211640d283ad09ee498c60c41a5957e174c6738b130b82116428783ad09ee05a69318d2c81b3028461740a3814602846738b13034a1b149318c3881471d243a385c90b820d741aa810507750286589813b0e9a1d2c3a4836706ba02840d380d9071a05a45be8b830c1629e4117802b068606940514343814205a43a5874911d228ec1b3835d02762c4c0d3874d1706182c53c822f06aa021404f8591049223fc60980c5159d05a61c680d919ce2c4c0d383fd07ee028408f8abf06de0d1c09d874d0e960d9c1ae86070c1a2de453a866b045e178c0b48767197a16440d285e082d3047c1c6874b014203643a681a71626181c5bc836706ba04ec3068a75045e339c1fe85cf06c605a41a1815717462ecc2c881a50fa50e360d380a1023e2c4c1c68abf068e173c1b1899b02d22ef40ab83438e9a1d2c3a489510c0e255206ccb13034e2cf406c86a30d26028408f874b0e920d8c1aa83430c0e0aa458243439626069c59e80d90d461a4c050811f0e9a1d2c1b1835505522c0206cc4cf071a2afc06c84d106861f9c68e43439a1a1b1468540d9871a133c2358abf075a2c4c0d38b3d0b1a339c200840307f602843a587490e7a174c2e0883b106a22243b4872b06860cac1948459017a03dc06c8607159e036c47f40d98e9a1d2c51b80d911f511ae5c786c51719069e190846b034e1a6426786c51a0e136469646c58e961d1c8d741a7890a069a34cc46b19ce341c5b28c5e88d7174c2e4813b08d610ac21783210142339c3a585c10b221f4c0d28c5715ea155467f86990a7a2dda34ccabf0ba6172409d846b0856315c08f85cf06c60c8421785910fa606941d583c102d21f1c0508ce70e9617042aa8cff0a7a25340928a30834b1d243a385c90b820d741aa83bb09320692335c5cf0b82198447e45918142174c2e0836706aa1164124866a8a1f10ec54c44c38c7618f4555446b962602843a6874b16b62b1c11b4321871a34820d1c6950345075e3ff8b60834704ec1b3835d1a5a00ac1178bad168102860d180a1023e0e3409d85d30b9e17242e0836306aa2bd4235802f0856130c32b865909fa0aa469c832103ad130e1a3874b0e92173c2e48a4688d711ac0d18af509861d2c3a3865d0b221aea261c38d19ce04ec2e985cf0b92170469b8d0d0aa600bc21584c319920c842558b4b0a7a31a2235c1a3005e0d541b1811f05522bd447480a1162604ec2e985c9085611ac34a886888d717242e784c3023e170427e81d71a1634d450c8b49025e2bc20ebc6970d322bca0d1c8e90142047c55f8ce7068e))))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc2e88361037e0ac415e82b515ce2ca456e8b5b164e11bc3698b130d261ac458f872f1642141c5844b5b8baa0d9432a4b558392072c0c885cb06b61b5c38f8b4b0db217541b286550c6a2c9a5a6c1230562447c0d64b4b8392072c36f86db046d1b660e481cb0db208061008a0c969310540168ab907e6253c0d18392968b003c30085510b22127c2bb8b41936204fa59fc023022e0e0a59ec57116a92cee1d483ad166b0ebc2678972966315d42874a6994d2207a597c5f50bf642aa479cb0111e52c8e03d8c7c89f7165427d4b1b8a4a05aa589c2cb0cfe1b52588c0790ec12c3e25f84c1027d2c3620983f2960f01fc3b04b0580fa006c55f4b01875611cc1d64ab78cae2ada57ac65d0bfa1bf23c1c78304352bce4de853f23412bc61f9847107e92bae041924a95d317f432c87130df52b8e014839095bf15c42174acf80ea08842018b3a958f11d43294ac586e6196c5134ac18eb21e4c8a0811d02e209d23a4c01d0e912afe018843b22cd2ad61c087fd156345445504aaf8b4e1cda457c571031e11e44574aa7882a0fba551c601241916d62388661060219848d185b509492a86256848a953313b41d6418f86da063a548c025224d2a3e1b5859707e52a362ea85cb085629e2541c00b016529f612280e494f717cc5f24a79839e072c01580b294eb0d941a9824894e729d4539491b8392073448d8129144129de2fd8c8294eb01cc0388bf494e72efc03c8bc694e3073c0e480e694db17ec63a4a6b839e0724533c44d01cd29862fd8bf894bf295c52ec5fb0be631fa52dccaf0be632ea52bccd90bea31ba526c1cf0392072c0058a4c948f28ac0e781c9039601bc03d8a4700fe01d45e3802b149b02cc1ee80e6948f01fc5fa4a3b9476301403c8c4c9477020403e8bf4946f17d4608476f83920734082876e9457020c03f8c4c944b31d42fd8ccc943b33342f98d04943317442e185d50b9630042568c06942b00ac5ef49fb86061c324edcb950fbd2766085827093a30b1c15f81fa9397176c2ef830d062218c2024c7950ffe1d7408d804907012706015822d03c509662b7859504b126f629f848c937331c41498c2883b70d7c1ab82bf03c2076c2f4822e936f096c237864a8a170dbc1b8847508a5140e15e851702be142c07c44ff8a0616f427f49b58582097c0f982128d8f0af436349b38a7e122a4d8c5210a320eaa4cdc4e90759263636086bb09c61b524c1c5bb0b8e1162114c22b044e04ea112c225045204ea4b9c48912ab45641c048e588921144451813f077e0eaa1c6c38d07591bae18888e48ce700bc1b784130bfe49f45838a270c5218b41df83bd0af219cc115813f0e3a112c37583ec92a3021412080e5066e07f24a7c089089a0fc2451c36f074a228c93e8577031d25363dc92430ca5252e1d483ad0a360f3a4a4c2630b9e1ee41d444838f72194c2418068925718048cb491f853e07f2489c797100123fe2f781e091f7009c47d88fd858607ea47dc06511da20ba47cc71b0e4216ec2b9873b0df923ce1e783aa91e323c421d843d203523c68168439204523a619f85a70375237e2b9871e91b31d5c15f80a291ab17a431648cf8bda088a460c5270a46063a458c6f70dfa196439048af8b2a04fc28d8519031d228e0d2859d031e146409f487d805e17bc58383f324fa14842cb856f08e604fa434c3a9075a1bc62ca86f0909f0ffc1bf47ef8b4249e23f6c53b22dd15fe402870c832715fc0c947e78f2e04723f2c57b03251f360f182c703bd0846013821103bd1f1e013821103c11ebe3d788128f8b03c402b47b988fe194a3dbc02704121ec23dac577027d1ec60ef830d03c11d5e0138c3c8e9b1aec360851d0da91d2e2d187388e930ecc1bf47478b461cea39ec20d03ed1ca60ab80588e4f0c5409d47058aa2468a378c51b03811b1621d83da8d5745f424642c5858a4a0436a86ab156d1ad63fd880d23c106f620883bf027d052619b85a5049611640de847302920eaa34cc265060e04ea335c4b3070119060e781cd0c81199e0c18c3e8c83009c10480648c7718cc1c1463780f61d82319d1590915182e0e781c901c917860e781c9039a252c45780c7123d175e315862d0622174e2be871c8b9f11d413186528b9316840db45c1805a17641e08767236a0eac1d4842508e216d628c859d027d16462a883f28b1f0ff4153452b810a03f4012845d0166143e18991cc89a3022430083f289870b1436a446b8a3a1b4a200c519091e13f21fdc5af0b6616d436d831f24c10f7e08284f10cbe128a1ddc2cf0da9062e2b691e522ea1c3c171818a856f0adc33486c6871b03ac2d08149066e06e21b5c41325050da618a86270e3d0d9e29582d102d50d8e295851f0d7d0d7628d8529029d0d562958166868f13dc1d643438aa219841f9800f09490c8621391ba860315c42bb84a485df02e4059826702010bb601c877f0f32034c5b7813880a3014492a42b380a246f20e0c05111e10696028884e834701448d8413f80a2175a09dc05106d50286176834d05dd014605080510c0218cc8f940d999d60e02028c05101b2195c8f940d986ba0d54173813f23d6348406c87ef027e04ec38082df193d04fe06c8d21027604fc55a8d24827f03643f781a5090a348438081c081b3348409d874d0e920d741aa82e71a2e036464f82df0346) (ReplayFast.packedGroup 6 0xd4c2c185870a7214dc2c289690322259439d87390d66272430085e30df61c8434086830e5f259c088895c84af073c0e485d506ca095c46389c70baa0d9432a820316c21eec4d48517037e07240e5825712c21594448872f0322161c41d8855039e231c5048635136d1cbe1018b610f7626a40e481cb04ae25842b285c3037e0d4c4fd873b0d261cba502c25516f927ee10181c904ae2d842c185390a6e16145028a010392072c4b088970b860d6c2e583530e761ce435989c90c021bec2f187210d06274a4e4c5c30baa114c2768ce08f7722440e482570406072c4e489fb0f76160c2c38a0506360642448c1c904ae17541b28745112127ee0e48257039625841018b610ba214445018b1313a7042c4f649c98392073c46385d506ca271e23788908f77080c0e481cb04ae25842b281bf107622043dd48918caa28223ddc2030392072c12b89610aca2d8428385d106c21eec33286d48f7707240e5896106b6172c4fd8a0d0e4219e414bc10d1405095e1018b6103960d6c2e5816f052e1c8412b89a90aff19e433d89a30ad304444c742578396080c0b78b5b134e16240e4825703221cfc0e788b908de172c1ad82970e42199438f88b10c022d8415e8517037e339436585310f750a5e12b850716d1095e0e5820302de17541b282570caa269a12bc20302de170c0e583530e761ce43498297135215a42b189ab0dd2095a2b4c20316c2073c0e5816f117211bc2c481bf0e5d0a5e1a981cb02de2d841b081c906b60d940e689e70636265c0a881231859095e0e5889106b6172c2b1855f1356268c4a987208407080c2ea836516420734101894304ae2ca428b82bd052e072c4d281cf11d6072450381bf04b611bc2b48185034115a60e68943039e23ac0e48a07033a066419383230a062a7457382fb808a01344da8a3e83430684237825b0573061c3fa41a184b606840cf834b0f1a2d5212bc297040607344a181cb039e23ac0e48a070a0e174417d825705720ac415a8a3f15ce2b745ad89e7164e06442378593077607344a181cb134a072450381bf0cca19fc33d8b1f16d615a4288857e852f080c2ea83650e8a2c8212bc20306060bec12b81cd1286072c4d281c9140e141c2e88361037e46e48f2810d163e0a5c36a43038392281c0e5832b064606444f38ae685f7072c10189a50392281c1ad85cb05f60c0c56e8b9516d51f0e0868b1e8b671e345c142978cca19e45b5856d0e19095e0e788eb04b62d6c59342038a0e073c0e481bf0396248414b816d05ea233410185ab0b6616bc288850d0a2e28a45168a3104ae0c6c0c883410f121fdc12d89c88f1317440e482b9056a274c4f9867f07750d062e883610392222c441872b0d261b443328679171d0c6e2e183530d5a1cea12bc1c903960c6418f89f913ce0642101c1c9052e05b40e788cd05ea24840df81cb0636274c0268257068206445ad8a2f0e8a11bc4e3831913f2279c518818301f61e243e18202938f0ae412b804d06961e345be434192420ae40e781c902da233412b804d05ea06fc2ea83650e7e0c7c1a581830f1a03ec23789c68637072414b816d039e23344908507037e072c1ad85cb16f20c6c1a082b1057a0ad44fc8a3113e62d6c517846f13ce06445c686930d6228b42c6872b111220ec4e68b958cf61c825c6c5d106c21b4a4f3c5c306a619a6357873a86370a5c0b681c90cd20c6c18c89e713f207cc1b28353048919a614b816d039e072446685d506ca19a412d89c68cd30a5c0b68b7903920bd428385d1037e1fdc4418b8d13e619a451883bb0cca19ec4e68b8f8e1a28ca334c29702da07245c689f3124206fc5bc82f516b628bc3fb888306b6172c33487210d0a04345144b8d852e042c4904669852e0bd40b685070392072c4e68a330e5a1c34334860913e607441eb4b83809e11b45bec18301f52de60e4874513932d6c51749c78caa28ba14bc92103960d6c2e5829713921c844e38b738cf619e44c98111137d271e2e5835b03960a5c4e4871f0e4219640e4896b063a225449085d506ca271c32a89c516e61ba45bc82f113261a0c2f14b798396073c45f825b0a2e0af43a18665037e2dde3fb886d0d952dce0e581cf117e0d942ea8921138e0af432a89c504b61d0c0e4896b063a141c0df81910b260b543fb888b16df1a5439542978392072c4b5831d12420bdc14b89c70dfe0af428b8b6f0dee1d040e581cf117e170c0df85d506ca0d4c32a89c504b61fdc43686c90d261cea5b7c5071a3d0a5e37f8507052e2da637b8d1e8fd719fc4df42978b860d4c39d82f70e8207240e5896b063a073c45f8921037e17541b286930d5e266409182b10caa271412d82dd0fd6221c14b45078b860d4c36b87390a0d2d9e0e781c9118e096c50449a98392072c505816f135108060e481cb04012d860e481cb039a24240b7891896ab060c3df4b09938e05b451849cd82da15b451949218392072c0e6892102da2442397c743057a145c3dd86c88a0f172c1ad86d70e3e073c0e481cb0baa06445a586d911d62d54283825304b627349238b268a0f072c4d285cb06b61b5c38f8b2b0ada0c0c0e48a070b260cac39f81bf0baa0d9428387f711161cbc3498b09164319545934b09837e07344a181cf11d617441b0846f0fea145c3698b288a0f07245038593065607344a181cf11d6)) (q (ReplayFast.packedGroup 6 0x170c2ea85cb017a065c0638c3b1376116c22c876f0826131207bc1cb0392315411b81a10ad6117c0c288950b860d4c07b89bb0e8e1ce432e870a81ef072c0c282370342159c4df81c918aa15ac22f85a9134a0bdc3a0819912d60c740e68911039e22fc0df80c7169a26644f38833057a1d3c3b4881b01f203dc022804f011a26bc5728aed07a20e6422041a1846e06840c4c6d70b860d4c0e481cb18aa08dc0c28189134906860e58185134a0bdc3a08199039225ac18e81cd1222315407d86050ba20d840df870f10f6220444188850fee0ac415e82b5133220cc4c989e70322164c395883b0d2614443f586d08333072c0c289a5039225ac18e81cd1222073c45f889518aa03ec30285d1037e16dc2d8846908de117c44886210c26187411b898103321c3c44187f705620af44cc82c51065066662a85c30392072c1a986d703131b6c39c8190830b31540c2819903420b6c0c441a1839e072462a818502da233407d81cb0e8a1d044488a330c3a187c50d80b701262e220ccc1cf039231540c2816d119a03ec2e181cb06a6094c12d83d71122185430f81990e721cec0cec65d0df506660e781c918aa06140b688cd04b6224407d81cb04a60f5c30f82370dee095c16e8caa8313072462a818502da0bd449081bf03960d6c2e581890b5616bc28685110a2e28b4514883306361e240c887f706821b5c5a586790e3906260e48c55030a05b449080fb0c0a072c0c482b1057a0ad44fc883313e6279c0c8818b046e27345a5872d10f622140cc858d145a1ac45c641998e561a4c5c6418b81f617441ad85cb11a219ec57a871c8313073c0e48c55030a05b446682f5124206fc3a791b90696205442885b30316062415c8c55030a05b40e48a1301f618142ea8365033219243298890833316a405e81c918aa06140b68899039e233407d86050b86072c2ea8353087e288c22c845b07a217fc1d28a2d0b1a064439c873b0cba1bec3118a1b012610220c4c1bf030a0bd48dc818b0fee220c3a78769039e072462a816d119a03ec30285c303960d4c0c480f70b52024404983d708be189c11b870f0dae0ada0c5c1cf039231540c2816d119a0bd407d8605039611a4237845f11221874310823707ae02440c541898e9e1fd43b4818901ed06160e68943060620cc28b87430f8606140e788eb0392281c62a81bf11162c9c12d846f034206740cc83270646140c54e82fb0f7d0c0e2e883610daa315418187c3108606140e788eb039a250c0e48a0701f618140df81cb15d214dc0c8873f11162c9c12d81a10fee16bc2888883163e1c4433c8b2a8f8707344a182bd056a20cc56e895b0cfe1f0a4adc1cd12860af441982b10f7e174426149578cc2178a47bc5d106c21b52421c665039a250c421810b15b9210e1b0835b050906160c28c54900b1c4423488048c9b096c237864c8e5f187436c470988de210c57c457f98aa1cbc5b080fb15d2199430281c9039614dc0c8857f0392072c4b0832b0b1217441b082010db2158c47b87088e5f03ec574866518aa18142e883610392072c0b881770a6e064436f8587063e1cbc4b882f7038e23de43d88850e561a4c369472f839207340e589050cf219ec39748b18392072c62a80fb15d214dc0c8892116e62d2a448c1c9039627140b68a2e8e4b2eec5dc87251761222e2ea83650ca520ce62a8833165108de62a81c9039608da41ac5d106c20d6c2e5810d02160a142638ada906707240e58b088f7f31540e481cb15ce27d40b789968f7707240e6800b02991c3604383f28e1703ec2fe86fb0dfa188e2fe862317991ace0e781c9144623dc0628aac8d57197c27684a68d07073c0e4801101cd1a062ff808708360fca31ec5d50b960dc41b6842a8c13080c10b45378b860d4c39c45078d560f621fdc43b15250ade39c825784ae1b7436d8a3484af283c50340fb81f63152101c23101c903ee283835b0b960fec3908b690396080c12b8177039205c415b895d0b960d6c390897105ee158c29b81cf11662d6c4b6846f04b61d140e689050a0e170c0df85d506a61cec39c86810cba1bec3f988350c0247943b4870f0c0e18244b183d7085e02340e880fb009a255a15bc2570392080c0bb81710396172c1ad872112e20bdc2b18537039e22cc5ad896d08de096c3a281cd120a170c0df8353056a18f439d86930d0220cc3fa91a906320adc4af89e712dd1a060e581c9039a2414286851712d20c6c4b7463d8406095c0bb81c9039605c42e5835b0e422d6c4b6850703221bdc31a8d2e87f714dc0e5820304ae05dc0e781c902e222cc5ad896d08de096c3a281cd120a141c0df86650c7a25c42b182f70e1a220441d85110a1a145c4b3896912de19fc18d895d03220ad41fd463d8a6e072c101825702ee073c0e4817111662d6c4b6846f04b61d1444781cd120a06fc1ad85cb0e3e196431e867b0d0a1a0c4b789670bc60af428b855f0dd220ec0c8831f05aa0d2a31ec5cb06b61c7c29b81cb0406095c0bb81cf039205c44598b5b12da096c3a281cd120a141c0df85d506ca0d4c4ae82f1056a1a040c888b1063e18041a587f70f1a222c385863d12b6092405e87bf011a10bc1178963012a0f5a340c1cb039225742e5835b0e3e223c0e689050dd2254c08889668a6f080c12b8177039607240b8888f039a24142e1835b0b96) (q (ReplayFast.packedGroup 6 0x3dc0258171039207340e58177120a0af428b81cf11661d0c07d8605037e1b7c2c3831f009e25c42b182f70e1e2204441883b0fee11a4237825312c625b431083d6809f012c18f80f7030a31540b881c9039a072c0bb8905057a073c459874301f618140df804f0ac2258c30e862712da0f5c179864c809f03ec62a80f7009605c40bb804d063e161c36f8185039207340e589050a2e1d0c0df87f1110a2dba026c1cb039e0724459846908de258c30e896c809706143a180f718aa03ec30281cf039206fc0e58b610a2e06643328ae9009605bc2b288c70a6e06442c3804d009e11b40d6817310760d1412988810e220f5c30f8200809b03dc0e481cb18aa03ec0cc8ae9009605bc29b81910b0e073c46385650cca06145b085170e8606fc0268469107621ac07a404d81ee3154025816f0392072c07d81990bca2ba444b85370322161c2b2818516c2145c3a189ff009a05cc309810b13da04342f18677140505ce0e481cf118e06fc5048b6708de0682026c1c913fe27f42e885d5008a0f3c1c28296809703ec0cc8ae918aa03dc5b081cf0392072c45c896102ea05cc027804b008e267402685610abe14cc4cf9173056e268a026c0f718aa07240e58961039e22e45b080fb03322ba429b8191065616243328185057a145c3a181bf009a0624435886d10761fdc234846f133e269c310861d1301062628b80f58d2a1b1a026c1cb039e22e462a80f716c205cc02689750392258407d819915d214dc0c8832b0b12061428b87430c0a06fc12d8253049e03d44d38979130a1fc441d861f110e220410082fd046d05ce0e481cb18aa03ec0cc8ae90a6e064407b89610b12073c45c8665030a2d8415e85170e8618140df8173038e269c0c4834504a625e4310861f133e20141004189839606fc5b081cf117207244b08589038e269c195818908d2067c397899e838f096c237818882e707240e5896118aa03ec0cc8ae90a6e064419580f7039e22e45b081850e8606fc2b185610abe14c429981c70402267c4d18cf9134e189c342841304b625e44c78cc705f2043c1c18173100204845834199839603dc62a819902de2d8412a85610abe268c12b80fb18aa03dc0cc816f0396073c45c888b134e181414a80bd018a29d44c242578396095c4cf4295839e072c45c846f04b603e43c6885515f1095e0e781cb117217442ea8045009e464c4ce4255839e072c07b8c55033205bc45c888b134e16240c28b610a2e1d0c07d8605037e1c2211bc1cb01ee31540b781cf117205d40c28b61057a0d841b280450096011c10989b50eba07943df87df024609d414a41c78396158c2b082010c3a267a0c4c1890b72095407c419f839e072c45c8605037e16c4234899f0c4218744c082010fee220c38741998baa0d940cc80f70392072c4b08565039e231c0c28c5516c20af43a180fb0c0a06fc0cf8191038e08dc234846f08ca27fc5048a010c4218742e783d70402277c17f870f065248a211bcc5501ee07240e58191038e161c4b08565030a2d8428b874301f618140df835b0b9620ec440872d04021c742fe86fd0cc220d20e3c35b0b961b5c38e86d8835b013c23681a1940a16e20cfc0fb0392225c2e183530e761ce40cdc5fd0cba289a0ccc65316cd061607b8c55030a05bc0e481711416073448c8199021a280c33f89d28333315407b818502e207240b788f71415061607b8c550ba20d840c2857f0da9062e27b83aa830b07240e589a902ee25ba07bc18501ee31540e589a5039e22fc12d888b112106260cb819f0f16057a07bc1c90396061407b80bd12d6073c45f80c514ea262a0b9c517057a1e8207bc0f7039606144d28c55039225ac18e81cd122206fc1ad85cb02e61b5c16b871d0cca14dc0c8873f116220cc28b82bd16ed05ce0e58185134a315416a81cd0396061448880f7039e22fc0b9804d12ee062441982bd0e8626940e4896b063a225407d81bf06961ecc3de91a9033217f40c586e7144d062e07d81cb030a26940e4896b063a07344888c5506c206fc1a9819115ea164c0d68b4d023e062a0ccc1cd039606144888977031220cc15e851706b6172c38e86650d9506260e681cb030a24442e88b73077505ce07b8199039606144d281c912d60c740e788bf01f617441b081bf01f21e340c4819b10661b440b988d115d2264c5c882f10695066e0e581cf030a22fc0cc81c912d60734488836106a6140c08f812303170aa44cc41898396073c0c288bf033203e43c288850f1a26940e4896b063a07344888c550d2606244198503024604940cd899913861cac35b8190831303dc0e58185134a07244b5831d112a03ec0df817303120d2c17982f112fe264c30b862503161a9c2f14189839606144d2889518aa03ec0e487450e7e2e4444881910bfa1b9c30d85e282e707340e5818512220ac415a89991326279c0c540f78332072c0c289a518aa07244b58173063a073c45f8237034216a42b5856708be26fc0c480f703221bdc12b82b901f21e140e3888513290ae60e681cb1222073c45f804f0096011c4d79173056f0e1466341c78312072c0c289a5046e0bdc3a081c912d60c740e6891101f618142e88361037e1e1c3c691e50696071c15e86650da220ca12bc0f70dee07240e58c55034206240c282370ace26fc2b5845f12d6073c45f80fb0ba2) (ReplayFast.packedGroup 6 0x3ad48228f1f00fe12cc020876123da20041fb879f0a563682057c023019e1b442f6803d00f61d4c3bf81050bb2003c4458f671e3e12cc0cb91ed07ee02ba067c8330da2221a057c3f1015e10cc06746d19006008c2f984b304fe3e8c03f82dd0da209d230ec4b30c3922563ae87df001e12cc13f838304ea0fdc16f82d11f510da62ec800f02fe05e42968369167d224694482091229223e13f8ab2911717cc828461d84fe1872443c5f320712216020843d0472065c1a0486b8fd221aa441c231224922062fd887d8be63fda43dca6f043521b63e8821890ab1f44591485184620662421c2dd02d120ee7bd82dd203120ce2f78832907307f416081f8906b17bc3df4833873a1efa067c0ef019d206e1708af2873b200c01184ad0be60e743ef90431f46205e13f8620900717cc401480581fa02c2401c5ed22091fde16e82188fd717cc7d146a583f61a940fc47c38be637823dfc5f320f11ef62fd85f31f951ece2558ab48e1b04ac8a64313854607ea057c00b001e02d40598313015d15d613f811a8a5703f4005800f0e1a15d429547a18a7a02041fe874315fd1e7e00d83b30cd50e1e02084d70a6506fe3a385bb0b7e16f429581bf070e0f220dfc0fd001606fa3c6c4b321d91e2e29e808106a906fe0548069837e01a23c4c5bb0b8e114a0b3c16700c91e1e41c87fa8f0b17cc87147838be2439a2bac57501651da6130813a8e8f003c3a3474f81de02d22b3c7ff0acd1d1e07e912b01ce1d1619d81b88c7712b400785d907ea0fc429683f70c751d0e91f87fa815f473405785750e19059e0b181670a5201a2214c429027d1cbe3ff88230e5b48bc1c04711849207f2387c7091d4d1c2e27783aa8e1317e477646e787fa470a36dc03515d51b6616586d48da31f7c3ff875d073e0e02365c1cb039e02c21d0c08307411926187830d0c920d64187830d020202c2363c0410eb91aee23e842a8d6f452c24446a7a39e02e234ac2dd0fc22c1c09882768d0b2db45294677a2da09d2339c3b322e5193676984ab1d95192e19e86ba8c9302e423e80b088330cb409d440f881e1062313c44b1335143e28780b48c2f0cb430b46238bb6188a1e1c3c3075518962e389831295188e26f89b10945188616e82748c3f0b7430ec9db04e9186e8c582e50c2f0cbc0fe46138b7616f426645cf8b8e173426645b990020e022dbcad513d6049449745b38b6627c409189328b6b0b0c0b345b3825e04a448b45af894616bc25345b19dda17c477445af8ade13322d6c2dd224916ae13082488b530cf439c43a187fa486457587fb074249a22c9c53d14a2122c1d789548b232e2c338456d8ada3b322c3c53d05ba454a2bfc53d07b115b62f98ee8873b1ffc411839c8ad70ff491c83a310fd159e21f83828abf008c4128801073b12241ce83808abb0b8c88c455b9d4e14e62fa8ee88a6f15bc2bb83f28a6714c441288528a6302043b045238a7a294a288c4b3182914362ee88028a17154416885b507e9140e2b7813e89971f843b081ef04e5132629e8081227d11b63ff9267070111a626585c50991119613b86e5050e1c8c3604419883204fa22fc5570095029e053866e88830b8429f9152887f14b41b4440187e20eee43483f486d30fdc1f943559042122a1a5c07f16650d0e2f788e4868301ec3c143278bde19ca191c07f22410c860438b488637082447d430386da22ba17fc5ef114506f61de81bc85fb21f41f8425180ea48c20d0c4710341067e32d819e81ef094407b41db8582076a17dc413151d0be60078a4c85ef00645bd40a9804a02a217ac5eb2355013628b804c85e717fc58642f18112299a16dc10516bd0b5e0438aa685ab165420042d18c021642162c60106850ae62b6872c81f717a407d42b78a462c4a15ac08914d50a662d1850a852f17a44e04295867e2aba12bc527077509561b688c084a7179c190423785a20d52100c57d06d1018e2948062838f17bc93e41bf859a059a0d6c3150af21c7a0d0c5c70b9a11cc1c983910bd6131a0cfc4bd0946002c8da419d8aba16ec2ad4199854607f20c4c5730e39061612e824282e7148c36a40fb805608b40ef40f78c7e192a07acecd1dd210dc76c404f82be0a64443879e809b0af4364404b8b8607240e5835301f63154027819100961ce439d85fd0339012e0e481cb18aa013c0c880f7009605dc0b880fb01ea013429c85ad0b5206140e68905057a073c459888f0e8618140df85370bfa1b9c31185e312c618941eb80950812205c16d817281eb1b5c29b404d98aa012c16d81c9039631540278191030a03dc0258171039a05dc4828517111e1d0c07d85c306a603d40c483d705e601342b1856112e2258c3118738809b220c30281c9037e072c2dc870f009a25c20c4c1cb039e072445981bf031216e4234846f12c618844b641898392072c0c440f5830a315407b804b02e207240e681cb02ee241415e81cf11661d0c07d81bf02e60f5c07a81898ac615844b8862712c503d662a81cb039203dc0258177037e06143a18171039e22cc0e68905057a05cc1eb804f0322223c07d85c306a603d44b886170c4a2f3439c417385e6094c3fb40f5830a315407b804b02e207240e681cb02ee241415e8517039e22cc3a180fb0c0a06fc17b870f0fee220412d8253107625b41eb84690c42258a027c18518aa)))) (q (q (ReplayFast.packedGroup 6 0x17b404182dd1122378a093c023096648644008797024d056e01184b304fe1fe490c4159808605647e88043203e17b402190ad00863e0413f804300fe20bc019886c82b3056444b815b0bb2003c1b483bb1d6a003c2ec83bb0bda3bac01184b304fe3a6416e82750b621f7c276846c86d340ac41a8f8d04fe01fc16e889104ea1f7c5c08dc682b30da42f685e9008628b43488fd702b23eea516c03900f6008c3ac87ab216a3e0c81084b3032e0b7413f8ac102fd1a462f68043203e008c021815902663e1a1b4c5ed0bd201ec01c88970086008c31b880106d21a4442684b31ff121362ec800f23da0e041fb83af07e612641d546919f7a3f840ac8fe486d317a41ba8691145a10cc4268fa1007201ec01187590f561d743ef86371002065c3c083690472412a426c043109a1fdc7b3815980f600e40ac484d86ea28b4219802302661e0411c90428d233e34011902b0267065c01c807b0eb21e6c3ae87df0fa20b7410d884d046207f414389d902651016254838086d30b741b4827482b726144e2855a82b309fc259802323da1d643b084050f26450441f8801023609cc337838102b2056c0ab829107731b2434883b8824f1f84093482f8966008c3ac87610f26200408d838102aa055c1d7882f1b7d1ebe04187ae945f007401986e6945b176400783ad07520fc4200851b08f219041e74429832e0b741a04421884210a2514c3af07ee26a244ac3ff1129288e2c791312431286e0418f8e942708e43c0427185ba09c2507c13f056612ec24f4a098472086a502d0a90bca42b2501c451089204fa500c4f308a20eb24ffc43b214927f62fa90e293f70eb458085db08962d124fcc3af14a127d62d080e68f5f44dc3d7817e8da31b4413b47438e860e0a093c27f024d27ce2fa90fc8d0b14f434249f18a7a02043b08685904a204c42984cf0d0927b629e8a69154127ae2fa8faa824f046c093827293cf1d844b849db84ee220e143888303f9274e5838970890f01d471643d5890e0f524e6c5f51f211df6039877c939308843bec023080e060c3be838290ab1d7442a49c7880e01c48f6457fa08617d47df437b87fa14f42bf8809101e44bc8a88a4106f527162ec89c3801e0eea4e0c3fd230d26961fe89a481fb03f405949bb807226d611c9250935f17d481649a980722b224d3c5f5204526960419186933f1b5c16f819d014209dc0978a06933705fc097827693331eac0bf49959eb2262e2fa8fa2930b3f7c4c0c5f5218925de0198d6092eb2cbc7e8486d80863e044368dbe92e717d4735443f8ffe208c21f838287770ad41dd4971904a2004396496d895a008c3974129823604a4244443f887e122a4b5c039162125a601c863692c71af44b0c3390e9521a61ee8868929f138c1d54933890a225a1e1c4e3078513162ec800f0a6e26c426243bb929e11341dd457f810215fa497c4af0915248601184b323d923ee1fe89208087010c46648bfa06a041478f489984fe19da021c5ef00861efa15ccf9d020a3c1a026c13902ee09da021c04d008624bc041856b057212cc45f85e91132041487048bf804622fa15cc04d0ad6010c497802309660ae4463c5e91f4115ae2f48932874317b479e8105218101361d082dd118e008c2b5827f04ea1f7c3ec87950ffe20dc026456b874201fc4638043106a15ac47bc8d1020a17b47a443a18086008c3fb84b307423e32463c0410046258403f82dd0eb2450447d896105ba008c03f86c70fa244941188041000e1ddc583880110261814021883507fa163c47b8749086617b44638eeb2256378a4b0c0230082010c3fb84b315d63e324afc2df04351fde2f68fa48f4b3e5c0828f008f3f3cec08290be876301fc3fb404d89661e7c1c0866f023617dc1d882bd009a1e940af43a380fe0e8a4adc07f05ba309a4a1c5f321f923962f488e5020a17b47a8485d8bd217b47d642b9810209fc02085310d8e001c42e87df0f2219c4337827304ea047408d829105c2013490282b8926717b487f492f8bd2430a490c0810a7a45fc489c4ab15c123de01e8b110872204c8f04895a28e244c1c148358bda431a310c5f321890e7603b91ec815f12ac1cf4043808602bc03a807f1c25010e41a802300860e74082862100823c7a310c5ed0bd2010c0578761100238c482088f72089010e011839d0c42010c01b8041020a3c44780886d1ae918862f685e9073a02bc3b080070eba20043bb87df118e09fc3108894918f3e9473688c721fd2466110809c91f709fc13a48f7880e4972475c221043123962f685e921d923462f690e48efb1df404e439d873a1e12466c5f32085231e0c18221080e0272460c4ad117f0e7c45cc7610abd22c620391ec915f01cc3b048a380e61faa436c2dd11210e8e36382dd10d90e7e1d1839f12e5221e00f80231c090e7605785f31cd60e740108834873b221c1ce85e90bde41da44cc5e91e89225e08f8106910f02bc2f988871cd5222e2f78ec0910f17b441a85f3080e1fac0399105095621c41d191ec906717cc735480380e61d723dec07122e5033e256855e815f17bc06780af2021033e05780cf00063dd400d82dd1b6222443de46d182fe1eb43ef40cf815e17b4067810520f63dd4796827f00fe0b7402086768a5701fc16e8676819f02bc419906e815f008c05780cf020a1b442f685d91ece) (ReplayFast.packedGroup 6 0x164e5c087d10fbe2cb20d6c68d035a1a222c3c7b7251208241f381fb03c2097419a89d1027504ce0998fa3020a04cc7a385870266410c01180490b26004c303910722120b842fc92031fee1f7c03f8891170237822c9c0130092002c32f84ed0bc60eac1d686910b2518ee2fc8f5c8b0f04cc7d185870266410a2c3c1330b0e18ea361c49b0bc518ee0828f468b0f04cc2c391070c7612c4862463ba18a44241fe80810a820b841ec88572405161e2b390c48267008c31d81330f4a20dc02480130cbe13b42f183ab075a0ebc22683e90b0e3a62099c63b004604cc42a80130092041432f84ed0bc60eac1d683af089a0fa424f84a90702200475a896b1e3d04ce31d86c3002601243038105139217d44b6849d0be204ca4b6c0490026178c30385f50be204cc1f48abc8267008c007837522163fec170807f02662244776844d07520fbc4b0c47912951b0e009804900461b0a3cfc00b069518ee3cf8f8d07fa18ea4abc5f51df523de2fa85f11ebd18ee31d84ed106f17c47d3463b804618ea3cfc79f106e159c42ac5f1208d20de815879f8046041430280490016003c1ba879f07fa02048e185670be220dc7a5803310a921660bf812b04ed1e7e42c879e91a32744028485990b22342472c5f11fcd23462f890c890b313b41d583af00461814024800b001e0dd44c287e700fe0b7444881ff17c2371a42ac7e70412379241bcf4b007e3fea40ac6bd0d7225841d6475b8a820b840cb875a8fef0ccc39d472980661ca23f3c1e103be1ec40fd81f913a209741178335151a08923ecc43b23c11e8e3478687059611aa071c0e3135e0d1a3a1c8d10332038c1a385a524f1164e2ef85928d87002c32f84ed0bc60eac1d68691875e0fa424f84a907021fec4008671a246193e3f0834a8c77020c8a4460d87fa02048a4456787fa159a2dcc6ff0b71181e30089568b7309e4347459387560eb41d7844d07d23ae42c3c49f12d212a42dc456b8876284a2b3c0230102452427b84ed020d034603f9119007e1d7a024c043009203447c044678076271a0adceff020a3dfa068c0490086407c02480d10086119c082815b140a12cc13f90a100fe0b742c3818682b7041401180490086145413f84b302b6428484a82dd0bb2003c13a91530ace1f7a28ac5ed2159131629e808107fa1d0a233c04901a2010c79c43a18be23692071c34711a2038c0cc42bb80762152024c2bb00921a4215dc0491ece0aec0118049074212b41bd8b3b2056271422590430afe17c482388d124f206621d0c04901a222fa15dc04901a2467445f40498a2a0aec4b6885b095a0e8413f866f0d8621343f08bf7050e012423384c51f4d145615d896d10b612b41d0827f0cde21343f0869d17ed13162ed84f70d79119e8ce82ba874301243fb42bb809203443d241d99e0a04147cd415f85ba14f45ae84cf075a10cc42c9273147101260ec808101a2010c01182dd074212cc13f82750fbe1f643ca87ff009220dc08d8383070219bc15e851502be0fe415d43a188ce03441d088e488cf076401184ad0b25102621989ec82b709fc259802301020ff40ad92190e8620040b887e68743076406888f706f712b41bd41d983b2034403f82dd0ad6061e01184b304fe09d43ef87d90f2a1ffc0248837228e046c08e8381070619bc0c3851508ce0af40af8409102a1e8a0ecc3a1138a18141ba80230ce2121431d884d12da131422287970ec61f8442d85ed0c9e286c0ec8eeb00f60b7410d8277046208e414381fd20090766256802304fe493c13a811d02e22a8440e912f0706183430381d89437008c42689c503ca21742ad467180460b7433880d111ed19c6259827f0ce126be4d78198906b1d7c8b143a180460e8442687e1102e20d21d0c0d1074212cc13f82dd0ce309d43ef87d90fb61ffc41b9123070619c430683b090f70b7443d49c98be23d2a468c2a309ee23440c549af854613dc0c5844b24f223460fd806302a121b67a585f11e8d217601d8b10909b008c2568970905f0a34607474f860a0a121b4c1e50afd06fe03f82dd024f0a3490a40d181a2008c093803f06d20a342f68043037e1d7403f8f80837f1f7c0df8bf71f0d0da609380d10086269a068c023024e00fc2f480d106d20a343a7875d00f601fc50d89c51d351d3e3ef8bf7241221721b4c69101a3008c093803f01a20a341b4875d00fe262a1b4c7df17ee1fdc0dfc7df24110346093803f004606fc068807b00fe3d944e28e9081a324cc1b488d1024e00fc011875522f21d743e88761100206fc005800f09660e0c1c083f7080e0ebc1d48433109a08cc591882f01a208743a78e0c909b0ebc1d489331dbe113485f482f84661e021b4c127007e008c0df85ed208a008c3b08801096621344d741bf81061b9a0acc3ab04ae1af2093c0430bd217b41b481271fae06fc7e9412786d217a47fa83690bda008c0ac80830dce3fe40938fbe86d317b42f4815900860da44179021216a21b47c1482f86d217b402190ad037f008c0ac8083023e010c2598aeb144600e4019812708663d8c7578d9b037e272471543698bda17a41b490ff105e0da42f481591f4221b613f85e901060b7444882750fbe2e046ef482f86d21a462f4904086d3008c0ac8083112e0ff48a484ed06d211b682385f120850da60ac8083004628bc37381270fee)) (q (ReplayFast.packedGroup 6 0x45b49014a35802628d241fc07f107d28d62fe91c89467467c8ab4a318e261a3a509c5f9142528be0cb823b13b928b622583ac944700ec31b49eb8bf227aa50dc5f11f45284e2fa910c93db023c88042ed832e0bb24f5c5f5220d274e2f88f5c939b44042f890fc938737942f88de09337076442687630fc20124005899a935f1554025499b869620dc7d149638bea44224aac0751bf1251e03a8e5890f700745b1445d845a108422e485d832e05fa421c75d107d049e01f8126837f00fc0df483f8fbe1f4443d48278f5245044cd47f992c62cea3d2c4ab12e11b761ff91868d3714ec322c76123ba204c5b841d9912e076230fc08305be485230ec6450dc9076601181d8899743ac2fa8fea88bf1bfc31842b9904e136a0ecc61d011e012400989af068e062c21983af08be07642f1865d0cae0ae426586dd07a2270c170883500fe061c77244cba1f209fc259861e85733e7c15c827f09660e0416f87f883b3117c4d783470c3a023c26581d90bfe113487888351dc1076630e89af068e10cc22f84cb03b21e9434d46dd85c201fc36e818721811e960f289850dbb293c4098763128d1a6e2fa90f48997117c04785fd21c1117e4d7818b075e0d1c219861d011e012400987a50bc6197432b845f1386132c36e869b05c214fc3d984ad1542110440f882504f21ea442e9157052e37fa34dc4ad0d3609fc42683810f2e1f843fe811d04ea45440b88aa08dbb12b436e895513651b764e98ef48997270c2658843095a09fc42683810fc21ff413a9151107e2a8436e924e908720d474f44cb940a3a8222fc08f08be132c42182e10a7e12b45508441103e09e413f87a9101a455c52782971cb9210e4f690dd04fe210c42644cb8996286c7c9827f05be05a442644cb9f2a3ed413f884d0106132a22fc4ad139a117c4d98441103e2034527827f219d117e869845f222127367c78a131f5d1e964d783470c3a023c4f587a50bfe11344e684ad144626cc412885d1dcd288e2fa910e939b3ebc41a8e9a8f4b18744d789eb068e10cc4e684ad13da1e9417089b3103e448c88c90c4939b10cc51189cd0a76020c8b48aa0944717d47d94a1b895a284e29d8ab493d70d1c219808f0092004c49585fd13d6023c4f685f5219927e6009865d2321276e4fc845e935f254430e483580760b7c03d883492a317d47a349478fc2020c16f876104ee07a60f4821a8c3b023c024801312a226bc4ed8347031610cc1d78a13128e3fac7f982e114362adc30e8fee9437002c2ff8fdd149e203c40991410ec60d2a4a3c347011e01240098a1b128e178c32b84ad1ffa0b8429f89b30882207c13c827f0f5240048ab82971c491ece29f87b2928f11342ff83e92006251c75480a1048e0b7411c853f1539286e21989ed1fbd284e4d78f5893b726bc788445f8956255448942e986a6172c1ad82e908bd271603e8abe935f1d0c08349998bae078a4b6c4ad12da258e29d843322dd25460478049002619742f185fd1e8a1d0c7fa49479e9e1d0c7ff48f7889a0d1a472c07f178921fe2f88fc090d721542fa85f921ad21564728fe28d131a24401c5f90bea43ca344c6891fd91e962fa90d88f3b1d0c3c1c78321c518ee47b863b1f6107662fa81d88eeb0b8490146c9889a0eb2071c0790072065c07187588d3717d488942bb80f60aea348c53f0d1b0b841eac0790072065c4cc87588267258c35c40ef8042200a071c79b0271023e07786910266023c07183d48a6b15dc282c57b05dd0f5642687e10ec60124005834b1f7d038e242810701c625b4226884d0046002c02487e707aa17c42d88de500621e921eac7e10ec60f5403c876100620d2c6d243d586963ae205fc7d10d19023e4ca884d12da1134222800b00921f9c1ea8023011e25a46b0408f8f3a1e5c3ba84ad00460124005800f0066055c3b0811b023209e40c081e103fe1ca402983af011e0eac267887f026a0fdc05f82ef1bf90f56426896d089a008c1ea85f10a6a14146ba453581c63e9a282c9511d110f5674e8637006236221bdc5c70b7e11e42ab83ee81df04cc077885506f6002c02487e707fa18141ba84ad15fe1fec3fe880d22a20f5429a887f099e2c041d5839911e6171428289b10a4e14a42158b4f128e1a6c15e84db10d61b221bdc99502660dec42ac8551f192546018863690ab2154815464f8ec6193a35bc4d90d6e480a3f3c6410b0d03be25689a5095a008c30280490016003c1ba89850fce07fc103820919ca371c426803302ae1dd43cb89690ec2014c08d8ed900ea03bc13c8e5912a208940f148578066486c3ac91232282276a348c13310ae1a442fa89c5135e008c74e8a058076271e31b884c938b17d44d78a050c0201240058023095a17e44e38a13138a3a2a502c5f5135e012400985e3140a12b401184850092002c2fc89c7020e284e0c583af07021fec40087fd22461f848a889b306964152502c65d0bf2271a4e9c85d1099271e77b89c580761e924d7c44d12db008c2568b3a90af04cc42b84ad134a273242bc857026519c640f86711049215e2fa8855004612b4262902c90ab21343f087630f3f01243cf47a5804612b44e94691926604ca346c7df0695159e2a083d88267159c09990e28acf17d42b38133020e3fa407187828acf1a3409990bf0f4a159c3c1468d8266225a344c5f11fe1) (q (ReplayFast.packedGroup 6 0x2dbe1ad835316c52dae175804a96d3076464b4b6786b60d4c5b342a7810644f41534b67893a2d8e172804a87a7208c40883d296bf09941094b5d84aa095c36c88fe96b715dc2634b55840e07ea393c02f11fe078c1028726969f167427e4b4d84aa1b4a133c8df03fa0cec09d406d8bde00bc107826700d92d2e01788ff0d32078a46fc1fb04be07f238dc71b11be2c8c38f4b498a36445a5a2c26b02052d060e881d50d1d2cfe28c8579027d2a9e19b814f036d1fce3f98f7d154e424a3f9c7f3214e15047bf47f38a7a14ec7c545478fe620b42a34b3b8736110a599c6b70e751da619a8768965b17bc0ef4b2983f20a9250fc265143d099e13381de964712ec57c4b2180ea007c3a94419857e10622dbc23f178116ce2d985b690bb01e442e4b1396262c8429e853f20d92c8683a854120c52c4e7bd8f730a763dc20a4c1490b4a49e40fe4b119682116a47fc02f11fd2c3625984ad1fdd2c1e2e2850095f3196c2524af5866a098c09d4ae182ae006c08d4ab589ca05ac0a54aa98c5a18a4526c315141f15e438e49fb8cb612f4251499f8ade14642ca813e92eb0b842dc4883910646d2495c07707fe0f6244acaf123a60fd2441c3970de212923dad1b5072614643da4853882a0e4a413d179155107c611982bb03e208740ff81dc8fc7198450747db803e22523b2c02b15c10dee239837a8e5327ec382460786e2181a35bc37112551a5600d87288a171804285431b86be0c6a181c303160514ce2fd8ab481ef118c07b419f8bd6067a17dc5ff05f51366014876485eb196c17a419d8bf23952026c0230099016e26c8371019e013400180170042007400a808705ba0672026c4d905ba01fc02d86c70fa2135c02091dd0ea61e643ef888300991366440805a833b22446a5413186de449a095c2331599016e011805b0a6604c40af812b033a432476c807f09b11a4632c8694833b1a4409590c905ba1adc25590c70cb2067434ac5fd0bca19b2348c7e3025704ac09687db033b430c256836f019e1a544b88407160e39640198a911b8d04b632e836f147904ae09880a1090a067408f90cb00fe0b7429f869102563b645008add0372267c50387df025a1d723f1d0c9149a432a3edc7e31db104c609889848e1b16f42aa464d860e0b922c3c7130de514ce299813185ba04c2299c05b212904c629e8081026214cc3aa88270eb104c629e80810b0e05fc3d487db103e09dc09888528b0f04b4386405b80b6161c3f18375090a033c08f85b106e2061c044844d0d9218042ff83a90a360dec27e83cf0b761654548843107dd06fe300886e80b706fc2c387e306ea1214067811f00b601fc16e884d0fc21d8413b8033050e028c6b0405b8776061c044844d0d92280456e86010752138c0dc837b079e016c178458780fe2bd42c3875522463b3416e8a092155161e0df8371019e121401c80331806356c4ba80270b0e021c2f485ed1bee3b3c32684070d292bd603f80cf0776009c0158dbf1c9e12b48b88157030604663c9811892eb00cc00a80271ab506fe4ba81bf155f3fec2f88ff692eb25d40df8aaf0bb2061c2ad807f05ba00e42f687550eb2448c8a0821b04ea08e413f9004955f06fc4ba83711256033c242837515ea0dc4495808906e2113436480150752138c0138aae95eb156c3488ffc8fc725ac426412b8a7e1f8c09591dc955f0dec1e744d980721362556c5f321ad29ae16e82750fb6448c1d8493384620a1c4994a358bea4452499c081244120be01f882e90e3009c0f04695870621c434a88008abf01cc42c88ae87770dc4531439f889a0ea20c3c0890775033e0c3855f1266033c2568023073e17cc5568760926729ac0c38f808d031c4c8cd455f830e157c57c84c48abf2abc0c38af4898b17dc2f98fb0830f157c0c3443f8016003c340418794d6407c5358023095a10fc0c384c50abe42520c3c43f155e061c2fe8b0d2185061e21f8933155e29ac0248013232e01fc16e8b0d030e2c442fb8a34962321bc84d4b0d8092002c29e867115411e7e2fb8e6e887f12b40118aaf0c0210fc3ef87d10f3d2c26411883e95ff17c48574af9955e0124009892a95eb29ac024801312562b52579cfd50be23f6221fc00f087d2bb632b90bc95cf448c8a08b2c95cb070c0e2811895c307840f1820704492b76150824103f918ce29d86328e8317dc2f990528e7f1cfc3a086e0955f2b7455787ea95bb29ac5578f808c6718cc90c4ad59f1217c47c24abf8fce379a2afc4ad0046157a557c023155e12b42afcabf0abd2b262f99008955f2abc53590b0958317d485d4aaf955e14fc5604a4589aa2912560c023095a2a844128abf873e2c1a457c021115d16e68a0887504ea16e43714abda25a2ad47ec476b80fe1daa55ac5f50bf242e2557c53f154220943f0881f224629ac024800b0696407a556c0831f212a9e29f909e94d712145354a9d8bea3f0a547ce350be238e23fcc1d9151d1c5638a86f68d4f12ac3fc46818d02106c11686a7052d2a4e1358100951f023c8204a6b83b2041c2bf874308d929a624083ce94cf00e4529c07d0eb9266e01a8dd483b3266c0ec87828f3701e4170812689b31364148875923ba1e6c8a0813902ee480a526c29109b21f8a40dc23911c904ae095881a946b434451a90da948308e403d8a84947f0b7c01c807b1473) (ReplayFast.packedGroup 6 0x2d82023c35b06c20a142e585d1098e073c0e481cb039a16cc25684af197e336c26c8bb50036182448388b712ba011c581861502ee05d433b46158b86072c2e58993148e15541ee923b23b918262e181cf0392072c2e581cd021a060c48b8be902de1e3c2aa89348b6707240e5899113de05bc0b691528aa72cdc300849a85d3170c17443fb839207340a5814d054613dc51243cb8d6e246a156c5c30b9626ba0eacc05159e30320c2c3ff1241032e67889211961030e0e781c9018606140ea80991186032c46941d5839e07240e588b5019622ca0c2c1c903960254063809312b1030e0618093126d030e0e781cb11ae026445d40a586ca0d4c2e185d50b66114c3048249055a190406180a50aad030e2ea83650ca617441e6836d132e227c44d88a1018618fc60840a5855a19040c285b30b861754229860906ca0d4c12481f903aa154c05281d3033228ec10e835b147a005411787a707ee27946048d1307f626ec00d8ba6814b17442ea83cd06ca0d4c12480110bc628f405281c716de265c37780c307962ffa304c185039e07241ad836501ce1a0c0428557033608ba2d9c35b06a60b9402585c30baa061424d84ed075a1164219852d19ca291c1ed88130ec6154c10e81cf0392155c4fb800f0c11154e32f865d0aa512462768b6c830b155c24d866106e606141ad836511c2126c3308373055a061410e8361039e07240e5835b06ca0d4c0e68b7901ca039c172876f13ee08c4219804b147a1854154800b0932125411786ed03f602cc5a081d107ee12442d98aab192609fc67848e1810a23824fbc35b06ca0dbc91a88e08bc3055c5d344558b86175422a81c90d1a178457b8123144127965b98c2885f32fcc09b8b96830b0ab41ad836505f2155c4f28185093604143308015005623824e2cba51806271466c49e5855a27861b0836506a60aa43884491955630a217cc2ad06c20d4c53a82f9055207f217cc49b055a29d400486410ba2170c2ea876f08aa0f3424885ed23fe0be2248c5d10c8217543b783cd05f217bc00491b5039a0724007849102990be62e885d5079a265c17c4491802217442e584cd0922071c05285e293b31dcc3a949b9851a0a4c653499796d632ca346c99719961a3466c4997887210f46764619946e2fe2052c35b06ca029430c822e855b0ab452f496594c2300a49bc1c90396262406289649237041424d42ad86c20d4c24d876f054a0d6c17282ad043a072c0e68c7f1942317461883b105ba0a343e78937132e45044ec48ef8cc228f2359ca8b11b6031c4ee45538b860d6c2e5835305ce154c02542ad855a0d941a9824506de170c0e781c906b6172c172804b0ab215543308a3d045e1acc04280e48d6717d45fc42ad86ca0d4c12285c30baa02f422c82ad15321aca470ca3d045d18561ad8365144e178c11785ef15190ab62e185d5017a11641b785d111c20ab49238615144e155c33084fd075923862e185d5017a11641b28353048a1dbc359cb710d6617d441ecc7118ea14f461f449b8b860d6c2e5835309350ab61a985c30e7608e42ea80bd08b20d94122836103920734156883d125a278c5458123186e30841478c24907b0d841a982ad039e072421d883d19ea26e454a48dd832e21260e4891b13ed1e9e0e781cb001e2a0a359c1cf03922384359468d886e10ec60146559092085a2abc5c30b96156446e449b85ca26ba0c2c5d10b8607240e6836f00260dcc0a5814d054613e204ec37506b617542e58353015a10b404e83dd16c5027604e835b06ca02b411786190b9617541ba842d043a0fdc1b081cf03920d4c0c2800f019e0fd4073849b0aa22ea46038b5317b5126e523852d0b86172c2ab81050046126c5cb8bf518362fcc31ecd150ed5126e1268b5317762e6c5cc868d173d09365e78bc3178e0b741ea4185893600240e98185039e0724073836506a609320c2c1cf0392126c00480e7013a17541ba85d1079e0ea45b581848937172c2ea8375015a10b41b8835b06a600541f28b62830b0d4c0c282f99812030e0e781c90f4d027604e80ad06b60d9411780270c32172c2ea8375085a17440e781cd00ce0f2406180cf158a2da2061c37106b60d4c00a83e500962994175409d815a172c2ea8375085a190406183f70139030e0e781c906ca0d4c0378a7d14e502762e885cb06ea13340118641043a07242ea835305f20ebc1bf91730ff61de41e482b5030a126c259809d17962fe404d80c10186279204ec2b500762efc04e818317e9126e641803b18290be601381cf039a019a056c2f9014a0dd41168a8d13c218f4056821d0caa126a46ec04b06b60d4c175449b8936008c00a80cf18ea0aec60348c980fe01ec5fa449b839e07241b2835314f90be60528375045a2a34056849b07760be45b7449b94ea126a32ac01500922d9c2f1449b8c8202941ba822d151a278431e80ad0ba2237447981f9002a0754067808f0cda126c68043cb91922dac1b285d50caa0dd42e883cb11de302421e8cd096d72eac1d98cd093c30d6c1a983e30c022daa46ec641119217cc66848c98baa170c22d83750ba20f2c0e781c919b22ec460883b30f4f27843d388dd019623223d3c1cf03921e9a5bcc5c3039e07242ea845301cd2dde29682d300952dce61883fb17e519ce01b86729423170c2e58b6f14222dc62e185cb0aa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f2c1ff8121044231ec2fe85e911691dae0e781cb012e029405b87bb006600142ea83650c822e4c1ff81210442194c5d785fd11a91c6e0198039172d1bfe2a0913e8dc715041ea463d811229c22b4c1cf03921d84542881304620f6c21980ea89ab0ad452d41218f7607240e682191252275c09087d088bf060c17342e98f7600fc0208c6e85cf00e40cb9258840730fc1718c88824304843ae40ef904e1d52056c2b517f9025e2e8836106b6172c1a982e7012e03bc14284cd015a080c0e581cd116e0ba46308183134615a448442e9916e0ba2101c1cb197e312413f88b70306263a056c55706f2155c04b85d10b9613341ad8361050a03bc1a982e708be0224056820317d1117e2ab835b06a60b9c025852d0046123c126c047049a2efa101c4d517dd03be1ad835305ce012c29687bb039e07246468cab0aae310c22f82e300420f545fe8089056a324402080ef0fa2080c89244d585be0ba6259827f15b5025e04b82e8824749cc8d640978f4e0d6c1a982e70aae025c22f88b702462f1c624848f810e02b2091c12306f32f440438a788247073c0e5812317de021c50a80b282471eec1b9804b039e072c091821d016e0de48928231091e1f7c8d68287051a07f45e5448f8a5a1eec0e781c90f5a21745df808901c90de63dd804b148e14b43e887cf0f5a450442e8859177e1d74044918082471eec0258a470a5a07343b58ad30fa21f3c3d6914102fe2164091812f0eba24f44a08379091e24fa22fc55706b60d4c173804b148e1eec0e781cb191a32ac5e78c43010e02dc2a9821d0c7a2e7a04bc5570f4e0d6c1a982e70096291c29687bb012e32346558c4300420b8c1ea8bfd056a135464840978f76155c32d804b148e14b41ad88b7012e3124633802108be1bfc38d86e30bca17fc43b866d0d8e312a22fc08d06b617541b2845f045e17b42ff86530c51117e4628c590bca17fc3184097916e155c0258a470a5a1eec2f688c9198e232c04b88c30dc617fc22f409790ee21e43d687630fc205f410c8859012e1d72465c21d0ed61f443d691569193155c45b88c90bfe2b12464c04b0a5a1eec01083d5011a291c1ad8365045e231460682b519ae135602084d4918b101c1108a5491871eec0258a470392073465b822115a6275409189268f4f17b4007855706b60d4c173804b09321e9c32d83730f760d942f185ff07d208bc53883ad049222140618bff17fa300c5fa8c0d004222ee11083a2910b1eec5e78bc717ca2efc5ea82dd110922de16e82df18cd22d6329862c913718e43074553804a226c2a948a1839e072c05280b70baa172c1b283530bfa09242158085114122ce008800d0d9522a62fe836d2305228601686ca913f02544be489b813a1b2a056c02b0159219601681cb039e1e3c2f780a503c5217e1d7818e907b073c0e5878f093516be32e86bc847726e441e83cb047631721c4c5d10016128c1c485ae907b073c0e489b911ba065c1e580c911891eee023836106b60d941a98c2c8edf01dc42f47078b86172c1b883730aa91ace00f84d48d0701cc640461b87ee071a30ac9d900ad18260468a14808f011c64d4553839e072c01280b289f310ec29144d58eb21eac8ab448d80321d721fdc0190ec10f2e0e781c90d65031629691dc8187073c0e481cb0186232c0628a4b0122261a062c0c50192285a1c5c5f50bf234aa1aac5e70c6102b60e781cb0d9602b405942ad87ee45ca060c35b06a615445b140478182011c3b78cd08183011c08281c9039a053427880c084e7029405b41bfa2da2fda0bac41310c9042e1c584a4818317cc2fb8d2a808f0304023817514da042c17440c182ea011c0608043018f0ba435b849a818303040ba80c7008e0ba453b810b83920734151810b029505d61ad835316c6011c1cc81cd039217442e184f902a205d414387bb018e0d6c1b082850b9617442638399039e072c2ea8353039a0b940df83c900ce265c1398b0b133a045c56c427386aa033c16e8c48837f170c2e585550a5a073c0e5878f055a0d540df88250fc209cc16e827f18c10d5616e8c50855b0d841ad836506a609dc3ef87ad104606fc628915717b506fe246848b09aa12bc69940c7818e0ba40238399037e05d42f682e90d6e07240e682e9037e052c15185c30b96155402582d3039a07240a684cf02960a1c02383fb0bf620f48a641bf808e042c0df80cf19f906fe2fb8cc28217010c1e5404799fa011c08580cf05d2154c65941758ba2170c0e481cd2465042e08585d10b8607240e6814b029a13e41518a568217042c023410f85ba0884569410b86de0ba408581bf0559042e1ad835305c9031e2a982e8818307240e6814b0e0e0532023c35b06c20a142e585d1098e33f40e781c9039607340238c4b18c209fc257899111ce24c44f7810906b60d4c24d82e5056a012c4648bf50a5a03041aa40478b9617442638cfd03920d6c1a981cd008e09fc66d80c70216045c48e816d05ca24fa063c27f0b96174426381cb06b60d4c0e680c7121e043c0ba85b38a5a2d8a0bac1cb0392259c0e788bd0b86172c4df848b148e155441282b50ec2030460a40c786b60d8414285cb0ba2131c2e181cf0392072c1b281cd095a044465f88a9120a2c0c0c788ff249a05d4488855507ba0ad448680c7182905d60e681cb039224141ad81770c36) (ReplayFast.packedGroup 6 0x2f2c5ce86670406055c4844053882617fc314404b800a17bc063804b008e0d841a98053054a297c32f85c306a613b436080c10e71012e24d804706c20d4c02982a5000a0d6c32f82e50aae012c04e80cb072e0fdc08584ed0d82030c3778b3682170d6c1a982e5009614b4515809105d21d84409810b0bf60f64638410ba26e332a065c35b06a60b94025865f008e0d8402982a5000a12f412c80c38ba20d8436a86bc813b0d6c1a982e50096014c002836d0b8617542e583650012002c0168029048a182c22c80c323960eb404e40c382f20d6c1a982e5009614b4515809109da22143aa87a90186048462640c3812229744e2409d808e001404882e9148e1d743ef836106a60a943dd84bd04b202745fc8bfd111e305202dc00b0215014e002836d018e197c2f180910f76073c0e5835b06ca0d4c172804b00a61e3c2ff83e307d208bc31e8a99049222140618bf51806303445d8bfc80a70d6c1a982e50096291c296800506da031c32f85e3008e02443dd85c306c207242ea81cd014a155c32080cb005a016c36588a1010a0fdc0fe8b2908b205e40ff87610ea6204c3b983d9180a2e9c2f0882b00a5032e002836d0aae031c32f85e30bfa0d6c1a982e50096175456f80cb024a002409a84ed075627ec1c441358baa0d6c1a982e500962b7c052852d0122170c1b2845316f2092412680c303aa2fd416e8bfc824b00141b680c706b60d4c172804b0cbe178c2ab85fd0baa2b7c37785d106c20e5c8f182590daa46ba065c00b092a0e5a04ec68d0b86175422c87bb039a212422a812f024a24e2048c091000a005c0e581cf0f1e073405286cb010a027400d8b9709b219044b2409d8122005c00281cb039e1e3c05286cb010a170c2ea836506a6032c04e824308b2042204ec091002e00140e581cf0f1e02943658085001e02740658135008e278209ac005039e072c3c78a110aae21942f7836d0b860d841ad85d506ca0d4c22c82490212465c0fe8b6f050a1bb425e89fb0d621a1a084c7bb039231c461f8c7f0876065c11c89e28197001404e8091039e072c00b878f014a1b2c04285ef03be170c2ea836506a607340f282430716116411980cb0d1a24b40848988819700141b0836509da49341d5409d800a20f4048c01f17bd001662a8091000a027420d82f9056a09cc6598bdf1812008406540ad8f0249cc071409d98aa32cc04885cb0baa001421880870aa6027401182f9056a05e413983f722e61d4c3cc91ed0d96002c05683af01220ad465987bb02ae04d40cb83790a2104d61d787bb245604d21bcc4a901220ad40028a1915f20f741d440ad800a0fdc1398091196602742ea85cb0862021c2a9802305f20ad40bc91ed09521d4c3cc86cb00161eec5cb8921095a065c0568bb51752043432d8135099e128a17cc091000a32cc04e85d50b960de4218808705f10de66688c5504e60244002841b19660de40108a7a86f31eec020800519660fdc8b98cb30eba1f7c3aa87a9000a0fdc5b591ed09520de42568cfc86f317542e883c906f2024400287bb008e170c21585010cbe129429683e507ba15445388d1f18120b8c42e442b8f76128c3828c9b0cbe347c3ba8d1a86f3073c0e6800b00cd09ce62a8cb300de09cc002809d05f31824365427380e62f7a0bcc71b0f7502462ea85cb000a10b46598a11013a22cc2158a3d0aad0016002809106f200141398bff189201e40bc4273800a13540484179803e032e0c180ac8123029404840ad8f7600e43ac87ab01950246048800500b62f446468cb1039e07240e5835b06a602b462482e505ba1db432340ad800a02b2068c37311dd02b61108cb70bd201dc646835b06a6312417282dd017e012c3d688110a5a0f6404bc09902f90246002805b17a232c40528005191a025c3dd8361039e0d6c0e680271742055c0488403196e1a0465f828504fe249404a88aa80b7073c0e58272800b008c3dd835b06a605e4002807118aa0b94025852d08bd00160bc8097000a1eec1b0835b06ca0d4c02d8bf501120ad4268807505a2312c296925309ae15a202dc179012e00143dd805b0012003c04480ad091e301a056c0730c02011c2e181cf0baa0d941a981cd0aa21c1402583ed099e0b4c056824908b607f41d2828700ce0be2056c7bb17f20344608405b812e0014168805b180e0ad450e405b800a1eec02d80ad000a1eec02d85b309ae32422d9c005012e18041f9852d02f201cc3dd856923ba00cc1748641174915a602091dc891f016c5fe417997be123c002409183960734048890a800b001462a4091839e073449480911159048603987bb180a060c065c19702f22ddc1734005800a048404b80a501961a0405281cb0ad233a40c18407044225ea065c0a5024200142b485d10b96133403981cf039633c406581830966227c45e4569915e204c1ad83530b6624aa090c0050f76073c0e58121014a02dc5eb85690e0e2efa2b4ca2b17ae0d6c1a985688d03179434045698b6615a2383c56b17c904860e781cb05ba029405b8bce800b025c2e181cf0396172c05280b702420014169804b0aaa1c1c16e8bce8e0f0b4c0e481cb07fe191c330804b0e0e1eec01982210ed6190451e8bae8ed719843dd803f147a31ea090c7bb006600fc5d3864118e100160e781cb012e029405b87bb007e00142ea83650ed6)) (q (ReplayFast.packedGroup 6 0x104c2f381750a420e5a362c43b24021b1245ac00b0d3e0eaa176c07905d91446276844b0a220eaa459c65f094d22be29f8a33136510fe043802b087e0052456c36f03b20052246c037091922ae0de83968c370ebc30d474581ce1d14074440f801e0024195c5eb081d04be49d812f12450ca62de85c514fd0c7e0c8831f06560ca44ef48a185ba3dd2283c7310a0e1b4a44fc45503b9182e376860a913b11241de83a6912b102c09f488f8cb21794518484980160a8c42445878cb217f42c34885897a2be2223c4450df10426084808904e6111c1b54869860a185c46f88689107022415a4859894e1294359c4e90a6312e409f417d80e61aca089c2e1010215041ed880f10261eac8a0885902fa09d4089853090e702cc59880b490d3274409d41c18bda196c25e8b03031e1a1c29381c08d77003c00580b10d7602e2432c4730902039a29ac5c70a69217e22383f090bb0eac5a783a880b717ac25e865b071e016c8da484b810e10541f94849829e0d9c35e483d8aee04fa415c7610f49209e0fd893303f11f8e2ed81fb03c207e42e181de8fc3090448f47d58f8636fa3ddc207053a07da3dac37124151e9e011801f0036350a3c7c2a9069a0a123c6c023003636ba2b4c3ad0df215a2362c07d0d89166e2cd92788f13065426781528eeb002c3b6c4ed0b2f129c2b7c4a3075a2c042cb856f136204fa193c305064d1dae2cb8471027d1a7e2ce837885831a7c33741cf865a078c0f082c1039d1da62f787e68ecb180459b474989ea112c1d34737847e07da395c07b141119ae011866a8d2b00bc2f7889d03be09e40ff8ae10d2a12a442f41218016003c09085c08e53101c3a44727846a4a12392c29d0542089238dc4790799080e1d483ab08e2080a2abcf7d010e3842072c0e50aae03b2383c91f053e0cec0a546f1a48a3e02365c52d243d04d62ed84f1026a0f7a358c6b11e7e13bc84e46b189da13c479b41738bb605cc253463f875a2c040bc45e18aa21292237c58d0bc1118e13682c102751186230846e8887146c8e240f788c618fc07b884b0885116e2e6851d0756116a34cc34d06b2092212ed1c704ba0d34124468d87820ea233ec59708b1199e2f5865b237d190625c86470c820e9433e8397237e00242ef86668cfb12e43208647074a17642ed84a5001e199e1f987888c8f0e441c7800b0bb61292320c49f0942176c8d2463d87da0fbc2ec8009072d03e64db87d501f10e76010839c8c6309b43dc461d8b3606ea30cc16b027e0b0c2ce81528c17176447a460988f204fa2f0c6a30e5511be2c58b3a81f311bc07c45d58cbe13ac25345d1860a0cbc09d45cb805e07e40fd88ff165a170e19a838a8b830dac2f382f3034605d22d9c4b5027d15a68ad834305ad072e20a81ca8aaf11dc5a2430395e213bc226844b094214dc18145538a760b7c3f6848b103e448c439861d04351446293850b88e604fa283c35f0ca5140e27983ac89af2a9c0dd44d586a20b92268cfb90bea404a24dc7d10f5a05f224ac4ad0f19091612e8244891f18a422fc2690ca5117622e904f05c63da222ec2df05ba3eba12dc25b1c760b7470c425b85c60b7c70640f984b603e222ac35906be0a12028c33500a110ae1d68b010b2e04fa04fc09f00c9031e0a681530a4a031a210c5af083716a435f420d8416083409d44198b3a0e4c2388378881f196c25e800488033d541f2c5f91ef10f763008186800b001425143cb801e03a21e4c5db05b613bc0b94005800a220a1c5c00511a10e26002876886f300143da4365800a1c9a1b0c005167d0d6e0028af486a7001444a4343800a267a193c00508310c860028b4a860700145884267800a099a17fc0050ec90bf6002845c85f7001421042f9800a21a2175c00508010ba600287e285ab001450142cf800a1ca215ac0050a150ace002840e84e700145874259800a0c82126c005068508960028224845300141144243800a1bc211dc0050605080e00282fe83ab001419341cf800a1a620e6c0050b8106f600281bc8397001417e4051800a01420e4c0050565070600281c0834b00140d241a3800a068a0bcc00523a504fe002813e8277001409d4173800a0eb42cb8b010946188c2814135854607ec35e82cf0cfa05ca092c0050826179c431838f00120efc1de82fb05e604fc2b986290c6209a43dc4121889a0daa085c53b0a0d042604482fa81970534063c2c302d5030e1e0870a812317bc4d6404b8bce104c1b580090725001602580050122337c2f98d2a814b00a41dd409d84f22f62048c5f7000a3342023c661093d0016002802f06b60d4c5b1800506da170c2e580a5008e15642aa86610bde178a023c0910b86011c2e8804b0aa213f41d683eb000a0db402381070029024629680050b860d4c0258737056a072c0e7878f008e0d8415481cd09b202443dd8365049207f430c809d046626e446d8a95049a03c439240a586a6011c02583610552073400281cf09b21eec0e585d9014a1e3c15a83e90c020f8c93d839703fa0b5430c823b013902962ec8361000a170c1ad85d50b9615642aa85fd014a030c56f91e3050a2272061c0a506a6011c025836105521eec2e185d50d960214450845903fa030c30c89b904660f2a061c1cf03920d941a9824501d604245fc40c18f5605f204ec35306b60bac3dd81cb039a) (ReplayFast.packedGroup 6 0xd4492b4507827e141c38a488f882222521f8c40d0bfe223c1f88445082d23d6276810c91df16542ce83ec90bf022442f48ed8c8204fa473c3bd077e04fc16a84f50362039c0a64011897a0042458c8131161238e00d8d588e4b1c9478648e18042007469d47878bda161a2a6c02104421532356c021080e23822a6c4070f0e0dfa1d8c221076105be50689ab02de2caa20bc54d0d59103620b840d027d20ee41d82e305be3d8219fc2df067d1df6110877c892b125483884af210505b61eb816d11c5238655d81a691bb17e47aa48b99d5a08cc7dc47c9806247623bdc3a9075a13d430446498086002c007813b0c920bfa07cc7d10f921dec420809b01f2183a179c205040e04ea0bac205040e17b417f828302750426044841302ea0bcc1cb8aef0212131a057c0af11710bee2e685bf05f5236e07083e10115235e8da8b5b0725024e049825a8a6f14dc290813e91ab38842fc85f51ced067646a85fb0339235671385f71c39029e25580a7162905ce02181728e6f18fc35c4377869e06ea147c0430bba0dda130c28f05ba04aa035c00900d6019406a826111d9082e105873691a3010c46848d39cde17c473548d189da05ca012c0250f69232603a876091871d543b0880d11632004688432f865e1a6417245d1858e1742055c0ab128922962f691fc912717a485447178e2e18aa2b4c2390e560bb43e545058806060c00f891884b3010c005800f082a456c2d3825910321d9c4d883bd089a112c282813e84b3010c12c83e90ad1223e57883f3082e04fa446c043001e456c2d38ab90a6e1484227813e89c312dc270849e8a07214c021800b001e0ea428181bd027e2bbc1f740438bde010a432c3bf09be0eaa431c0830a760f4c3e887df02461b4a3f3c07f00ea3842054c5c50a3e02a41ca47bd8fce00fc3de47e78fce39fc01a8d528fcf00ec01c87e690a70efc4a741b78b9206dc2d283ac8fef25dc74447f1859a23f2214c23908511f9e0188d6a8f7b00e40198d548f1f0f045284775884a0e420b4c68505c205a23b5c3a90b3a19cc22c4429807210a217dc2fb0c5d1da684685f121211c962fa8f308e271c940fd470d8be23b1237ac74500c229a224dcb7523590126146849a8087012402188a1202104a601c807b0c6e1d6460788250f2604a2375d1710f262b82021c04900861a963768fc8808701247ba807f20221bac0218f2d04ea1a943ef8b8124e11bb62fa907880870124021905d20f217d42f88fc90e8641f2375c27f0bda41ea369c08312bd1abe00783ad13ea1d12216c6af085a3a92357c23304723f2a356c549027d0d2620387bc868b2ad40a941c383860d241a28ad68d3f0a8c0a9459185be1c042c8468180520abc1e086730d3e0ea2339c1a10df1154e31f86c08607020c2a942e7820a0c0a158c07905cd013e158804e8cd301ec4dd426f804209ba22dc52708b50afe15f878e8ccf007433943658bde0d92247c48f17b1196601488c28acf02042b343218bde0c82213c5ef084d10fe1b8843e86530ca427f4655897a199a326c0290ed1178633085e088df01ec89c4325864a11ba092c5ff0249014e2f380528bcb11cc5a445a7805a214a2c3c0270fcd147632f877489ff15c43b543c9820a0f22213c253084e08b407d82970c62466424744fb8902018454944d5929207e2247c091005e218c0e386eb0c6218ba137c075116107062a786ed0381039e005800f01da039c247826f24e9126e1488fcc891f003c43292768907057c839447b80fe0b7424d912488c70b74542442d846a3b0a1adc51b090204fa19fc28d02550cce04186548663138c09f42cb895e12cc80742b9854a1af214cc359239909be23e839284d33c9c2fc8f0a825701ec095426385721fc2008c5e50cb200448c8410d8b3e1fda009cebd019e3b5a008c88f00220c3432c85e50e261a1c1b88373021a004c267826306a21932131c2cb0cb204ec19383330b0e1b0436985c50e1904362fe86fb0dea16642aa85c70ae2123a009c01100260cc432640138cb21c4c44785e50d0e0044006830d0bfa08b40e88263031a18a413483270026120c1b34013802619642f287130d0e052c27d88a5112604344464263859608b41b9836d06e2098c2c383330451098e2b885550b7e10b2008c6590bca1c4c34385fd0d0218ac23d8a6506e20dcc1ad84630b4e0cfc00886fb167a04fc366890280230d6c3408a6506e20dcc231833f0b4e17f42f287130c560a6432c86870022223c16583050276098c13780e90375118e2c3857123190d6e32c85e50e261a1c34085fd0c5611ec532836f06e61474009888f0596135427f835b0df61bd42cc83390cd10d6e182832d06b6118c59444d588f617f4389865902a61ab426a86f48d5b0ce435788c90e75147628e85070b0e1ab448045078ae2165409f44ff8cb21794389868714ca141c27dc37306de13fc28e84fb0d5a161a283c50714ca0dcc1b8868111a215c42aa48d18d0217f42f287130c5611ec4478ae909ab0c1426a45078d0217f42f287130c5611ec32c8687111e0b2c2de85070d821b4a283c5bd0a0d135626a8652919317f438986591192166437a88cb860a462a464c5bd0b0e1cc494042f784420bda462c4ed074d16462c8827491870f1c0c7852500cd22f6150829d027522ee0128130916f18042a883ec82eb))) (q (q (ReplayFast.packedGroup 6 0x3efc7fd86e300721ef2371c07d14a61d843ef88130dc63f2401788a51e220a445fb8ff90fb2478a371c07d0cc20dbc4bd8a3d1fe91ad67df86e3007200c435a48b78bde0e5235acf111b2a07d40618fc90ade1c2c8eb83af08661ad41fb83fd07fe3fd4710829701f60b1c4e582848d6b1ad41bf409d8fbe1f4416f821904ea087404e47d987ee1f647fb46e380fa1d844098f591ffa293c170843323ae1b8a3dcc82909da00e43dc83490c1a174478948a5820a030c06347bd90523c423dcc0390f7a0abc78646e18cbe15bc73f84ed075a265421981128d431a843704439880a10e2323cfff0ad63aa2289c5ef0c8d142e25a850a894f12d425343b98a260ee20c2c07703091bee1ba86fa8303197c45b416d830205b239bc4ed0e6d168e2d1891a8c17104c493450580e61412073c04301cd0b9e17391d688cf008423341098bce042225bc4b70c151ace01188e28ca312d4359457d8f721942054c5cd015108062be820088b716f422d46558bd624f21aac41306a918f61b986548823104431e461986e622922e8c04313f1097e12f85d082cb18640b246c580fa1b121cec3ff0739118e03f8462931341f44c3c5f120f125f6019897b811e230a386c70d1d8525de31884d492cf484c6d949659e8e04dc6f0495f949e2d44407849b8462450424d46e39e223a9c3718ffc8df317c46bc80311d1911262248d57007235b2224c03100663a02138c4490df107a604082dd03d209c24aece31152236824acd01d020a3c62379c6f32025253e2fd89a68df70b2c256903a8de717c480b410d8de6043437d49498ec2204c1ff91ef12551d3e2fd90948c3b01f40388e3e8a9f00d46af44a38bea17ec83042db86da1d3a063c66105b613bc2a784a309ae031c58d834f0c3925162fa8de0928317e47a5493f8bea3c8a264c78b09520e5c1fac3f709910d4e32e88a8834b19842a88601001e002c02182d107ea0d4c208849f034a46d245ac5fb2141221644180430c0d068e01681a30b4d1c9e11087268a63010c45a429980ea37ca080c2ef053204021a9c661081615dc20985510a62003c1a945318aa222143828531111b167c551485f882a217c44648f58e0a1aac27484df081922de2758613093d1aae2f087050cc2154430086ab09d222dc2bc86fb11ea1bca49ec4bd227523f617a886509da2a6458084c3130605e20a4c86523ae030c0a489328a1b010c28646458066191241ec6030cd920a6330856e8e6314ec8b346e985be1b36041861f24e62a12343c7eb1f0104d6278813488ef11dc22c42238bd6088a320c36d0cae17ac2f191af0e621ba4139868689c3197c2e285bd0ab21382305c65f09c21b34305438585ea13b432f886507562c041d684c303920e1432089248b3316642614821810620848ea4419811e0d22057c4ab015d0e5601482af078210641d442f5872a0bd22c2c60f01ef161407b41f589de07d22a5c54b075515be27782db020a15ba3b6c76d1f611fbe04188c28edb17d47af46ef82961fbc0a742038406071a35cc031138d162e45e813b0c9607f227fc02907820eac33984f306f104d632f8373020a0f7c151813511661b042f185990dde49fa17ac90f05ea219427f83ac872b13b427484df0bd612f41ca88fd027d07d632d81050ade07d22a5c4610751142616a83a688631bbc35c43498cbe1db2106c0210691082e2a58b2280d31f4c105820d0052005409d81f7059201aa033c06900cd0d4e3308431085e12f425a860106a62a8a21ec471107910e62778105094103d607a843d218a10e4855443d887a10ec84a44db85be19da1cdc5090735118626f82d48737162c1cd84611052136a49dc59d027d24e62d18458926f2ac43ac44d789ae053249ad17d23a9130e35c84c30d8124ce277810501950b0e0b5816505862462498c4b90e6d24b6142830f016d21ce2f39199091d0d562ff835488ff129400783ee88eb00b4439404b88ea11fc025438f8bd612f417a81a5071d24a61708274924f179c491492588e605e2491c5ff155124760e38b030c9a14841e6491b86722ccc3a548ed8c4623b2328cac70096194248cc10522bd24362dd85bd098d18f62a486410c7923be2c890ba894f12e420b813f07e623bc00784a68e6f197c39b4623896a0efc44a8623071d23b648c8447121a105c22588ec92330e942ec85df234e12d425c83ab077a28b409f40cb8196054a1c2c65f08e21aac24f8043070a22d22d9c5770b65245e0e480468403080438f831117b1244648882dd05c6409a488cf6305be3e2a186c455061a08ba487c4bd0cb6127a3a7c0290029191e5ec87cd0e9d14c628c8530874b243c27484df111e11141d286b3082e191a487c6f909d2137c44786b3082e18f2486c447082e0fb2485c2651631242677180f11bad241e12c87b5805a1ed238ac089082e0fbc15987148d8700ac3da468d81121d141ad83a88cab010c36140a98052146c28c80a88ae711dc34643958bd6196c3d1857d0ae619521c8c0290782240489d889507220e542ed83008eeb04fc1e687748c1300b42f584bd23c6240c30491b4920b107c0e34775805a12e43ba490389722e1247ec3bd11fa0e3a480c3bd15c623f623886f8916f483408691b6866313cc1984243872e090c8da48958016010c8da450b911e12e445b850b07251c563a2810324ea) (ReplayFast.packedGroup 6 0xf0c157834907562c041d685d10392245c4c189250e6e13342a986790dee462c18483070d7505e600d801f1a81031e02b8113018e05e41d08215914a015c00b83d107820e4425a80670ae622940e6c0ff06be09ac924821482f3031c0898057002e0c8c0bc8057003607346f785f51b2d07362fc8d9482f317bc48188a50cc219541e081cd22761d9c12984b5083e019c32880ab074e2f64289817917b90c8e08980c7114a198423b88a905ea21942f785cb0406240c1028207077a072409f885909d2192431f834d0c2e1c8437b40c780ae008c19180c70226015c00b9017003e38a41f291b28647015c01180570646007c721432380ae008c02b80170226031c1f2832310520d0479943e59052027a191c017023e12dc1558247085a06dc1f283228527405c7b090131f720a4c5174401a36641f2191cec51d2610b41918ea487cb012420043418bf23c42024c049032e27720c0c43b0851031e089866100ae0dbc01186b30c26031c1a08a3d0a1a060400d8db683030b74148856909624202063c105018d044e08984ed0cbe0f441f283ad11a2015c0b284330b0e008c83f84d103023dd21f2c3d10226059432f84ed00ae0f94309850d09220602286c023003635fa1f2c023003636e21a0c023003635ba146c023003636420b2c65f11f9044e08983c9051a05942c3870e82cb044c1e8816506810a3602b811307920f440b283410b0e0f94011828c87cb0f242c380231f910d063508112851b0a347b088b92032496c5a8428d87ca07d6119800300020b7456682871232065492d83408227015c00b81f50da607d408980570036354a089c6230bde0e5431185ef03ea015c1468903040621941de813f09d20eb4219850d0226006c6ab4113822614e2146c1f500ae1b8414680568dc3006c6b346d38e1e12de04f84b68c4707d4311467d91c237d400c8d588c47015c011870c88ef0f0402b801707a20eac1d4886509d211dc03341f583ea015c00b86230da6027c33e46d38c4607d425b867d92823c42311c1f5231e015a107c01b003e34f20fac057002e07d4311820f013e15fa107c62303ea015c00b83d1096e19f436985ef0caa0f041c88767096a019c23e80ff0156083c44f46d38bf21b4680b80211c7119f600f8e1a8c4707d402b801b1b41184e011801b1b3118363068db900423542306c019003a39220fac9eb03e913862708db70042353a270c019003a391a0fac1f50bde0e5402b84e10a73006c6f344e183ea17bc02b84e11206080c43283bd027e13a41d684330eb6143600d8d8489c3015c1d0c28d06ef006c00f8d4e851b006c00f837683eb07d4146409f8b0e0824944850d03f60cd415488d90fe2027a146c05700461da20fac05707420a340fa8ffa851b015c0018291051a274c0fac00303e912de104831b251249ac0fd43a180ae0e8425b80231b6d12de00d80568743015c0018291051a0e846bf802300ad0e8602b801d1ee90dde2f88d4c85870e846d3428d832e0b842a086d083e310cc1d78a9680af0ddc0f882c306de066c330807d00ae00ec2fa90fd12f641e417a862284a307845af81e283e3015c0f882c30cbe15bc4a84165818604142778b0123ae094443289830b4a05940a641f1896e0b0c02b85f5051a0bd483c803b00fa17d432f897b03e243f2146c0570cbe0a3401d807d0bea188c83c428d807601f44bd84e103e317a401d8a530f8201f4146882f04f207c2270c03b14a61f7c14685f5221e09dc1708faa89af078450f81e283e300ec0f844b786d2015a1bbc53900ad0b0e4f5805684a3041427780c310ca135c161837702d5015e1e8836f0c1a015c330825109da0e1446885e303ae12dc2c388f284a3015c27085b081931dbc20181a701920942270c36f0cc228f441484e110da498c883856b1f4d138687e8f450ad63e82232c039168d075e1d68b0108b219f4309804680af18341e8814900ad06062a08a4f05c2203c8a0887508c905262768b01075623442c3814905ea13841e7414989da2c041d58a990cbe13b440a84590cfa2d740c040578b62183402b80390062052478f834b1b41052602b8031007218340eb81488c8f23cc2de845882930f4432383c90b0e05246d846479e5a19346ba41d780ae075c30641f5a512082416f891483af00c401c81d703ea17b42c38d7483af00e401881d71e9a0d2c6f341d786ea00c401c807d03ae191c2f485871aea1a8627781050e1623cc2de85298a52135a0ebc3fd23a21ad46f28d750d42075c38546a18fbe21dc35046b5a51208c436946a19bc60b7c8d687010d41191e7a28ddf06970f242c3405780fa18343b0800710261dc4323834b209240442f785cb072a219410181ff1b420ebc1de805701e238c44818f67027e293c2748b6c8697191c3068a530fbe1f44374907f0bde00bc1a546478c1a11b403e8a530fbe1f4432386e71399191e2f491c307fe1ba4738802b06970d2c7d4460d86de191c37086b509da066c7548e8f070a183475246e18c8e3a8c75586e10d6b1c3c323c6e30cbe15bc35a864700721ee477d46478dc61ad432f856f00fa191c3de82f51e1a3d542b58fca8f7b188c7e4464786de066c32f856f12f63c4c3238f5a8c47197c27686230a5a127c4d884b90c7e130a311c761102613b48b383d908660fdc4628b030c462d7449846e38d6a)) (q (ReplayFast.packedGroup 6 0x161c38a4093802e024c43280790be2048c823407987820e5403c804305b5048e03f802f0bde02fc5c08de48127024c2f8904700fe0b7409188910046442c86486e900663792091c2dd00fe005c1b7909120d6257c44884331b6e0eb41d4803309be29a436686af246a1382086c92b101e204c3d591410abd03361ff91351255024e1b78661147a024c2f889ed20f9024e330836f147a005c91a8597055e024c3d3807f019a17c408690311b4e25f4826410d80fe0b7408688571be2373c6a784b304fe1f6a086c0170cc2165c274820b08c2152c1ad8de50066118c118838d03f9033603f801706de48d404987a70cc228f42f88db720d642147238033015b290c2824093804e4a24104806b002901e600483a9003b035c0334017802e156c00b801d021a0e9404985b0809317d42f88ffa802f00741d28017009201e4056865f0ade255c78240ad80f2012431d40798092005c05680790cbe15bc066893f1e15033632f856f1e2200ec119802308c501e603c80490292007406681050d86048c0958fc320b21b4401d823306c104ae02481230bf221fa091c0cd09de02b40a480a10092091c00b848507320b7409c8ffb046604ac54d828712320a54552858d09ba1fa44448123064904e613085f1003a04143618e2300420f24277836f05ce0eb41d58015017e0ebc1f583a0819b012400b82691e96098478a40ad8092005c0a480ad0cbe15bc39240ad815a1bcc06690911f9a048e0fa8834819b09847e440ad9e1a3ccc1308f168093052404980170092041443640498292024c00b801d10da13bc1e48b0123ae1c2c2c383cf089614a200bc1490092024c4ca811f009213b432f80ad0292024c1238197019a005c1a440e3869e1ce200bc11f09da197c05686930142007400b848506de010c0478815075a178c28882370bfe0fa422e8a07093e2b442bd85790b46064418f854302dd033612380a1085a20ec4ef40ad91d206d419b86c08127197c2768a990756234440a8b010b0e116c1e74049812601243b681490126012405680cd153a414a066c039004603343cd8a34819b0c8c80340ad9f9a405c19f90908093024c0a480490c7600e401180ad0bf23f041d38fc4815b01e41844049885a047c15582470142012441d82950b922a9454486a31535024e08f8149088a038c0b2802301263edc7b681231b15024e08f8445003a038c0b280230072024c0078043011e02b42ff866d0c7a12741d58a2907e502b688683232099024e08f8445003a0524071816500461b0c04983ab11e61484250852d04a5024e08f844501c600740a481650d86008c01c80790ea61e643aa917912d620040cb84cf015a04e40eb8433050e0ea44a581fd075e11e42e38231052603342ef826b0b9e26a4252852d07aa024c15841658072422c80b8f791b6e006c19140e3823e052400e84450c4e1cd401c8165004605cc007804301c60eac47983ad16020ebc2e2845b086605c40bd85ff0cda01ec24e82ad07e505c608f8445004606dc0508197015a25ac3c08801046207f441c82a9069a47340c482530a5a064434b8a0b02e225ba0c4c00b001e2a1c17740e382e6010c007811f088a00740a481650046189c26784df09320fc40bd80ad01c610cc159881882f7023c7d78d8702463da20b9c11f088a00740a4816500461b0c0bd8173075623cc2cb83af12ee14842ef865b094214b417c825300f606247b38039060e096c106845c831318b4314822b0311094e1ea82b10306096a0bdc01d0d86094c50d80e3899e047c222801d02920594011803900f2065c056896b01c61d542198801050e45e43d483a9129607f41d784790b8e08c4066826b0b9e0a4c2ef847f0a5a05ec4d442938cda125c1f6426b8d32196c30c85ff0e3e10143d14253899e0074361811f088a05240b280231436075e2ec803900f2065c056896b01c61d542198801050e45e43d483a9129607f41d7847904620dfc1f680cd0a5a05ee1ea809302f5059601c883b04a6075c03c830702c9094e30980c704a614320ebcf7b147e3d820b2c3412025052600e814902ca181a024c247085a1a4c149804911b9059600e80430bd21aaa0a4c01d0c022c7200ec01d002e3b6200ec01d02ca005c21490c8803b005c4c0801c824700e403d82df10f62a143ef8122803b10a400b801d130a005c0a490c8803b10a400b836f003a3f1c7f3819b08323f8200ec017003a075c27690c8803b005c1cc85ed04d6161c27686b11b9e41ac81890d70072007423bc3231f1909ae2c3826b0759111601384b6874b0e9447683ab075a112c0de4439834a1c12214c01707cb17c486243a780f208e41b042e780160024277856f16021c2c8eb85df08960b9c294841687431ffc21c43918cbe178a1b0c2e315090d0641d8a4086470b74520430985ba0c1e01c8a38859f0b7c520410d8aa21804330836f0cda234402182cf0bc213a4086895306c223d422283ec855f1fc44034253852215a210ac01b003e35320e4c3bd1209044e00d8db0818f008c183405780463d5200bc0570226031c1298017070a1e9a00bc253018e13b4089866100ae005c1e883c311a208541d58b01075a072448b8983124a1cdc26685530cfe19e40e786f684a70f4408980c704a60e1406383d1055d0c1e00d8db2855f13b454c826b9602191a129c4ed0cc2) (q (ReplayFast.packedGroup 6 0xa5622680a5120e039a149c8830c02217c0d2426d89aa09b44a6429184fe1baa135c4af0ae909a6014832a814b0e5402180a484c3006c129c0310645091e1d4837b1295012629f881b04721f443e7847b10464504024848a84230a8c1084237917a138c35f40ef806203ba119c373020a298a108c69f029e1fc413341158b7a16742d280ca8183203c08a80c081df01c4077420d8a7e0b84522405d89e20a8c189805d041907be278819903de166c34f405d80ba053a106c65f09e22122105c023118107d62ff8ab683e3006c26441ef89e222ca0f4c2870f1103be00c80ee83af006c54241cd8806007c15341bf85be00dc0dbc075032200643af41b58826179c2ff866105a20b1425380090b7e142a0cbc2df0436126c3ac419180ea23aa0c4c2e102fb14fc8ab417b80ea007c3af81a682e700dc0be41098016003c08485c082e30b8c457416f882612f42078411071e0daa0b2cd65007235da03ec07d00620504607916110b60b020acc07d240d05060188a52822f005c76f4045808a062a085c0e503f103f634890e881c3398c3488e66808b07c41a3401d803a01147c640d7895a1cba022c8b70089019e01483c1097e019c23e81cc808b00744c58044819b12b436e40c980762482022c01d1eb201142c340a980ee14ec1ff80cd245a042a022c045003a02a446383fd003a17b4147806f230e12ac7d240a9803a3dd202bc03912d2299c00388130fa21ddc0644045803a005c7cb401d808a40ac08b80fd0782015c0148045002e0dbc05484ff0786062c1d48043003a0052054c86b00520f0400b836f0d020eac1d480430b3a02a400a84fd01c2035c0fe814109b1015e07e804500ae005c0ac85ef09fd056642a83c107560ea4267815909522c2424441598b3a240422c41498fa2239207ec0fd008a40aa09cc4ad05c222ba099c1ef03da2b3207ec0fd022f01144c040fd808a3f7c022805720ca013479d874301c70f948644057808a005c85f404580ae1e3c0224057808a015c07183c1002e1a041d583a900860b6c07080d703fa219c26c4057802e011401483c10ed60eaa022c0fd00ae04cc08b80cf0a7a01141b78a51075e03344ae411781fa045a099d01101fb03f402b8133002e076445d815f027229441d7853d019a25ca09cca51075e14f40668e20826703f40af86a4825748743e8405780ae04ac2f485870afd04ae0958057026611b42bf8587251208243a185ed046207ec14381391d6a13e4405880f05da45444898f248273412c47d90508267015c808412b80ae045e00b903480af009c07e80570bd2193c342405781fa030c3528057022e1e8477341178076020408b405781fa030c09586a5009a015c788412b81fa030c200870f01022abc01d8117a3d21a1207ec0c301c7005c4fe80171fd1030e1048826817716d4035405788120d1a024c1171251005e02484ef002e1b2402b8049020a0dbc07180bb00af030c02b8985009213bc364801680af0124082834913d60124082834900ae2abc1ba83d10176030e1a5804880af015c024810506de030c071c02f002a01242778017075a219406f89328187015c1e880bb809204142778017075a23cc22885c5136220c202bc049018604141a4907d0092030c4c34049802e0124276865f14022a6446883ab0d92015c05d81330a4e038c17a88f30b0e2612071c52701c502ee02484ed002e1b2402b80bb0256261202bc017009213b41d58a991402197c02b80bb0266149c07182f511e502ee32f836f11a2178c27683ab070a23cc4d885270862127a02bc0490cbe0dbc00b88d10bc60d240078a99086613b43648a01078602ec16a80fd0266180c07184bb0e32127c34782fd0a5a09e404183db101e204c8a0876300ae04e4443916702923bf4784809f0b7105260f48f290aba3c8a09cc3db101e450401f91671566007c8bd40578cbe0dbc00b88d10bc613b4364860314020f0c54c83ab06920b5409980e305fa020c21984bb093e14b41ed8809225e04ac00780bb075e04e402b8f55109e382a09cc65f002e234428e84ed14020f0c54c82d50266038c04184330976127c29683db102204ac05f8fbe81c7130c07186d481fb0124095801715320f0c16a865f06de23442f18349001e14742768b01140217f448b82e90af610f426180fd0e6604e418686d904220ae209cc7c703c20a940ac412b91a2161a066c021019904360c886430c6a27a45618177153d02ee16d8043002e0f0416d913b097212d42498508813f0b7c16e8f088127020c03f8f8c811f00844a44079843a1a52024c079009227ac7fb4049809201e6049904301263d1c049808f074a431403c8083013e3ec46f7802f0bde2e0405f409f81060bd403c8291013e378401980bb003606fa05dd1130036187a04fc661115202ea03cc01710ca01e2047c093002e027c044844d030e1b2409185df09d21a342a483ef060243f40479078813f024c82180931e8e005c049812b013e435c7d8908b222a209c16e895f0a8210cc08683ad075239dc26f84e9010a1bd204fc017012604e41048027013e4a240fd81db04820aa209cca1b05ba01fc90187df20f221ec6f0412b86de198451e812b220d02ee04184b11f5602ec6f4412b87ca12c487e41238bfe061a049c8370246024c4e44123802e11340c386c90bb2137c274868d0b8e) (ReplayFast.packedGroup 6 0x29ac7c643fb80ea05ec0f58c0e85ef124c80980350df609ba15dc74f01f314a40f28b2f07da0c3407c40f78442100c04180070eaa0a9c4209123101a183c07b81a681f30fb404185f50f4e0bdc1fd80f9092a42041ff91ed0dba266a07cc0830bea100c11081cd057603e40d381ed03d6303c13f850f1bb10fee1f680830a4e404c37d86dc85ef020c7398e611c8a12b44e041cd810617ec01a83fb1026211c041801f000e1ddc201822102f6073417b8585226d14a62fa85fb0a5212ec00b90b3216e088413f8a6b1f0114a600b8e52896309fc2598590859717ec1658133096241d2165c1331ccd046e26e811b20ae406416586dc8237079c08d90148a4f1e9c81d90371b3e403c16586da89bb38bc71d8e370d4e38a2186c26508aa0c3426e45219b7e0064727451d80f60a62289c023003636b2288c60106e221ba23ec02b08f9143e6f592391b691436399874c89ab17bc35240c987fa0322233c1a108a5104e017804a87f3033c352404b8bde104c0258397149a123a132cbd911fe099492f835704250ee6256846687370e4c8e0839681ff095436c406d804e17bc22383c1014a44ec46b86590a4a01b407f42bd8036007c6a4418b8046288c3d2411b895e1354410881f03da448c4728f74814f00ac5608023095a020c29d84d50fda062c410863306b217e440f881d07f217d401d803f03da224c8918791225e085c335821d0736078c13c80a702360af41dc4185806a0612285c3ff0a1300d449045038846123a222c035088913fe8b88753184e01e63c9877300f11116041801b2482208440984a9244a1112278c01f09e113f65ec890b11fd135e01785ef09ae0c3c0c9c7e503260e5a27cc0751c9512e625c85d489ef006c6a544f18036351a277c01f1c9913b63a4827289d30e5c8da83c7111d138600f8e4a89bf19dc5928c26852b0eec14a81450d91137691e809087b7069419581b4855f004415741b58cc206d40d283db0bc10a6603f829889b701fc03a8e0e89b300d43ae87df102e3dda26ac53b125d1016834906d05be2262178c02f068e13dc20c84330c821b3c12882b7072e0fdc1538f8c848b113420283ba81d3113417880e906760912243c43b01dd0df621184c1072d08d603a875f04690ad60418486855f12f419591e3236a069423c842f0b8a0f320d8c1b1055d08d611a90870e4e423211ac07505be10f4542823521010a2e2de851b0ab2243a144c02f0655087e004800b0569079e1ff818b895a24d42224127802e0dbc8778a6521ed016600b8059006a01d43ae87df05be02545429143046a43ca02cc03500ea1d84400801705be016404a8127150a0ebc11a818b1e85025601a80750ec2209455084ad0912160c003879115ca20043ae88770fbe0b7c8d680590a5e09d4613873f05160a241da83b704fa087c3fa405980ea0b7c33b80750eba1f7c590877305be46b45428c2703ce016430a8111012a0df2268c221087a01d441a80f880cb077c3d888a700c913361b98390897f0b746c644bb802e408a25cc5bd0b2a166225bc7590eaa0b7c57344b18042020c258813381060b7c09982df0106187c0f58a8489630ffc01090a7003a470c01a8ddc8957395c00e860d13cd116e01d845b003a3b22253c07707fe47da17cc02105f1125e3ff8811092d128600b8b2e893b01dc047449b802e1d3a24cc0830042069c3b188b0892f00841ff86cb1255124e00e8d9c892300ec2a7448b804a00721eac3d10c3a0f521e9c0430a7a0f4c05f447f80f601d46fa447d844a077a1fdc03507f511ee01d80351ac511b604381ca88c310c44ca41cb8c02072a22fc65f0a65116e01d80351ab90e9e1388a01074d03de07b913688a317ec854444f9bfa00646b044458a7644da21bc437219510f616f81908873204441191370e06475221bcfa9086317bc91b442d802e1dd2214c02f0a25106600b86728823005c42e4071803201c2192c32520b90ac62f682b0855b005c15644098f7e417202ec10500b9101622385028803005c456427780f609da1a4c04106910fce4f58aae87e3005c3fc43ef802e13fa1f6c3d100390fa625c841083b3005c0ec406986da01a21f2c3c111cd0d669208825125d0496092860b0afa012c1ac8a0e83570dcc32d81aa8613273c59340819dde1fdc34d8ed880a7020434d404b80a6012c18441ef820a07ba1edc4b90aa210e4446850a87ab01dc6fa42ef8e3a18a2080c1010a1e0bba1e4c0371aa50e9e429813e866723c411c8332874b17ac25e915a874300c403d84da8347068c3da436b886603ba13bc08312a907a6170853f137a07a413b4071806201c20f4c1e902fd01c6038836a871f0dbc2ff85e708260494029895312450e1603d801900ad0dae078861486c3367c0678d988347010c0078ab9082a068c1f9435b8086002c0078601088e0bac22585310a6e22aa1a5c9ff1d950d2601c80331ab50d062f98f46867f005c17443258be617dc845431f886e1dba184c35508be014a183c78521410c062f9910885fb14fc52c41b785be06da17cc40700ea45ca0cbc7552246065a17ac3e515590bb62f98e7883eb0dc40fa42e985ce2bfc85542e78be617dc88342d18be617dc87942c18be62bfa15cc5c70b9a131a158c2830d1d0abe04485bf089e49da156c5bf0b9a13f444e42ab80622902152c5ff07e5))))) (q (q (q (ReplayFast.packedGroup 6 0x4fa1b1c2670689012e1b0802f0cca012c00b8eef1dbe3b640d68eb486c317f41b785e9232e16c21acc2070bfa17a417982290e2d0d1e2f481f9066a0924113889e861b0d8c0b543058f62076c09d42f1802e0bc475f4081802e020476f42f792c20ea2178c67d1d8e356475e8e830a760f54322428f851e161a172c07f096d0b3603a8019006612da07cd1e301f2105c275890e85970d241e48e848593005c2b642c7841221c203ec27f00f90aee0268f8c856717a40f081e304560bca0a9c26302d503460a5815324ca0b240684235806214aa109c29b0469033612880cd050a084c3d84265806e00c4764426385920b340f04099843e11b404c4175805617b4140817508f902ae055816684bf13f40e6830511960b940fb81af0412039211ac29f0451088e13f8023181d07b619380a283d717a42c341dd805e0a04114809117b20a0c17941cd95f6024412f8bd8835b020c04e853b0871062e01e8636830b01ec4da40e9807a00e478740c786de088a05ac0731c4502967fb85f31fa1025604a8fd50bee401a04ac5f315790166041807b1d9100fe0ca87ae807705ac1b384e70d7900d604184f8804b021c20a85a709f602d2000c9eb012a00d4000843f0bda079401d8b2f07de00941f886a4807700d404a85ed000200ac0f28b2f0d6e00ec1b48035000200ac01f81e50bea258c2ad80c7106900fe0438259231100ee043844d1402091436483a909c629a415980e90169000601a8001012a0dc42ff88cf13d500064f58035165e0da404a85ed0d6e17d40c28001007600fc0f680a513e6062c4b98059109a1d8c0d3418b9d8623dc798418586d202542f68035165e17d435b818512e60164256826f13e50166011801721ea43ac02c840709a106161b480950bda00d459785f50d6e39ac00f8235014b02542f680350d6e0794017824512c620d42ad4067888e1d9c89d83c1014a13b40334035806a2602099c01720e500d6597801d006a0dbc0c283690bea378400d8132830b02545328962806b020c2fa818500560da4597801d1bc200d400d875d012a17b40f280bf132906160c2807712e506160f281cd035a07349208813003600d4597818b003a005c04a85ed03ca0d1c21981850a461cc442681dd0ede440c178907683bb17b472182f11ce10736597801d1289062e597801d06d2020c0c541ad91aa0734509418b802e17d46f08185003600d40f29241031609e4132884d0dd9062e4178f4507f6381a0c2c1e50996073472f4127866a192a08ec58304c5046e32b85ed03c6094436781ac81f3102c2d984e881a30b340ee40c980ee1b72053c661002e46d41cb800510c211e456f8105085e2c1c02340998bde0f6a04ac0950192029c2f480990d6e27aa04cc43f02460da42fa81e508261a947358ee9220a008c01d8098819317ec2fa8095014e17a4064894f0a6622d485b86b7095e09fc85d84411f09032604a80a708be2922053c09503ca128406480a70bb22cbc0c389fd0ab6008c50240a7819212841b48095014e076436185f50bf2079406886b707ba200c46a910d07721c22068c5f513e6441425889628193079426a8095014e03240f289070d49032605381e513d61a941f7830c814f12842fd83690bea025429990b3214a42dc35b84af04fe23ba04ac5f50bf603e408e809508b61d3c86a801d0a26029c13f852b1f19029e00b902f201a3ac40c59028812b047407c80950192029c59783ed010617e401581e501a21bb408d85e9052e03ec066923c823712b408d89c108f5046e91c89f281a30fb4837878d0922439c87284b315d604b487040a7819217d405380d107da031c0998ef9211a281487a40d187da184c04185f5202640e482886a720a9032604185fb0bea005c093811b01a23b4422884a3019242da08dc0170bf641748588023026503e62fa80950056047407c849b0e9e04c40c2811b20cd061680680cf205103e608e85f5012a00ac04180f909422cbc098811b20e60f4c08d8f74814f17ec2fa84a3116a029c85b40f9810602142fd85f50056049c0c2829701f608b41638285061e03e405c861307ee07ac0988361006a470c80941eba04a402c2848d9a830b17d4015894f02620fc480941278bf617d425d411d83ca261404a84a100560da44fe84311315046e0ec813081f3021440240cd86be1154128409581f2033404a801d0e9d02562fc874f012a04b486440958bd2126c2fa902d1cb601d42fa811d09e2046c04a411d806a372a04ac075080a026486090dd012a373204cc075000e1e443ae87df0fa209fc259892117ee04740f580992509046e278802f12c6371c01a84b6819b03e42f48083165e0fb42fc85f5023604b41bb8369030a0aec09685f50bf20fb40418605024e03342fa85f90106422426c8db6824f0fb400b8ddb20e6142c09342bb86ee005c7328e451a9e39ec01a882a830b17e400b81e5005e1a242188fa682370fb400b83990106046c0c287a7059604cc15d8133010603341f680170106423c6dc8b1306b10aee7248e7d1aa212bc01a84aa830b046c1f68017005e061401782bb086e43a20c2cd4b1ce2111472f411b85ee005c1f681790106137408d8d9f2076061480742f787da005c0178da12092111481a42bb803e04ca07cc5f503ca14a407c82bb003a0c3472d90cd044217d486a82f704fe) (ReplayFast.packedGroup 6 0x41c0eb85f7019e00dc00d8043001613248b288512061075e2fb8107012604f4067800b00860b740eb809d0ce21f743d68207041208ec218817f05e908ee08381050016010c04982dd019e04f42fb81d70fba08246e982018126002c0218037003612da0ebc2dd0126041410090fb0332193411881d71bb9080616e80930086002c21887dd21be08240cc8dd103b308c40ebc03703ad04f6021858703b2131409e820103b2033c17a800f039620fc3cf85f700fe12346f2420183b2041c08282d10be6076406785f70086002c6f78fb103e300dc0f8413d83b21d02032c043001608241f387b700ca471c09e81f683b3233406780430d6e002c0ec87eb086218820ecc107020a1e12067c1d92022041c08281d9019e40d20ecc201019e041c0828785040207640678237820e0414850421f889a0f741234201820e0706204874313110656021800b0c9d05fe03f8199054608c40bf8a8111c905fe29f89bd0dca05fc2678723032a0c340a841b589820ac20d5c5a50b420eb2086c203077a0efc021800b15de0432083c107034b005c1a08f388347010c00784150346169a01ec03d0595068e1bd891c833f1c0411087510879067678e80171e3105de29e850508061ddc404913682df010c2c340798066006c8b8875300f2061201ec0bd007a0d240188d7081f302f40188039089235ec69e8d69027235ca05ac39105d102be1cc85f314ca3fe407c80af016a3d7207cc02103360672074c7a70ec103060198f10815b08ac0f5821303f6081c1b140ab8cba0a842864095812a270a053c2b9123902861368368812b01c44694061806200643e2405f869a0cdc133405b80220a4c10f8601034606d2023c8cd0053005c80f4011802e12f420780110dae011c02d81a507ee00a40008289031e08ec082851b0142017c4c28fbb1e163d4c020808305c6159c2a086ff01822c7a014c1a500b6011c008840f0cb617ac25e8017012a00a48da851b0bd600a48da83f70002017c7ef80611eb102560d28047097a005c0c7851b0e3501862a0806080b712f458181ab008e103c00b83e300b6146c44784eb00be0252023c65b0bd612f448791a701f2011a030c56712ea203a023c19f00221b5c25e85eb0cb6469c48785710516103c00b805f130a020c25e85eb0cb6469c1fb890f0a5a0f644088001002202747df40118512011c20784bd002e002c44a91e30022017e23c828f0799004625e889500be00442e2828a80bf004432d85eb097a05bc1f481ab0512002c44a91e308f20f8c24f851b027e13ac10087a2808f0004008801715923f6a008c5eb02ee011c014826923c6041402f806100222612030c3e704120a0405540118002011c02f82c904d2041400884bd002e020c074887d1eae3f4c0308e1d003e02b202fc4bd0bd600a48da83c5078e245c1348105081e005c02f8501014e16842ce8456834b12f45814177897a17841d281a4808f08dc01691e3097a17ac8da801708f20f3428d804703822cda0b6c16d07ae25e40bb897e846f17ac00b802f055d03e61f181aa814f09a401485eb097a069400880a680c317ac01491b5078a0f1c3048061002e3f6c48b84eb15e50186564891709d617dc7fd405f80520cac44a83c70bd60f1407c840f07be005c48b801109d6114c3a3874500be0184032411982ae04648b840958a660252059c41f016612040e340a5965e0292116c017094202920ddc239090d045e018855a81b312b406c40fb9fba0ff47f540818bba161a028c2090e261d5a025c8f324de1042009c46b15fa0eaa006c56d022e012c7758017001a09b400980fb010201441a6817480a3005c006804b1dd609b400980a903d601441028281010206cc14b822d05f616c433a867b0b1506ce312894b08b216f449d88f281530144348801706de17a4101842703ba0df420c838f077e018c09f808b002a02a4083410d88560d0c121408183d6012c7758691010103ee0258eeb03ea16c2009c01706de01bc03a8083002a033c009827703aa37d2009c427087e004a054c1b309ea0a7c0a8400d9dbe003407d8eef005637f475a81eb005e003407d856d00963bac01585b10e8607d417880a905763a1a07dc04b14ca3baa025c6650bd215b400b858706c2012c1368237087e17fc524867d01f60024175844b04ae18b43158329081a174c1858317069a1a643a581bb0cc6138c1d583af05de043474c42ef9dc63be476187b31d39095e11381d303f248440fd40fb8ada08dc52485ff0cca09b41b080170fc6081c12b822901f60a8433142578bd2266207dc1fd0ada08dc524821d06c208c402585e90b0e10fc33e8665002e198c3a18eb501f63b1c6ac8e83059a37d207dc40100de308c3fb875c80a317a40fc80fb03f6077c0f081db00a108de11b802b0ada0d842f4858704ee02062d88743010108de025856d06c219942d8826d0bd2161c11b829d05420d1c17982290566175c18885df0c5e0bdc2389227127216742de84c2846f07ec10388df03fa092419e81fb131a08dc3548257075508de46f81fd04920cf44c685df0d3209b42f482370d7e0ea42798983244e0bba11bc26d0bd2161c0fe869904920cf42c586bf046e177c2f283cf05ee171c177404b809615b2040c44f01010da600785cb040e080c1de83bf0bd2161c0318707045221cc211877b022a)) (q (ReplayFast.packedGroup 6 0x1f9c007831303be078410e821304f207dc118803f0396085c53587d1189e406a01fc0130006056c5358958801f041c08280cf0092042400980030016010c0078205041203940ee80b90b8a17342de839b168a0fdc329846700e60d64073815b212624443f9803e80e7041c082800b019e0824009804903ba02e42e281090b7a15542e68207045210a410280030ca602f42338359079624442d487f306122c5a024c01300ca000c854401380ca033c08381050016010c00787430406172c0868063040e004c059826d00921f8404a82f300e602c412f83e50b761cec0bb8365028901ce213822907ca108c4394049820a002c13685cb040a07fc10183af00860e543a180730a3a012408480a9001a042c12482b306b207f413c828701b600c4038825b151e2b3460782390429042e00585cb040e080c03183bf0832010c1a6829f00be247c14281510462078c26784f5043a04fc21183970952453a039c5cb040a081c1018063077e002c20c8043072a003c11d40498e86050c2e581ff04060ebc021839500e6052428e810b1b0e043c024835b1bd9050e2e581ff04060ebc021839500163a6c7798eb71de20b7421881951db621e41ad825905fa05ca087cdc902be361a085c0430016006c01880710eba02fc70a40b3837e041a04ac5cb040e02cc1014065820e02543a1810500ca1e0a059c7e105e605d414183e506ca068204ac065000608da032c6050006041c005804301660254085806503ae3e1481180bd05ba19c405f87ad05d205fc35b90ba8217033c0838105034602f600180cf00163e1481184312131025606781070086002c00783950406172c20c83bf00c6081c1028095047602c606781070fc202c40a34095820e002c3a18105019e172c10380130406018c08680b30c0a010c00780bd05e6025412f81b0812b041c3a185b1020e033c2e581ff04060ebc02183950e86025206dc2011b0902f62e58205040e07fc1018063077e0ebc005841900860e541a6829f0c2e1f8402f891f045e08540a8833d03c6133c27a8279050a09cc1cb83f7111e141c05e80db01ff385c0388d8881b72d940ec8dca817b3a7477c8eb902d23b72059c605019e041c00780bd0166019426b81d701b60d341a8822f012203942b6810d0c2e017c74c8dfd044205b2072c241035e039206dc107016602f406d860500ca003c0fe82870286042c28e8e991d6a043c6fe40db820e041430280b303ae033c0058043039a03fc11f80db02761d0c10185cb021a004c03181b187ca16ec39d817706ca1bdc14a86030cda198c0d0c4c10d1505de086800b0e86041402182830622051637b8663052a20f207fc24904ba081404840db820e181405981d700ca033c0058043047e04ec3d881f301b60b0405c82830cae0d9415884c101fe247421781b104e503fe32b81070c0a02cc03280cf020a002c2df81a101ce051436085a90eca000c7c08e4f02ee425205cc1050086002c46b80b90b8e11e41cd40db820e002c02187b103e6181405980cf0b8a173412a891d085e0b042de86b709ce106a059c0bd0006033c083800b0086003c0b781c90fc205d417f80ff028e02c417482a306260bcc18780b3017216f4273842081730414021800b079a235a058c04305fe002c00782030b960e2c1df82f3061e02e4058842501b61dea0a3c043020e0bfc067800b001e066417485cb03fa0bcc0e88147061e0eb405c84250499072e0018ad48393072412c8e991db2057c75a41c9820a068c0058e951d5e10c476440bd8086161c0f880bd019e041c005800f0396080c2e581c9077e081c10280630477192414f805f02a213d409f8535170d072e0f88003019e041c082800b0346072c6dd8d810862366a0e5c23b0485068e00781cb034508ee0188083003608ea121c0031f1a098480d41f18c0a000c067810700ca01ec2e581ff03e20ebc1018dbf0a4200c411dc75d0006002c021901f017e3e020f8c1070c0a019400181f1041a3e046df852104a508366cd80711c5507c6083860500ca07c46c280711c2507c606781f106b608040388e3102be3962100cda102be371a0f8c00b008607c40388abf009236820f8ce71009238c20ecc043001600c403884c91cb506fe082879c82fb3b7c72f80711ba505ce73a8ef500e237b20a4cda31d6e04f60388e3280e739cc6f480711de1000e0018f67020e04140678399027a052408481a300ca000c0398d851f4206fc7094003820e04140678149021204f41cc81a300e6075c005806502e60b84021817d00060af410a809d0ce208343d6817f06ed05f60838105019e0524084813d0732068c039806502e6002c02180bf05c2041400580430f5a05f401b82e482fb374c0be8d4a83af010c005817b86be0d5c11787cc82e701cc1718073020e0414067813d073205240d188bf0a7e04240328da102e638c2039c13d1f52041c08280cf0292042409e8399034601946f382ed006e01cc24685f70fa2010c005817b017e413a0bdc3b102f6214482c4149827a05247d481d7020e04140a48f8d0126033c021800b05be06b43ee82090402360a0ebcf67029304f40678107020a010c00581d7029240fc819864d03e236a20a4c1d70bee041c049810505c605bc0a4903d1b3e07640cc414985c6075c2fb80cf020e08ec6d38d9d0332313c11881488477) (q (ReplayFast.packedGroup 6 0x371c39490c281cf00d40d280410eaa20341ff80e724da43f2058c5870459025e02c80350186019c2fb8035034a01043aa880d00ee43241ff926d220d01de1168035034a01041b9819b032e0c0202cc0670186016401a81a500821b1c3e88017016201dc6ef82f907621bc203bc035034a0104003912f0e520ecc02c85f7019e197c3aa87a90702199c25483f700ee0b14296845d1f42025c61340cfa2021ca46f240b1806a053406181a50d8e1f7c26282dd240617cc8834059806a0694020822d002e0dcc104802700b21f8c16982dd05be3ea43008551019e02c437e84a90a32167c137850103363e82061c067114600d2046c06f015a136a033c833006b005c03380351c9d016659c8a84806b019401a4057810e00ac20a83e9038e0404240847308ea0b5a01ac22d00ce00d406181a5002e015c71e864d002e35140198e11002e17bc01782dd0a42137a02bc02b021a01642138035011a048400b860300ad048600881a5002e198400284a91b7e0a448564059802e030c1b980b91d7601647b781a5002e0604830410d802e030c0ad408d845a030c00b815b0b0d0166015822d00ce00d4061801706e6416c2f78059041200543ee82dd0aad01660d283730172005c6dd801b011900d600b8373006a02e402c40c38186019c00b8e4e8187005c0869095002e0dcc05c856d045a005c0d2812101863e12090c01703023e02086c37301720694011808d0592069400b8023215615ac7c0408d802e0d2484c84771d91019e0468151045a19840d28017021a0484104909500ce00cc6df410d82a204343034121811a005c0a8822d0cc207e4118909502423e043e885ac813308fc120813a811b005c0a8822d021a02340d283730132066c2c3860720be36ac82d803300320e1407b4099811a005c192408d802e0ba40a88661005e043400284a9045a02640088075011a069400b83730336161c2908169044242ac84a8dbf0cd200cc07b41699b820a4485a410d821a005c0adc5ef20b9043601081510cc2069400b88930442101c85586690592221484a8121021a211444d4151802e42c400b822d02b606940468151015a00bc2f78089059a19346c083490a420b920a8c017045a01d40d2808d20ba05444498515080e067a0adc15b02d201d4046822d034a005c0b685db02a3161c6df852102a105b6116816d034a005c82e8067024200cc3e886b51b7d05b611681a5002e00bc2f7864d059a36fa0b4c0172161056e00b909482a300cc0cb414f804e02ca0a6c5ff0bd2133209ac135046607ba005c00b1b39052e3ac914114de2a120a4c327039d051e5a9861b00e1003e007868a8287005c0a1414585360a7c09d41438366012e2e6804a828308b47f4407d895e35f47a9807d1ebd02b61b6802f0029000e00180ac822b000c08a40d180060342098c0030fdd04860018496821f000c25c410d80061262085c0030915042600181e8820f000c108410580060b6a047c003011d039e00188c280d3000c03440e580061bba065c003019503660018344819f000c2f040bd80061c1a002c003000902e60019234816b000c09840b380060eea058c0030e0902ae001835c812b000c0a7407780061292039c003029901b6001814a802b000c00a406780061272032c0030d8500ee01d816280bf005c6c1405786e602d2016c02301b10096016802480930d3c0554047869e017a021c07700ad00fe00187d28053000c8c4400b856a2f8a001c001007e00a4023804900ca000c02185870f85000e03f82dd0006010400d800b09fe0ecc3df4065807e1fac014400b8036000c021800b00fe0e8c6238be2808f011c01f40298052019400b80030086002c0b7806700fe0b742c98dbe80cf005c3434065802e3f42024c22d007f225c0014013875e2f8a007c1d103f6170c0fc4003820e003c08289fd020e003c00181051fd1003e01f8003001e004c0248259130a01940058430809300040018f590092000c4c2800b0862004a024c001020e002c007801300060414021812100ca0b740eb8e2100921f3c8a0827504f20944033806c80930004001800f0016010c05f87ad05ba004c09083b11ffe0624395804920050196001899480930f742ad403f800615fa009c00307f1003e0528003812a041c067800300ca004c007803f020a01247088f831d2a04247c680bd037605bc6c04049812a012410e800f0026019400180cf020e041403990211d5e042480d853d066602f2039c095020e000c00980cf00ca003c01f87e7020a010c00582dd017e1f74104807302123b3c6e08e5100621a0a04ac049043a041c067800300ca004c007803f020a010c00590a302b6256472684ef1d960424115822712b60b740c19093032600c4125834b1b7a26840f682c68093041c067800300ca004c007803f020a010c00583e700920424006809502b6256484984ef1b7a050405f4095801e01240068107020a033c084809103fe010c1f380030026019401f87e7012a38446c08f8d037602f204ac043001601cc106901b1b3605e41d7803107ea0e4a039c043001610c405f8dbb09c209943ae40498086041c00581e304f20f9c067800300ca004c007803f1f0640847678dc10a4208d201fc1050016109c0d18f83214640842189096801f033c0248427020e041406780490212004c001800b0086) (ReplayFast.packedGroup 6 0x3a6200fc005007600f46b08045001a007c03a80250e86025c3fb8edf1dce1d8407b81b7109a3b64777888b0d6d00f601d8045004a1d0c01e807d007235d203ec03b007a007c03a80450eba20fc6c4801f007600940c282cf1bce08840968dde80ab00146e9403d803e01d401d8045004a1d0c01880f100a22c843ac8761050e1dcc3bf91511002303c01e804f099e01541d783a908662b2c11c896480ab00140788031003e018402a81ff0222172c1c084891e55013e078803107560eb41d7843300c22d0c565403d82ae04dc916805480770114012874304120a3c94480a302160f0c05d402d84520d4c28140138b96080c0ff8012804b009403f8686804b0ba40228097005a0c4c1048dbf004a00f4256802300760e0c1c08045005a047c3498097199e334c1da83b7009e2c247c0404f895a025c55084890ac2047201dc045005a066411883130412081c1518025007a12b401180970ff620043fe91230f2e454410d848905be133c04a815506ce00ec2ba85af15d900b604b804f1e72009401e84ad0046011404b804d0dd604640199171199e334c13d827d005a24dc8a883b5076e159424481970296134c16c85470fea0e740e1404f8faa0114104828f2512028c013829d02ce035434c8388807b00141834025800a025c8508409008a025c32685ef005e009435b865d007a1f5434380bf08622e0479b403d8c9a0c4c1518199015a0814103803b00da02f406e8248804b025c012803d035a425201ec09721610096022802f0bde193404b80b300fa0b7c02787dd0f9e086410d821d04622f64012819904f2148401e867680fb011401780b30c9a025c6e18ed5003600c4488814a809f011432680971b7e45448a087ab008a00bc059864d012e006c0cb803d0062042474a40458002001e04e86a500fa0114003843f1309001e00280450162001c7fe82df00fa008c052808312da364c2f4802b016a045c26f4045800a02c40038ffd05be01f401180a5009e364c70f8fed0be20aac7f8855b024626141ff84a7008a0302027c0b1000e3ff416f807d00460294256804f1a7e388c18182ab130a048c2ad404f895a01f40038ffd014a079c4c281230ab6013c7fc81f507e502c60038ffd014a042c71081410272265203ec0a500fa042c058407d80fa02c601180071ffa38840a08ff5087a101c256812a80fb001401180071ffa02940328985010625b40618d92800f029405889850282031c06689a51fea02c44c280a5003a02741468141018e0334064836f025a29947fc89db00fa001c70540cd813a1a92063c141013a12b435240c381f63fb42f88ff1008a485c78840b18282027435284ad014a0f742ad809d0d4a14447fc804f80f6008c13f882b025200c406b884d0fbe216c3cb8bf704ea19bc135869d0632145c027409f80ca261204ec005012e02747fc80b11f9e09fc257809f130a030c2968f570882205c7fe87df0c021e548a3884b1c39030e002809701623f3c04e8ff9095e09fc8a982dd1ead02c61f985ef072a00bc04e809f130a241c35b812502f6033204fc02f013d0276017809d1ffa1d944c2809f88c2050204ec0a507e6031c04e85ff130a06b40a0409d8bd60e546ca801b018e1b5c301802f023602cc13c83a10ab5025e04f809d012e00dc2f983990036082c3ae8409208600bc2f780bf0d0d027e2f9808300ea18840328e6a813b00143c24097800a1e1444085f307323784326828f081201bc1054085810601ec14c80b3128d01de00c80750295019e00290131eee120c833405d82ca00c40198e8a80b720fc7cd405982be20fc60f8ed880af001481a405183f607fc0fe823101de2d5c0384043813e3c7a00bc0eb01da02145a24005802e001405240078172156a002c017000a010c80f4005802e001400382e8808723344408005000e0b9a01ac51f02a500462378219241e404a003c05d026900161168043000e016401a8051002217bc326800480a30dcc05c805704120144944878703f61154150824880af008c089400586e6197c2f1810f017200ac0028057096a180c2168049083e0bfc0e38455090209243dd8225125900d601a807700b608b400380430cbe0044326802b0bde00142f984a900f606946f082912209016e033805a80ef0dcc00380b90591019e0038065006a0164021865f06e6001c05c81a50082019c77381311db1019e01a85f300b20dcc00380b9002e062c40980f521fa163c8624059845a010c1b98035000e02e4213800d0f7e008c03d80768043082494481fb03b649aa003c00700ce00841168059006a19343df4059800e016401a408f803e13da02dc7bf006901662f9821480870b9c01a40078186001c021833f006a06943638373033617cc04e9108808700d402c87be800f016401a81a501861b1c3e88067000e41dc1d88f74800f00d44a180350bde001c0d280c30d8e1f4403383b10086016c7c64043806a069406186c70fa2019c1d8843d1f51001e0618067006a250c0d2803500821d54406822d03ca121418f80410eaa203400387770d8e21143e8843d0442100c0218191034e0ec43b78611013644dc16c84350ac6093c11e8545105a1f5a02cc09700b200d40d2804101861b1c3e880670162176c04790c307623e32058c09700b200d40d280410186001c89780670bee02c4067865f01ce)))) (q (q (ReplayFast.packedGroup 6 0xd41118056806b0064011802b00aa003402b8005006201d40cb80fd21c90086002802b003200d40108221080e2d4c6e94021800a00640158043075e008403283a90866008c03d804707fa163c8e188110062013402f4043800a00ac00c80230086012c028804700ca397a028c005003200ac011804300960ff41bf87ff02b2360c026c83f1b3d012e0028d5f1d6637ec0328ed71d2e2dfc3ff883e808f00ac00c8023000a01ec6e280311f1a210c8144043800a01d4356854d0442101c1bf86390ff61de4484809a805700ac01cc5b1003e3ad2015c01900461ae402689c2804f00740048001003207ec103802700ee07f406c833b24f5009e03b80010012007400c81fd0462009c0154035800a3b7a015ceb500461fdc2318e98804f00140008009003a00640138449005612b481a402b8012008c31b8801104a1cb402b40278032009c0288034804f001400c8023004e00e402181fd046200ac6ea82210069010e4b884650c6d00e600c8027004607f4118807b007249440238035806a010a01cc005007200c42568d72808701ec011804301d225a40188d3c808f00140288221095a3752021c005109a397a01ac01900ca007c0a1402b800a008c03d9251042e00e401887d101ae35ca013cb55004e006404b805b0d2200140fe8231001a01ec011927b06760cf406c8163005611943ac8a85006a45440218da1206a41240ab8937095a1b7c0978488806b0b3c1918fa88057003403d805d2086065c88440278032009c03b800503fa49ec524833d008e06cc3a680d90095009e01381fb040a1c42013c00503f6003403d85e90032008c1a680270056074c0fe82670462034401a804901f22a1412d807700a2013600f8da0806b001400685e90cc601dc136919907ee001403d8023006a47b42568782806b00e44364027869a003403d85e90032008c142829703c60874013807703fa000c11882170fa21d7401c86f900b9009e0028019001a01ec2f480230092009c0fe8231042e1f4407c875c804f0d3405e8035020d0076000800900ee001400c801d1ba6009c3a18da11aea01346c240278032270c00ec01d00d6234c0358027095a016406480e280d7009c00e874300763c7c7188033095a0164253902a804f0014013803b2069013e00280db1ba5009e00287828043001472f401d805602d403b4019803a009c0598018803b009c104801d06264a240518335053a16ac0b3401d800a1e1c23481eb004e020400a82090fc6013c18d802100e6176494480a300d60cd4433816100ee2c041d6801d08960fac46d8699065e23e40c68581027d01ce3db8285058d013e002802701020054037810b00b6009410590348023098c035873c8013001483780010382004402780091e2e025c02d8033003627c47b04009809e00040048011007601cc7998f2f00ee218c9318f3480e7006c00080110106488c7bc838702be016a027c01107a236c400cc01d00ed0046808898920ca007c002814f0112087c2044009800201f403b85e90b0e36c4004906502460034018843f08fe17a42c387a70eba1f4400880191c8a38a41918e0e8033048c00680310ea61dcc3aa9179009e133c06280188023048c006843f08fe17fc2f48587002209b410e862d07c20bda00cc4cf0246003402882870bfe0bac03982a5089608e420684e512cd00260029063087e17fc72080190012009c6d7807f0266061c0398239001901fe0028025201d006600280b3001a10fc72085e900fe00646d7407f800a403c16383e704f208745358f728033001480780750bd200c400c875d017e3dca03ec00520de0004808840902be3dd2003c02900ed0006352800100fe3ff4003898500fa00140008511161a000403289951fea1df4710407d80023ff44c2837100fa10fc057805b025a2aba003c07d0046000404184ad0416016c1f680c9000e3d4c6c78e1b0f1600c401580b50ab501fe03e84ad00fe00044ca81711c410166011809700b2016a03fc09f00fa020c105896d00b501f6000814080e717fc09182eb06d60032007c5cb0406018c10383bd0e8602f45a682f305062f641b2800f04e606ac27a807280f3172c1038205005e185c0a488690641019e018806680ef025c02d4067803618da02dc025203d00f601780b280770014022802506de007c05c8743007600bc122808500263d04780815f1e7500ee022802506de007c05c874300763cb47218033114201da01dc03d008a00941b7801f017200ec0478743109a12b402d8067010603a401980c91c0d019e79d8e590066232202dc4ad004a01661cf8b350d9100f60028045004a0dbc00f80b90e86397c7a0906f0066129c85f812307ba43840db90e8803f00ec02280250e86007c01e807b00b2017402d80671a9a08547048637109a004c722406780b6016401d8045004a01940338d8902be372a033c045004a019402d803b0e86016402e803d00f6006c31b875d109a20fc03380131e01016e0028059007a01ec01d8045004a1d0c7a18dd71702016a02cc005007a00ec11c80591ba6006c01884631f2d016601e801f00f2019402c407980f600ec02280250e86352c703808f12d201e44268e4280b300f403d803b008a00943a180db003600c402c86371e02213403c8f74807b001400f803b008a00946b0801b1bfa3b7c032809300b2) (ReplayFast.packedGroup 5 0x2c06880ad06aa022c06e81fc801b00bc2f7800d002e2f643e68023069a0c441aa802f012e016c014808b10da00b41d34023805e17bc3e6828517b1005e005821d16b24942006c00b001a1d743e881fd04623c840d38e02801b002c01785ef0eba1f4405f81fd046238040d38f02801700bc2f7837506da003405c808d00460a8c326800b002e009410784df05ba3c02012c00b0c9a0dd41b6800d0172023401e80250026013a00bc64d001a00f400b80330082013c02d40178016008c01d80230c9a0a8c6ba400b805e0db4006802315ba02e40ed800b0452066c2478423074e01da005c02f06da003405c802315ba17bc2db830503e607fc151864d007a025c02d8a01040609c40dc83af002e10cc0058179005600c66d080331e3d00ae1538e3108064102011c0230056003c03b402b804e01da005c00b1e35008e011809700b621b4101800d0bde161c2e581f30b6e0db405c827102060e3422180ad01be0efc065402380ee008c017836d001a02e40ed811f05520ce4196833724d60dd404682870bde161c10185cb055a09b41df801705aa108c5778b0310e615e410e86f700560b0c56982df097d00ae1b6800d06ea02e40468012804700bc1b6800d0172076c08f82a906a200aa006c077001a008c00f802680570d3411782bf17b1009e017802900de17bc2c3886d0026270a011c0770b96081410184fb053e051401185cb040e080c1de83bf0bde161c17f8225061e02dc212813f022a1dea011c02300ee00bc0508028804701dc2f7800d007200bc014806f0b9607fc10183af0b0e0a1c011821d17b209e40478c0f004e00c41108d4a804701dc2f7800d054600e401780290b9607fc10183af0b0e0a1c01140279cd201c46ef402380de2b4c16e883701fd0076017802900de17bc2c3804f00263a22006ceb500ee003400e85ef0b0e013c010d02b087600c411c802f005201bc2e581ff04060ebc009801b160a1d843a987c90c2a0a9c15588130efe07140ae80f30ac21b140698c45063a16240d4401d800a01dc00685ef0b0e40e46d2902d1ed6019c3424019805e00a403783990026006c0ce8efd00a63ca2006c5cb03fe080c1d7802f005217bc2c380870c62075475a800d003204f46d14019844238c2006c00d08de1f2c3b98da100c238c2006ce35028e3692004c0051dbe0614871400180ee00140008009003a009c01a802b0032008400680230062374a011c287000a01ec0119035000a1d743ef8bf7181e065c13c829701c10086002800100120074010802b0032008c7708dd5206e01ec01888431f3100d600280210056438400c802b00aa00340188075050e)) (q (ReplayFast.packedGroup 4 0x1c02e9251001a002400d8dc6801b36940098f228013057c00d8d88800f000c2f7800f058e00fc00e80db08ca006c0c24005800617bc00782c7007e00742328009000a000c2f7800f058e374c009918e8007002c2f7800700061edc1638073069e01a2001c00b000e000c056800d006e016c0fd81fd040e037406c80310076009a006c007007a013c3ea40078c9a002c001803903f6081c00881fd24f602f42324003805e001c03b8003001607f401f864d001a07ec00880e511be021c0138015003e124c81680211d69005601f864d0492009c024801f00323682008c0631636063a006c2070b95000e005802f0bde000c0828209002201ca001c077002a00f4001800d002e008c01d804e8047004c6d040178006047c0134015811e002c0fe823103f6081c0069251043a2f6434c8284801b00bc0378006800700bc1b6800300de0052001c08f000a002c01785ef001a02b4001817b002e071c58183af09522c6c036809503f607f426781ff01ba1d648a8848902f9005e002800d002e063c15c85770049005e017800d0bde000c0bd80ad001602ac0b5806d03fa099c06e86988007002c00b8003004610742118025031e02ac1e64025800a002c01785ef121a470426383790a4a0252011c005014e2c0a00bc02f0bde2f643e6911b0bde) (q (ReplayFast.packedGroup 2 0x195c46786c1024e13cc19882b70cf62bbc58186f7037a180a002c02f00060a04005809700b607f40028099062a001c1d386570369001e04b805b0006003c01340058016025c02d81fd000a000c017826d01520972002c00503a2172a002c0ad0bde0b1c0058003007e0874037808700ee07f40078231000a) (ReplayFast.packedGroup 1 0x400180450afd000e03b8003001e009c001800517b20a0c0178281001607f404c826d01520244179833d04060ef42f7807906da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33543 : (runProg 6 (evenMask 217) (s33543,get4 s33543 0) p33543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h52 h57 h67 h74 h77 h82 h85 h89 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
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
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s33543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7624,(R u1 Z3 1)⟩,⟨(R Z1010 u18 18),Z5260,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1932,Z6132,Z1932,Z1932⟩,⟨(R u113 Z2724 113),(R Z6917 u77 77),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3878,(R Z7759 u119 119),(R u1 Z212 1)⟩,⟨(R u82 Z1348 82),Z5514,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2074 112),(R Z6436 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2989,(R Z7057 u89 89),Z2989,Z2989⟩⟩,⟨⟨Z404,Z4902,(R (R Z7835 u52 52) u116 116),Z404⟩,⟨(R u32 Z1534 32),Z5702,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2240,Z6634,Z2240,Z2240⟩,⟨Z3163,(R (R (R Z7301 u52 52) u77 77) u116 116),Z3163,Z3163⟩⟩,⟨⟨Z671,Z5100,Z671,Z671⟩,⟨(R (R Z1736 u33 33) u50 50),Z5865,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2399,(R Z6784 u77 77),Z2399,Z2399⟩,⟨Z3385,(R (R (R Z7455 u52 52) u77 77) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R Z7700 u89 89),(R u1 Z42 1)⟩,⟨(R u21 Z1105 21),Z5286,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1966,Z6242,Z1966,Z1966⟩,⟨Z2776,(R (R Z6965 u52 52) u116 116),Z2776,Z2776⟩⟩,⟨⟨Z277,Z4576,(R (R Z7776 u52 52) u116 116),Z277⟩,⟨Z1404,Z5539,Z1404,Z1404⟩,⟨Z2131,(R (R Z6518 u89 89) u119 119),Z2131,Z2131⟩,⟨(R u51 Z3017 51),(R Z7081 u77 77),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z517,Z4932,Z517,Z517⟩,⟨(R u32 Z1577 32),Z5738,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2279 112),(R (R Z6672 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3210,(R Z7348 u89 89),Z3210,Z3210⟩⟩,⟨⟨Z740,Z5140,Z740,Z740⟩,⟨(R u51 Z1784 51),Z5990,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2434 112),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,(R (R (R Z7474 u52 52) u77 77) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3810,(R (R (R Z7718 u52 52) u89 89) u116 116),(R u1 Z103 1)⟩,⟨Z1191,Z5372,Z1191,Z1191⟩,⟨Z1999,(R Z6300 u77 77),Z1999,Z1999⟩,⟨(R u51 Z2804 51),Z6994,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z305,Z4767,Z7800,Z305⟩,⟨(R u96 Z1444 96),Z5576,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2179,Z6560,Z2179,Z2179⟩,⟨(R Z3051 u115 115),(R (R Z7131 u52 52) u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z548,Z5006,Z548,Z548⟩,⟨(R u32 Z1628 32),Z5782,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2315,(R Z6720 u89 89),Z2315,Z2315⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7377 u52 52) u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5177,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,Z6032,Z1848,Z1848⟩,⟨(R u112 Z2475 112),Z6851,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,(R (R Z7584 u89 89) u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z186,Z3858,(R Z7737 u119 119),Z186⟩,⟨(R u96 Z1235 96),Z5478,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),(R Z6338 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R Z7018 u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z342,Z4821,(R (R Z7818 u52 52) u116 116),Z342⟩,⟨Z1485,Z5634,Z1485,Z1485⟩,⟨Z2218,Z6602,Z2218,Z2218⟩,⟨(R (R Z3127 u53 53) u57 57),Z7153,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z600,Z5062,Z600,Z600⟩,⟨(R u96 Z1653 96),Z5815,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),(R (R Z6742 u52 52) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,(R (R Z7434 u77 77) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5225,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1901,(R (R Z6080 u52 52) u116 116),Z1901,Z1901⟩,⟨(R u113 Z2516 113),(R (R (R Z6870 u52 52) u116 116) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3561,Z7607,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7629 u119 119),(R u65 Z20 65)⟩,⟨(R u82 Z1018 82),Z5264,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1948,(R (R Z6146 u52 52) u116 116),Z1948,Z1948⟩,⟨Z2749,(R Z6928 u119 119),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7763 u119 119),(R u65 Z233 65)⟩,⟨Z1362,Z5521,Z1362,Z1362⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6446,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2994,(R (R Z7062 u52 52) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u10 Z470 10),Z4910,(R (R (R Z7839 u52 52) u116 116) u119 119),(R u10 Z470 10)⟩,⟨(R u96 Z1548 96),Z5707,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2247 48),Z6644,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3179,(R Z7306 u77 77),Z3179,Z3179⟩⟩,⟨⟨Z680,Z5107,Z680,Z680⟩,⟨Z1753,Z5879,Z1753,Z1753⟩,⟨(R u48 Z2405 48),(R (R Z6789 u77 77) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,(R Z7459 u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R Z7705 u89 89),(R u65 Z65 65)⟩,⟨(R u82 Z1138 82),Z5293,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1970,Z6262,Z1970,Z1970⟩,⟨Z2781,(R Z6982 u89 89),Z2781,Z2781⟩⟩,⟨⟨Z288,Z4733,(R (R Z7782 u52 52) u116 116),Z288⟩,⟨(R Z1409 u89 89),Z5558,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2136,(R Z6528 u89 89),Z2136,Z2136⟩,⟨Z3028,Z7102,Z3028,Z3028⟩⟩,⟨⟨Z522,Z4957,Z522,Z522⟩,⟨(R u32 Z1581 32),Z5744,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),Z6688,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3226,(R Z7352 u89 89),Z3226,Z3226⟩⟩,⟨⟨Z747,Z5145,Z747,Z747⟩,⟨(R (R Z1814 u67 67) u115 115),Z6002,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2456 48),(R Z6838 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3445,(R (R (R Z7478 u52 52) u77 77) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z150,Z3823,(R (R (R Z7722 u52 52) u89 89) u116 116),Z150⟩,⟨(R (R Z1198 u85 85) u119 119),Z5417,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2010,(R Z6310 u77 77),Z2010,Z2010⟩,⟨Z2864,Z7000,Z2864,Z2864⟩⟩,⟨⟨Z310,Z4774,(R (R Z7806 u52 52) u116 116),Z310⟩,⟨(R u96 Z1451 96),Z5581,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2186 u74 74),Z6568,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3077 u52 52),Z7137,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z557,Z5028,Z557,Z557⟩,⟨(R u32 Z1640 32),Z5796,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2326,Z6724,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7385 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5185,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1865 u116 116),(R Z6044 u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u112 Z2479 112),Z6858,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3517,(R (R Z7591 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3862,Z7745,(R Z190 u67 67)⟩,⟨(R u96 Z1242 96),Z5490,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R Z6348 u77 77),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,(R (R Z7022 u52 52) u116 116),Z2959,Z2959⟩⟩,⟨⟨(R Z349 u67 67),Z4848,(R (R Z7822 u52 52) u116 116),(R Z349 u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5659,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2226,Z6610,Z2226,Z2226⟩,⟨Z3133,(R (R (R Z7159 u52 52) u116 116) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z616,Z5067,Z616,Z616⟩,⟨(R u96 Z1657 96),Z5832,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2361 48),(R Z6764 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3335,(R (R Z7439 u77 77) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z953,Z5231,Z953,Z953⟩,⟨Z1911,Z6090,Z1911,Z1911⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z6874 u119 119),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,⟨Z3613,(R (R Z7612 u52 52) u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3668,(R (R (R Z7691 u52 52) u89 89) u116 116),(R u65 Z30 65)⟩,⟨(R u82 Z1029 82),Z5269,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1955,(R Z6154 u119 119),Z1955,Z1955⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6937 u77 77),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z261,Z4148,Z7768,Z261⟩,⟨Z1376,Z5529,Z1376,Z1376⟩,⟨Z2112,(R Z6498 u89 89),Z2112,Z2112⟩,⟨Z2998,(R (R Z7071 u77 77) u89 89),Z2998,Z2998⟩⟩,⟨⟨(R u10 Z475 10),Z4916,Z7847,(R u10 Z475 10)⟩,⟨(R u96 Z1558 96),Z5721,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),(R (R (R Z6657 u52 52) u116 116) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3184,(R (R Z7326 u52 52) u116 116),Z3184,Z3184⟩⟩,⟨⟨(R Z721 u77 77),Z5120,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1760,Z5951,Z1760,Z1760⟩,⟨(R u48 Z2410 48),Z6808,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3412,(R (R Z7464 u77 77) u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R Z7710 u89 89),(R u1 Z89 1)⟩,⟨Z1148,Z5304,Z1148,Z1148⟩,⟨Z1976,(R Z6278 u119 119),Z1976,Z1976⟩,⟨Z2785,(R (R (R Z6986 u52 52) u89 89) u116 116),Z2785,Z2785⟩⟩,⟨⟨Z294,Z4750,(R (R Z7786 u52 52) u116 116),Z294⟩,⟨(R u32 Z1419 32),Z5563,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2153,Z6538,Z2153,Z2153⟩,⟨Z3035,(R Z7120 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z532,Z4984,Z532,Z532⟩,⟨(R u96 Z1601 96),Z5748,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2304,(R Z6700 u119 119),Z2304,Z2304⟩,⟨Z3249,(R Z7358 u119 119),Z3249,Z3249⟩⟩,⟨⟨Z768,Z5156,Z768,Z768⟩,⟨Z1820,(R Z6014 u119 119),Z1820,Z1820⟩,⟨(R u48 Z2462 48),(R (R Z6842 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3451,(R (R Z7484 u77 77) u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3829,(R (R Z7727 u89 89) u119 119),Z161⟩,⟨(R u32 Z1210 32),Z5430,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,(R Z6322 u77 77),Z2021,Z2021⟩,⟨(R (R Z2888 u116 116) u119 119),Z7004,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨Z323,Z4798,Z7810,Z323⟩,⟨(R u96 Z1458 96),Z5585,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2193,(R (R Z6578 u52 52) u116 116),Z2193,Z2193⟩,⟨Z3101,(R Z7141 u119 119),Z3101,Z3101⟩⟩,⟨⟨(R Z563 u67 67),Z5051,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1645 96),Z5800,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2338,Z6730,Z2338,Z2338⟩,⟨Z3318,Z7389,Z3318,Z3318⟩⟩,⟨⟨(R u82 Z920 82),Z5192,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨(R u112 Z2483 112),Z6862,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3524,(R (R Z7599 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,Z7749,(R u1 Z195 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5501,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2058 112),Z6418,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7026 u52 52) u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4867,Z7826,Z354⟩,⟨(R u32 Z1520 32),Z5673,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,Z6618,Z2231,Z2231⟩,⟨Z3151,(R Z7163 u119 119),Z3151,Z3151⟩⟩,⟨⟨Z628,Z5071,Z628,Z628⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5837,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2376 112),Z6770,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,(R Z7445 u77 77),Z3351,Z3351⟩⟩,⟨⟨(R Z957 u17 17),Z5241,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1920,Z6100,Z1920,Z1920⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6881,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3617,Z7616,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3680,(R Z7696 u89 89),(R u1 Z36 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5278,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1959,Z6164,Z1959,Z1959⟩,⟨Z2770,(R Z6945 u77 77),Z2770,Z2770⟩⟩,⟨⟨Z267,Z4236,(R Z7772 u119 119),Z267⟩,⟨Z1385,Z5535,Z1385,Z1385⟩,⟨Z2122,(R Z6508 u89 89),Z2122,Z2122⟩,⟨Z3006,(R (R (R Z7076 u52 52) u77 77) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z4926,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u32 Z1573 32),Z5728,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2269 112),(R (R Z6664 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3201,(R Z7344 u89 89),Z3201,Z3201⟩⟩,⟨⟨Z736,Z5133,Z736,Z736⟩,⟨Z1765,Z5966,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z6829 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3424,(R Z7469 u77 77),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3761,(R (R Z7714 u89 89) u119 119),(R u1 Z99 1)⟩,⟨(R u21 Z1164 21),Z5309,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1990,Z6288,Z1990,Z1990⟩,⟨(R u51 Z2794 51),(R Z6990 u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨Z298,Z4757,(R Z7792 u119 119),Z298⟩,⟨(R u32 Z1430 32),Z5569,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z6552,Z2167,Z2167⟩,⟨(R Z3046 u115 115),(R (R Z7124 u89 89) u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z538 u9 9),Z4994,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1605 96),Z5760,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2310,Z6712,Z2310,Z2310⟩,⟨(R Z3261 u119 119),(R (R Z7364 u52 52) u116 116),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z773 u77 77),Z5164,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1843 u52 52),Z6022,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2471 48),Z6847,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3456,(R Z7578 u89 89),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z165,Z3847,(R Z7732 u89 89),Z165⟩,⟨(R u32 Z1219 32),Z5463,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),(R Z6330 u77 77),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2924 113),(R (R Z7010 u52 52) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z335,Z4812,(R Z7814 u119 119),Z335⟩,⟨(R u21 Z1477 21),Z5598,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2205,(R Z6586 u119 119),Z2205,Z2205⟩,⟨Z3108,(R (R Z7146 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨(R u10 Z568 10),Z5058,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1649 96),Z5810,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2345 u77 77),Z6738,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3323,(R (R (R Z7417 u52 52) u77 77) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u82 Z927 82),Z5217,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6072,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2507 113),Z6866,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3553,Z7603,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3872,(R (R (R Z7755 u52 52) u116 116) u119 119),(R u1 Z205 1)⟩,⟨Z1307,Z5506,Z1307,Z1307⟩,⟨(R u112 Z2067 112),(R (R Z6428 u52 52) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2984,(R Z7033 u119 119),Z2984,Z2984⟩⟩,⟨⟨Z378,Z4879,Z7831,Z378⟩,⟨(R u32 Z1530 32),Z5692,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z6626,Z2236,Z2236⟩,⟨Z3155,(R Z7169 u119 119),Z3155,Z3155⟩⟩,⟨⟨(R Z639 u9 9),Z5091,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1730,Z5857,Z1730,Z1730⟩,⟨(R u112 Z2386 112),Z6777,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3375,(R Z7451 u77 77),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5253,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1925,Z6118,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6893,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3632,(R (R Z7620 u52 52) u116 116),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,Z7626,(R u1 Z4 1)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5261,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1934,Z6134,Z1934,Z1934⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z6921 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3879,Z7760,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u82 Z1351 82),Z5518,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2076 112),Z6438,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2990,Z7058,Z2990,Z2990⟩⟩,⟨⟨Z405,Z4903,(R (R Z7836 u52 52) u116 116),Z405⟩,⟨(R u32 Z1535 32),Z5704,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2241,Z6636,Z2241,Z2241⟩,⟨Z3165,(R Z7302 u77 77),Z3165,Z3165⟩⟩,⟨⟨(R u10 Z676 10),Z5101,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5869,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2402 48),(R Z6786 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3388,(R Z7456 u77 77),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3704,(R (R Z7701 u89 89) u119 119),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1121 u18 18),Z5287,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1967,Z6244,Z1967,Z1967⟩,⟨Z2777,(R Z6967 u119 119),Z2777,Z2777⟩⟩,⟨⟨Z282,Z4620,Z7777,Z282⟩,⟨Z1406,Z5540,Z1406,Z1406⟩,⟨Z2133,(R (R Z6520 u89 89) u119 119),Z2133,Z2133⟩,⟨Z3018,(R Z7096 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z518,Z4936,Z518,Z518⟩,⟨(R u32 Z1578 32),Z5741,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),(R Z6676 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3211,(R (R Z7349 u89 89) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z741,Z5141,Z741,Z741⟩,⟨(R u51 Z1785 51),Z5992,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2435 112),(R Z6834 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,(R (R (R (R Z7475 u52 52) u77 77) u116 116) u119 119),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3813,(R (R (R (R Z7719 u52 52) u89 89) u116 116) u119 119),(R u1 Z104 1)⟩,⟨(R Z1195 u85 85),Z5389,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2002,(R (R Z6306 u77 77) u89 89),Z2002,Z2002⟩,⟨(R u51 Z2805 51),(R (R Z6995 u52 52) u116 116),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z306,Z4769,(R (R Z7803 u52 52) u116 116),Z306⟩,⟨(R u96 Z1445 96),Z5577,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,Z6562,Z2183,Z2183⟩,⟨Z3052,(R Z7133 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z550,Z5007,Z550,Z550⟩,⟨(R u32 Z1629 32),Z5785,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2316,Z6721,Z2316,Z2316⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7379 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5178,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1853,Z6038,Z1853,Z1853⟩,⟨(R u112 Z2476 112),Z6855,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,(R Z7586 u89 89),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z187,Z3859,Z7741,Z187⟩,⟨(R u96 Z1236 96),Z5480,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),(R Z6340 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2942 u89 89),Z7019,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z346,Z4822,(R (R (R Z7819 u52 52) u116 116) u119 119),Z346⟩,⟨(R u21 Z1486 21),Z5645,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2223,Z6604,Z2223,Z2223⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7154 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z5064,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1654 96),Z5816,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),Z6743,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,(R (R Z7435 u77 77) u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5227,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1905,Z6084,Z1905,Z1905⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R Z6871 u52 52) u116 116),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3572,(R Z7608 u119 119),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7688 u89 89),(R u65 Z21 65)⟩,⟨Z1021,Z5265,Z1021,Z1021⟩,⟨Z1951,(R (R Z6148 u52 52) u116 116),Z1951,Z1951⟩,⟨Z2750,(R Z6933 u77 77),Z2750,Z2750⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3886,(R Z7764 u119 119),(R (R Z244 u77 77) u85 85)⟩,⟨Z1371,Z5524,Z1371,Z1371⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6448,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2995,(R Z7064 u119 119),Z2995,Z2995⟩⟩,⟨⟨(R u10 Z471 10),Z4912,(R (R Z7842 u52 52) u116 116),(R u10 Z471 10)⟩,⟨(R u96 Z1549 96),Z5710,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2248 48),Z6648,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3180,(R Z7321 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z695,Z5110,Z695,Z695⟩,⟨Z1756,(R (R Z5930 u52 52) u116 116),Z1756,Z1756⟩,⟨(R u48 Z2406 48),(R Z6791 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3395,(R Z7460 u77 77),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3722,(R (R (R Z7706 u52 52) u89 89) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1139 82),Z5297,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1971,Z6268,Z1971,Z1971⟩,⟨Z2782,(R Z6983 u89 89),Z2782,Z2782⟩⟩,⟨⟨Z289,Z4738,(R (R (R Z7783 u52 52) u116 116) u119 119),Z289⟩,⟨(R Z1410 u89 89),Z5559,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2144,(R Z6530 u89 89),Z2144,Z2144⟩,⟨Z3029,Z7106,Z3029,Z3029⟩⟩,⟨⟨Z529,Z4965,Z529,Z529⟩,⟨(R u32 Z1582 32),Z5745,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),(R Z6694 u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3234,Z7355,Z3234,Z3234⟩⟩,⟨⟨Z748,Z5146,Z748,Z748⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6006 u52 52) u116 116),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),Z6839,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3446,(R (R Z7479 u77 77) u119 119),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z152,Z3826,(R (R Z7723 u89 89) u119 119),Z152⟩,⟨(R (R Z1200 u85 85) u119 119),Z5422,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z2014,(R Z6314 u77 77),Z2014,Z2014⟩,⟨(R Z2865 u52 52),Z7001,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z320,Z4775,(R (R Z7807 u52 52) u116 116),Z320⟩,⟨(R u96 Z1452 96),Z5582,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2187 u74 74),Z6570,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3078 u52 52),Z7138,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z559 u67 67),Z5030,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1642 32),Z5797,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2327,(R (R Z6725 u52 52) u116 116),Z2327,Z2327⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7386 u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5186,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1866,Z6050,Z1866,Z1866⟩,⟨(R u112 Z2480 112),(R Z6859 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,(R Z7593 u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3863,Z7746,(R Z191 u67 67)⟩,⟨(R u96 Z1244 96),Z5493,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),(R Z6408 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,(R (R (R Z7023 u52 52) u116 116) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R Z351 u67 67),Z4854,(R Z7823 u119 119),(R Z351 u67 67)⟩,⟨(R (R Z1516 u77 77) u85 85),Z5661,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2227,Z6612,Z2227,Z2227⟩,⟨Z3137,(R (R Z7160 u52 52) u116 116),Z3137,Z3137⟩⟩,⟨⟨(R Z617 u74 74),Z5068,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1658 96),Z5833,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2362 48),Z6766,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3337,(R (R (R Z7440 u77 77) u89 89) u119 119),Z3337,Z3337⟩⟩,⟨⟨(R u51 Z954 51),Z5235,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1912,Z6092,Z1912,Z1912⟩,⟨(R u113 Z2556 113),Z6875,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,Z7613,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R (R Z7693 u89 89) u119 119),(R u65 Z32 65)⟩,⟨(R Z1040 u116 116),Z5272,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1956,(R Z6156 u119 119),Z1956,Z1956⟩,⟨Z2763,(R (R (R Z6940 u52 52) u77 77) u116 116),Z2763,Z2763⟩⟩,⟨⟨Z262,Z4168,Z7769,Z262⟩,⟨Z1380,Z5530,Z1380,Z1380⟩,⟨Z2113,(R Z6502 u89 89),Z2113,Z2113⟩,⟨Z2999,(R Z7072 u77 77),Z2999,Z2999⟩⟩,⟨⟨(R u10 Z476 10),Z4920,(R Z7850 u119 119),(R u10 Z476 10)⟩,⟨(R u96 Z1559 96),Z5723,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2259 48),(R (R (R Z6658 u52 52) u116 116) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3189,Z7327,Z3189,Z3189⟩⟩,⟨⟨(R Z723 u74 74),Z5122,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1761,Z5954,Z1761,Z1761⟩,⟨(R u48 Z2411 48),Z6811,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3417,(R Z7465 u77 77),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7711 u89 89),(R u1 Z90 1)⟩,⟨(R u21 Z1160 21),Z5305,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1977,(R Z6280 u119 119),Z1977,Z1977⟩,⟨Z2786,(R Z6987 u89 89),Z2786,Z2786⟩⟩,⟨⟨Z295,Z4751,(R Z7787 u119 119),Z295⟩,⟨(R u32 Z1420 32),Z5564,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u10 Z2156 10),(R (R Z6546 u52 52) u116 116),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3037,(R Z7121 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R Z533 u9 9),Z4985,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1602 96),Z5749,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2305,Z6702,Z2305,Z2305⟩,⟨Z3250,Z7360,Z3250,Z3250⟩⟩,⟨⟨Z769,Z5160,Z769,Z769⟩,⟨Z1822,(R Z6016 u119 119),Z1822,Z1822⟩,⟨(R u48 Z2466 48),(R Z6844 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3452,(R (R Z7485 u77 77) u119 119),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3830,(R (R Z7728 u89 89) u119 119),Z162⟩,⟨(R u32 Z1215 32),Z5453,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2024 u119 119),(R Z6324 u77 77),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7005 u119 119),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z326,Z4799,Z7811,Z326⟩,⟨Z1466,Z5586,Z1466,Z1466⟩,⟨Z2202,(R (R Z6579 u52 52) u116 116),Z2202,Z2202⟩,⟨(R Z3103 u116 116),Z7142,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z564 u67 67),Z5053,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1646 96),Z5801,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2342,Z6732,Z2342,Z2342⟩,⟨Z3319,(R (R Z7412 u77 77) u89 89),Z3319,Z3319⟩⟩,⟨⟨(R u82 Z921 82),Z5203,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1873,Z6064,Z1873,Z1873⟩,⟨(R u112 Z2484 112),(R (R Z6863 u52 52) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3525,Z7600,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3869,(R Z7750 u119 119),(R u1 Z199 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5502,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),Z6420,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2978,(R Z7027 u119 119),Z2978,Z2978⟩⟩,⟨⟨Z360,Z4868,(R Z7828 u119 119),Z360⟩,⟨(R u32 Z1521 32),Z5674,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z6620,Z2232,Z2232⟩,⟨Z3152,Z7165,Z3152,Z3152⟩⟩,⟨⟨Z632,Z5072,Z632,Z632⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5846,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),Z6772,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,(R Z7446 u77 77),Z3352,Z3352⟩⟩,⟨⟨Z967,Z5242,Z967,Z967⟩,⟨Z1922,Z6106,Z1922,Z1922⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6886 u77 77),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3618,Z7617,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3684,(R Z7697 u89 89),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5280,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1960,Z6166,Z1960,Z1960⟩,⟨Z2771,(R Z6960 u89 89),Z2771,Z2771⟩⟩,⟨⟨Z270,Z4384,Z7773,Z270⟩,⟨Z1394,Z5536,Z1394,Z1394⟩,⟨Z2125,(R (R (R Z6510 u52 52) u89 89) u116 116),Z2125,Z2125⟩,⟨(R u51 Z3007 51),(R Z7077 u77 77),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z4929,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u32 Z1574 32),Z5730,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),(R (R Z6666 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3206,(R Z7345 u89 89),Z3206,Z3206⟩⟩,⟨⟨Z737,Z5137,Z737,Z737⟩,⟨Z1770,(R Z5970 u77 77),Z1770,Z1770⟩,⟨(R u112 Z2431 112),(R Z6830 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3427,(R (R Z7470 u77 77) u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R Z7715 u89 89),(R u1 Z100 1)⟩,⟨Z1167,Z5310,Z1167,Z1167⟩,⟨Z1993,Z6290,Z1993,Z1993⟩,⟨Z2795,(R Z6991 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z299,Z4760,(R Z7793 u119 119),Z299⟩,⟨(R u32 Z1431 32),Z5570,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,(R Z6554 u119 119),Z2168,Z2168⟩,⟨(R Z3047 u115 115),Z7128,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z539,Z5001,Z539,Z539⟩,⟨(R u96 Z1606 96),Z5764,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2312,Z6713,Z2312,Z2312⟩,⟨(R Z3262 u119 119),(R (R Z7371 u52 52) u116 116),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z774 u77 77),Z5167,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1844 u52 52),Z6026,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2472 112),Z6848,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3460,(R Z7579 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z180,Z3848,Z7733,Z180⟩,⟨(R u32 Z1221 32),Z5472,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2028 u119 119),(R Z6332 u77 77),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2927 113),(R Z7012 u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z336,Z4814,Z7815,Z336⟩,⟨(R u21 Z1480 21),Z5601,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2214,Z6590,Z2214,Z2214⟩,⟨Z3109,Z7147,Z3109,Z3109⟩⟩,⟨⟨(R u10 Z569 10),Z5059,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨(R u96 Z1650 96),Z5811,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2346 u77 77),Z6739,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3324,(R Z7418 u77 77),Z3324,Z3324⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5221,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6074,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2508 113),Z6867,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3557,Z7604,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3873,(R (R Z7756 u52 52) u116 116),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u10 Z1310 10),Z5507,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u112 Z2070 112),Z6430,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2985,Z7034,Z2985,Z2985⟩⟩,⟨⟨Z379,Z4898,Z7832,Z379⟩,⟨(R u32 Z1531 32),Z5697,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2237,Z6628,Z2237,Z2237⟩,⟨Z3156,(R Z7294 u77 77),Z3156,Z3156⟩⟩,⟨⟨(R Z640 u9 9),Z5093,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5859,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z6778,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3378,(R Z7452 u77 77),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5257,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1927,Z6120,Z1927,Z1927⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6894,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3635,(R (R Z7621 u52 52) u116 116),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R Z7627 u119 119),(R u1 Z8 1)⟩,⟨(R u82 Z1016 82),Z5262,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1936,Z6138,Z1936,Z1936⟩,⟨Z2734,Z6922,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),Z3880,Z7761,(R u65 Z221 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5519,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨Z2991,Z7059,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4904,(R (R (R Z7837 u52 52) u116 116) u119 119),(R u65 Z447 65)⟩,⟨(R u96 Z1546 96),Z5705,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2242,(R Z6638 u119 119),Z2242,Z2242⟩,⟨Z3175,(R (R Z7303 u77 77) u119 119),Z3175,Z3175⟩⟩,⟨⟨(R u10 Z677 10),Z5104,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1749,Z5870,Z1749,Z1749⟩,⟨(R u48 Z2403 48),(R (R (R Z6787 u52 52) u77 77) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3392,(R (R Z7457 u77 77) u119 119),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3706,(R Z7702 u89 89),(R u65 Z62 65)⟩,⟨(R u82 Z1133 82),Z5288,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1968,(R Z6250 u89 89),Z1968,Z1968⟩,⟨Z2778,Z6968,Z2778,Z2778⟩⟩,⟨⟨Z283,Z4652,(R Z7778 u119 119),Z283⟩,⟨(R Z1407 u89 89),Z5541,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2134,(R Z6524 u89 89),Z2134,Z2134⟩,⟨(R u51 Z3019 51),Z7097,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z519,Z4953,Z519,Z519⟩,⟨(R u32 Z1579 32),Z5742,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),Z6680,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3222,(R Z7350 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z742,Z5143,Z742,Z742⟩,⟨Z1796,Z5994,Z1796,Z1796⟩,⟨(R u112 Z2436 112),(R (R Z6835 u89 89) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,(R (R (R Z7476 u52 52) u77 77) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R (R (R Z7720 u52 52) u89 89) u116 116),Z141⟩,⟨(R (R Z1196 u85 85) u119 119),Z5411,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2004,(R (R Z6307 u77 77) u89 89),Z2004,Z2004⟩,⟨Z2807,(R Z6997 u119 119),Z2807,Z2807⟩⟩,⟨⟨Z308,Z4772,(R (R (R Z7804 u52 52) u116 116) u119 119),Z308⟩,⟨(R u96 Z1446 96),Z5579,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2184 u74 74),Z6564,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3068,Z7135,Z3068,Z3068⟩⟩,⟨⟨Z551,Z5011,Z551,Z551⟩,⟨(R u32 Z1633 32),Z5792,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2318,Z6722,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7383 u52 52) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5183,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1857,Z6040,Z1857,Z1857⟩,⟨(R u112 Z2477 112),Z6856,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,(R Z7587 u89 89),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3860,(R (R Z7742 u52 52) u116 116),(R Z188 u67 67)⟩,⟨(R u96 Z1238 96),Z5484,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),(R Z6344 u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,Z7020,Z2946,Z2946⟩⟩,⟨⟨(R Z347 u67 67),Z4825,(R (R Z7820 u52 52) u116 116),(R Z347 u67 67)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5649,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2224,(R (R Z6606 u52 52) u116 116),Z2224,Z2224⟩,⟨(R (R Z3131 u53 53) u57 57),Z7155,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z613 u74 74),Z5065,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1655 96),Z5830,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),(R Z6744 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,(R (R Z7436 u77 77) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z936,Z5228,Z936,Z936⟩,⟨Z1906,(R Z6086 u119 119),Z1906,Z1906⟩,⟨(R u113 Z2553 113),(R (R Z6872 u52 52) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3578,Z7609,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7689 u89 89),(R u65 Z23 65)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨Z1953,Z6150,Z1953,Z1953⟩,⟨Z2754,(R (R Z6935 u77 77) u89 89),Z2754,Z2754⟩⟩,⟨⟨Z247,Z4100,(R Z7765 u119 119),Z247⟩,⟨Z1374,Z5526,Z1374,Z1374⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6494 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2996,Z7066,Z2996,Z2996⟩⟩,⟨⟨(R u10 Z472 10),Z4913,(R Z7844 u119 119),(R u10 Z472 10)⟩,⟨(R u96 Z1556 96),Z5712,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2249 48),Z6652,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,Z7322,Z3181,Z3181⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5114,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1757,Z5946,Z1757,Z1757⟩,⟨(R u48 Z2407 48),(R Z6792 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,(R (R (R Z7462 u52 52) u77 77) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R (R Z7708 u89 89) u119 119),(R u65 Z68 65)⟩,⟨(R u82 Z1140 82),Z5298,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1972,(R (R Z6270 u52 52) u116 116),Z1972,Z1972⟩,⟨Z2783,(R Z6984 u89 89),Z2783,Z2783⟩⟩,⟨⟨Z292,Z4742,(R (R Z7784 u52 52) u116 116),Z292⟩,⟨Z1411,Z5561,Z1411,Z1411⟩,⟨(R u10 Z2145 10),(R Z6532 u89 89),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3031,(R Z7118 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z530,Z4971,Z530,Z530⟩,⟨(R u96 Z1599 96),Z5746,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R Z6696 u119 119),Z2295,Z2295⟩,⟨Z3235,(R (R Z7356 u52 52) u116 116),Z3235,Z3235⟩⟩,⟨⟨Z749,Z5147,Z749,Z749⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6008 u52 52) u116 116),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),Z6840,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3447,(R Z7480 u77 77),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z158,Z3827,(R Z7725 u89 89),Z158⟩,⟨(R u32 Z1203 32),Z5423,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2016,(R Z6318 u77 77),Z2016,Z2016⟩,⟨(R Z2866 u52 52),Z7002,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z321,Z4779,(R Z7808 u119 119),Z321⟩,⟨(R u96 Z1456 96),Z5583,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2188 u74 74),Z6574,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3081,(R (R Z7139 u52 52) u116 116),Z3081,Z3081⟩⟩,⟨⟨(R Z560 u67 67),Z5048,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1643 96),Z5798,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2332,(R Z6727 u119 119),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7387 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5189,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1869 u116 116),Z6052,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2481 112),Z6860,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,Z7595,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3864,Z7747,(R Z192 u67 67)⟩,⟨(R u96 Z1245 96),Z5498,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),Z6412,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,(R (R Z7024 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u67 67),Z4858,Z7824,(R Z352 u67 67)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5662,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2229,(R Z6614 u119 119),Z2229,Z2229⟩,⟨Z3139,(R (R Z7161 u52 52) u116 116),Z3139,Z3139⟩⟩,⟨⟨Z621,Z5069,Z621,Z621⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5834,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),(R Z6768 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,(R (R Z7442 u77 77) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u51 Z955 51),Z5236,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1918,Z6096,Z1918,Z1918⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6877,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3615,(R Z7614 u119 119),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3675,(R Z7694 u89 89),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u21 Z1044 21),Z5276,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1957,Z6158,Z1957,Z1957⟩,⟨Z2764,(R Z6941 u77 77),Z2764,Z2764⟩⟩,⟨⟨Z263,Z4172,(R (R Z7770 u52 52) u116 116),Z263⟩,⟨Z1381,Z5531,Z1381,Z1381⟩,⟨Z2116,(R Z6504 u89 89),Z2116,Z2116⟩,⟨(R u51 Z3004 51),(R Z7073 u77 77),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u10 Z477 10),Z4923,(R Z7851 u119 119),(R u10 Z477 10)⟩,⟨(R u96 Z1560 96),Z5724,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2260 48),(R (R (R Z6659 u52 52) u116 116) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3190,(R Z7328 u119 119),Z3190,Z3190⟩⟩,⟨⟨Z724,Z5126,Z724,Z724⟩,⟨Z1762,Z5956,Z1762,Z1762⟩,⟨(R u112 Z2428 112),(R (R Z6812 u52 52) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3418,(R Z7467 u77 77),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R (R (R Z7712 u52 52) u89 89) u116 116),(R u1 Z91 1)⟩,⟨(R u21 Z1161 21),Z5306,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1988,Z6284,Z1988,Z1988⟩,⟨(R u51 Z2792 51),(R (R Z6988 u89 89) u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨Z296,Z4754,Z7788,Z296⟩,⟨(R u32 Z1425 32),Z5565,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,(R (R Z6548 u52 52) u116 116),Z2164,Z2164⟩,⟨Z3041,(R (R (R Z7122 u52 52) u89 89) u116 116),Z3041,Z3041⟩⟩,⟨⟨(R Z534 u9 9),Z4986,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1603 96),Z5750,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,Z6704,Z2306,Z2306⟩,⟨(R Z3258 u119 119),Z7361,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z771 u77 77),Z5161,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨(R u48 Z2467 48),Z6845,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3454,(R Z7487 u77 77),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z163,Z3831,(R (R Z7729 u89 89) u119 119),Z163⟩,⟨(R u32 Z1216 32),Z5455,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2025,(R (R (R Z6326 u52 52) u77 77) u116 116),Z2025,Z2025⟩,⟨(R Z2892 u116 116),Z7007,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z329,Z4802,(R Z7812 u119 119),Z329⟩,⟨(R u21 Z1474 21),Z5592,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2203,(R (R Z6580 u52 52) u116 116),Z2203,Z2203⟩,⟨(R Z3104 u116 116),Z7144,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z565,Z5054,Z565,Z565⟩,⟨(R u96 Z1647 96),Z5807,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2343 u77 77),Z6735,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3321,(R Z7413 u77 77),Z3321,Z3321⟩⟩,⟨⟨(R u82 Z922 82),Z5211,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6066,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z6864,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3528,(R Z7601 u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3870,Z7753,(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5503,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6422,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,Z7030,Z2979,Z2979⟩⟩,⟨⟨Z372,Z4875,(R Z7829 u119 119),Z372⟩,⟨(R u32 Z1522 32),Z5679,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2233,Z6622,Z2233,Z2233⟩,⟨Z3153,Z7166,Z3153,Z3153⟩⟩,⟨⟨Z633,Z5077,Z633,Z633⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u112 Z2378 112),(R (R Z6773 u52 52) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3359,(R (R (R Z7447 u52 52) u77 77) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5247,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1923,(R Z6110 u77 77),Z1923,Z1923⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6891,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3619,(R (R Z7618 u52 52) u116 116),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7698 u89 89),(R u1 Z39 1)⟩,⟨Z1095,Z5281,Z1095,Z1095⟩,⟨Z1962,Z6168,Z1962,Z1962⟩,⟨Z2774,Z6962,Z2774,Z2774⟩⟩,⟨⟨Z272,Z4512,Z7774,Z272⟩,⟨Z1395,Z5537,Z1395,Z1395⟩,⟨Z2128,(R (R (R Z6512 u52 52) u89 89) u116 116),Z2128,Z2128⟩,⟨(R u51 Z3008 51),(R (R Z7078 u77 77) u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z4930,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u32 Z1575 32),Z5731,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2274 112),(R (R Z6668 u52 52) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,(R Z7346 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z738,Z5138,Z738,Z738⟩,⟨(R u51 Z1773 51),Z5978,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2432 112),(R Z6831 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3430,(R Z7471 u77 77),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R Z7716 u89 89),(R u1 Z101 1)⟩,⟨Z1173,Z5362,Z1173,Z1173⟩,⟨Z1996,Z6292,Z1996,Z1996⟩,⟨Z2796,Z6992,Z2796,Z2796⟩⟩,⟨⟨Z300,Z4761,Z7795,Z300⟩,⟨(R u32 Z1432 32),Z5571,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,(R Z6556 u119 119),Z2170,Z2170⟩,⟨(R Z3049 u115 115),Z7129,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z541,Z5003,Z541,Z541⟩,⟨(R u96 Z1607 96),Z5767,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2313,Z6715,Z2313,Z2313⟩,⟨Z3264,Z7374,Z3264,Z3264⟩⟩,⟨⟨Z775,Z5171,Z775,Z775⟩,⟨Z1845,Z6028,Z1845,Z1845⟩,⟨(R u112 Z2473 112),Z6849,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3465,(R Z7580 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z181,Z3849,(R (R Z7735 u52 52) u116 116),Z181⟩,⟨(R u96 Z1229 96),Z5476,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2029 u119 119),(R (R Z6334 u77 77) u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u113 Z2930 113),Z7013,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z340,Z4816,Z7816,Z340⟩,⟨(R u21 Z1483 21),Z5603,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2215,Z6592,Z2215,Z2215⟩,⟨Z3115,(R Z7148 u119 119),Z3115,Z3115⟩⟩,⟨⟨(R u10 Z580 10),Z5060,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u96 Z1651 96),Z5813,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2347 u77 77),Z6740,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3325,(R (R Z7419 u77 77) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5223,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1899,Z6076,Z1899,Z1899⟩,⟨(R u113 Z2509 113),Z6868,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3559,Z7605,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3874,(R (R Z7757 u52 52) u116 116),(R u1 Z207 1)⟩,⟨(R u10 Z1313 10),Z5508,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u112 Z2071 112),Z6432,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2986,Z7035,Z2986,Z2986⟩⟩,⟨⟨Z380,Z4900,(R (R (R Z7833 u52 52) u116 116) u119 119),Z380⟩,⟨(R u32 Z1532 32),Z5700,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2238,(R (R Z6630 u52 52) u116 116),Z2238,Z2238⟩,⟨Z3157,(R (R Z7296 u77 77) u89 89),Z3157,Z3157⟩⟩,⟨⟨(R Z643 u9 9),Z5095,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R Z1734 u33 33),Z5860,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2388 112),(R Z6780 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3380,(R Z7453 u77 77),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5258,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1930,(R Z6126 u89 89),Z1930,Z1930⟩,⟨(R u113 Z2712 113),(R (R Z6895 u52 52) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3637,(R (R Z7622 u52 52) u116 116),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3660,(R Z7628 u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u82 Z1017 82),Z5263,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1943,Z6142,Z1943,Z1943⟩,⟨Z2748,(R (R Z6926 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7762,(R u65 Z227 65)⟩,⟨Z1360,Z5520,Z1360,Z1360⟩,⟨(R (R Z2105 u9 9) u33 33),Z6444,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2993,Z7060,Z2993,Z2993⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u89 89),Z4908,(R (R (R Z7838 u52 52) u116 116) u119 119),(R (R (R Z455 u74 74) u77 77) u89 89)⟩,⟨(R u96 Z1547 96),Z5706,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2243 48),(R Z6640 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3176,(R Z7304 u77 77),Z3176,Z3176⟩⟩,⟨⟨(R u10 Z678 10),Z5106,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1750,Z5871,Z1750,Z1750⟩,⟨(R u48 Z2404 48),(R Z6788 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,(R Z7458 u77 77),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3716,(R Z7704 u89 89),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1134 82),Z5291,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1969,(R Z6252 u89 89),Z1969,Z1969⟩,⟨Z2780,Z6969,Z2780,Z2780⟩⟩,⟨⟨Z287,Z4720,Z7781,Z287⟩,⟨(R Z1408 u89 89),Z5543,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2135,(R Z6526 u89 89),Z2135,Z2135⟩,⟨Z3026,(R (R Z7101 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨Z520,Z4955,Z520,Z520⟩,⟨(R u32 Z1580 32),Z5743,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),Z6684,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3225,(R Z7351 u89 89),Z3225,Z3225⟩⟩,⟨⟨Z743,Z5144,Z743,Z743⟩,⟨(R Z1812 u115 115),Z5998,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2437 112),(R Z6837 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,(R (R (R Z7477 u52 52) u77 77) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z146,Z3817,(R (R (R Z7721 u52 52) u89 89) u116 116),Z146⟩,⟨(R (R Z1197 u85 85) u119 119),Z5414,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2007,(R (R Z6308 u77 77) u89 89),Z2007,Z2007⟩,⟨Z2856,Z6999,Z2856,Z2856⟩⟩,⟨⟨Z309,Z4773,(R (R Z7805 u52 52) u116 116),Z309⟩,⟨(R u96 Z1450 96),Z5580,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2185 u74 74),Z6566,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3075,Z7136,Z3075,Z3075⟩⟩,⟨⟨Z554,Z5022,Z554,Z554⟩,⟨(R u32 Z1636 32),Z5795,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2319,Z6723,Z2319,Z2319⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7384 u52 52) u116 116) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5184,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1859,(R Z6042 u77 77),Z1859,Z1859⟩,⟨(R u112 Z2478 112),(R (R Z6857 u52 52) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3515,Z7589,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3861,(R Z7744 u119 119),(R Z189 u67 67)⟩,⟨(R u96 Z1241 96),Z5487,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),(R Z6346 u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2958,Z7021,Z2958,Z2958⟩⟩,⟨⟨(R Z348 u67 67),Z4831,(R (R Z7821 u52 52) u116 116),(R Z348 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5658,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2225,(R (R Z6608 u52 52) u116 116),Z2225,Z2225⟩,⟨Z3132,(R (R Z7158 u52 52) u116 116),Z3132,Z3132⟩⟩,⟨⟨(R Z614 u74 74),Z5066,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1656 96),Z5831,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2360 48),Z6746,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3333,(R (R (R (R Z7438 u52 52) u77 77) u89 89) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z941,Z5230,Z941,Z941⟩,⟨Z1907,(R Z6088 u119 119),Z1907,Z1907⟩,⟨(R u113 Z2554 113),(R (R Z6873 u52 52) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3579,Z7610,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7690 u89 89),(R u65 Z28 65)⟩,⟨(R u82 Z1027 82),Z5267,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1954,Z6152,Z1954,Z1954⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6936 u77 77),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z249,Z4124,Z7767,Z249⟩,⟨Z1375,Z5528,Z1375,Z1375⟩,⟨Z2110,(R Z6496 u89 89),Z2110,Z2110⟩,⟨Z2997,(R Z7069 u77 77),Z2997,Z2997⟩⟩,⟨⟨(R u10 Z473 10),Z4914,(R Z7845 u119 119),(R u10 Z473 10)⟩,⟨(R u96 Z1557 96),Z5720,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),(R (R Z6656 u52 52) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3182,Z7323,Z3182,Z3182⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5116,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨Z1759,Z5950,Z1759,Z1759⟩,⟨(R u48 Z2408 48),(R Z6807 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3399,(R Z7463 u77 77),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3739,(R Z7709 u89 89),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1145 u85 85),Z5303,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1974,(R (R Z6272 u52 52) u116 116),Z1974,Z1974⟩,⟨Z2784,(R Z6985 u89 89),Z2784,Z2784⟩⟩,⟨⟨Z293,Z4745,(R (R Z7785 u52 52) u116 116),Z293⟩,⟨(R Z1412 u89 89),Z5562,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u10 Z2146 10),Z6534,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3032,(R Z7119 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z531,Z4979,Z531,Z531⟩,⟨(R u96 Z1600 96),Z5747,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2301,(R Z6698 u119 119),Z2301,Z2301⟩,⟨Z3236,Z7357,Z3236,Z3236⟩⟩,⟨⟨Z767,Z5152,Z767,Z767⟩,⟨Z1818,Z6010,Z1818,Z1818⟩,⟨(R u48 Z2461 48),Z6841,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3449,(R Z7482 u77 77),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z159,Z3828,(R Z7726 u89 89),Z159⟩,⟨(R u32 Z1209 32),Z5427,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2018,(R Z6320 u77 77),Z2018,Z2018⟩,⟨(R (R Z2887 u116 116) u119 119),(R (R Z7003 u52 52) u116 116),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨Z322,Z4783,Z7809,Z322⟩,⟨(R u96 Z1457 96),Z5584,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,(R (R Z6577 u52 52) u116 116),Z2189,Z2189⟩,⟨Z3082,Z7140,Z3082,Z3082⟩⟩,⟨⟨(R Z562 u67 67),Z5050,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1644 96),Z5799,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2333,Z6729,Z2333,Z2333⟩,⟨Z3317,(R Z7388 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5191,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1870 u116 116),(R Z6058 u89 89),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u112 Z2482 112),Z6861,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3522,Z7598,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z194,Z3866,(R (R Z7748 u52 52) u116 116),Z194⟩,⟨(R u96 Z1247 96),Z5499,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),Z6414,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7025 u52 52) u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z353,Z4860,Z7825,Z353⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5671,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2230,(R Z6616 u119 119),Z2230,Z2230⟩,⟨Z3145,(R (R Z7162 u52 52) u116 116),Z3145,Z3145⟩⟩,⟨⟨Z622,Z5070,Z622,Z622⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5836,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2375 112),Z6769,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,(R Z7444 u77 77),Z3341,Z3341⟩⟩,⟨⟨(R u51 Z956 51),Z5240,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1919,Z6098,Z1919,Z1919⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z6879 u119 119),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3616,Z7615,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3679,(R Z7695 u89 89),Z35⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5277,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1958,Z6160,Z1958,Z1958⟩,⟨Z2769,(R (R Z6942 u77 77) u119 119),Z2769,Z2769⟩⟩,⟨⟨Z264,Z4212,Z7771,Z264⟩,⟨Z1383,Z5534,Z1383,Z1383⟩,⟨Z2121,(R Z6506 u89 89),Z2121,Z2121⟩,⟨Z3005,(R Z7075 u77 77),Z3005,Z3005⟩⟩,⟨⟨(R u10 Z478 10),Z4924,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1561 96),Z5727,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z6660 u52 52) u116 116) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3193,(R Z7343 u89 89),Z3193,Z3193⟩⟩,⟨⟨Z735,Z5127,Z735,Z735⟩,⟨Z1763,Z5958,Z1763,Z1763⟩,⟨(R u112 Z2429 112),Z6816,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3420,(R (R (R Z7468 u52 52) u77 77) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z7713 u89 89),(R u1 Z92 1)⟩,⟨(R u21 Z1163 21),Z5307,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1989,Z6286,Z1989,Z1989⟩,⟨(R u51 Z2793 51),(R Z6989 u89 89),(R u51 Z2793 51),(R u51 Z2793 51)⟩⟩,⟨⟨Z297,Z4755,(R Z7791 u119 119),Z297⟩,⟨(R u32 Z1426 32),Z5568,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2165,Z6550,Z2165,Z2165⟩,⟨Z3044,(R Z7123 u89 89),Z3044,Z3044⟩⟩,⟨⟨(R Z536 u9 9),Z4991,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1604 96),Z5752,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2308,Z6708,Z2308,Z2308⟩,⟨Z3260,Z7362,Z3260,Z3260⟩⟩,⟨⟨(R Z772 u77 77),Z5163,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1833,Z6020,Z1833,Z1833⟩,⟨(R u48 Z2468 48),Z6846,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3455,(R Z7488 u77 77),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z164,Z3842,(R Z7731 u89 89),Z164⟩,⟨(R u32 Z1218 32),Z5459,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2026 u119 119),(R (R (R Z6328 u52 52) u77 77) u116 116),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u113 Z2921 113),Z7008,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z330,Z4805,(R Z7813 u119 119),Z330⟩,⟨Z1476,Z5597,Z1476,Z1476⟩,⟨Z2204,Z6582,Z2204,Z2204⟩,⟨Z3105,Z7145,Z3105,Z3105⟩⟩,⟨⟨(R u10 Z567 10),Z5057,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1648 96),Z5809,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2344 u77 77),(R Z6737 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3322,(R Z7414 u77 77),Z3322,Z3322⟩⟩,⟨⟨(R u82 Z926 82),Z5213,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6070,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z6865 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3538,Z7602,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3871,(R (R Z7754 u52 52) u116 116),(R u1 Z201 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5505,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6424,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2982,(R Z7032 u119 119),Z2982,Z2982⟩⟩,⟨⟨Z377,Z4878,Z7830,Z377⟩,⟨(R u32 Z1523 32),Z5681,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2235,Z6624,Z2235,Z2235⟩,⟨Z3154,(R Z7168 u119 119),Z3154,Z3154⟩⟩,⟨⟨Z634,Z5083,Z634,Z634⟩,⟨Z1723,Z5854,Z1723,Z1723⟩,⟨(R u112 Z2385 112),(R Z6775 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3372,(R (R Z7449 u77 77) u119 119),Z3372,Z3372⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5250,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1924,(R Z6112 u77 77),Z1924,Z1924⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6892,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3620,(R (R (R Z7619 u52 52) u116 116) u119 119),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3701,(R (R (R Z7699 u52 52) u89 89) u116 116),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1098 21),Z5283,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1963,(R Z6236 u77 77),Z1963,Z1963⟩,⟨Z2775,Z6964,Z2775,Z2775⟩⟩,⟨⟨Z276,Z4560,Z7775,Z276⟩,⟨Z1403,Z5538,Z1403,Z1403⟩,⟨Z2130,(R Z6516 u89 89),Z2130,Z2130⟩,⟨Z3009,(R Z7079 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z512,Z4931,Z512,Z512⟩,⟨(R u32 Z1576 32),Z5733,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2275 112),(R (R Z6670 u52 52) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3208,(R (R (R Z7347 u52 52) u89 89) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z739,Z5139,Z739,Z739⟩,⟨(R u51 Z1775 51),(R Z5986 u89 89),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2433 112),(R Z6832 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3432,(R Z7473 u77 77),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R Z7717 u89 89),(R u1 Z102 1)⟩,⟨Z1180,Z5368,Z1180,Z1180⟩,⟨Z1997,(R Z6298 u77 77),Z1997,Z1997⟩,⟨Z2797,Z6993,Z2797,Z2797⟩⟩,⟨⟨Z302,Z4763,(R (R Z7797 u52 52) u116 116),Z302⟩,⟨(R u96 Z1440 96),Z5574,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z6558,Z2176,Z2176⟩,⟨(R Z3050 u115 115),Z7130,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z542,Z5005,Z542,Z542⟩,⟨(R u96 Z1608 96),Z5781,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2314,Z6718,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7375,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z777,Z5173,Z777,Z777⟩,⟨Z1846,Z6030,Z1846,Z1846⟩,⟨(R u112 Z2474 112),(R (R Z6850 u52 52) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3467,(R (R (R Z7582 u52 52) u89 89) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3854,Z7736,Z185⟩,⟨(R u96 Z1232 96),Z5477,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),(R (R Z6336 u77 77) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R (R Z7016 u52 52) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z341,Z4817,Z7817,Z341⟩,⟨(R u21 Z1484 21),Z5624,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2217,Z6594,Z2217,Z2217⟩,⟨Z3121,(R (R Z7152 u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨Z590,Z5061,Z590,Z590⟩,⟨(R u96 Z1652 96),Z5814,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),Z6741,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,(R Z7421 u77 77),Z3326,Z3326⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5224,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1900,(R (R Z6078 u52 52) u116 116),Z1900,Z1900⟩,⟨(R u113 Z2515 113),(R (R Z6869 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3560,(R (R Z7606 u52 52) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3875,(R (R Z7758 u52 52) u116 116),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u10 Z1317 10),Z5510,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u112 Z2073 112),(R Z6434 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z7055,Z2988,Z2988⟩⟩,⟨⟨Z403,Z4901,(R (R Z7834 u52 52) u116 116),Z403⟩,⟨(R u32 Z1533 32),Z5701,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2239,(R (R Z6632 u52 52) u116 116),Z2239,Z2239⟩,⟨Z3158,(R Z7298 u77 77),Z3158,Z3158⟩⟩,⟨⟨(R Z644 u9 9),Z5097,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5864,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R Z6783 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,(R Z7454 u77 77),Z3384,Z3384⟩⟩,⟨⟨Z989,Z5259,Z989,Z989⟩,⟨Z1931,Z6130,Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z6898,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3639,(R Z7623 u119 119),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33543 ok33543)
