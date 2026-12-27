import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s39207 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3490145) (lf 945866983428735050) (lf 1204363)) (node (lf 7583703057) (lf 9371927866530652176424) (lf 7583703057) (lf 7583703057)) (node (lf 1062970472298815690) (lf 141303217225838) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175145129) (lf 1126015364691345490) (lf 16175145129) (lf 16175145129))) (node (node (lf 114910844559497) (lf 7822230214356251344912) (lf 9076897053841562697766) (lf 114910844559497)) (node (lf 105015642841255) (lf 8855274923874838855732) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033618231379) (lf 141300801503306) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867093) (lf 1107994369380499526) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959676957) (lf 9372080980121890029592) (lf 9003056054142271029322) (lf 3959676957)) (node (lf 8389107757) (lf 8855392020763685584954) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1157562556476244038) (lf 8120901717) (lf 8120901717)) (node (lf 139105067032763) (lf 8560090969007209201678) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101716168335497) (lf 9371729702649489375262) (lf 101716168335497) (lf 101716168335497)) (node (lf 696393) (lf 9372026969911710318676) (lf 696393) (lf 696393)) (node (lf 8523604059) (lf 675618018558132238) (lf 8523604059) (lf 8523604059)) (node (lf 3375385) (lf 8707664925995200561174) (lf 3375385) (lf 3375385)))) (node (node (node (lf 95117487743115) (lf 3539321) (lf 1071986464693010540) (lf 95117487743115)) (node (lf 3892756531) (lf 8855274919476792344620) (lf 3892756531) (lf 3892756531)) (node (lf 100949364644900102929465414) (lf 1157533965415399438) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 61579966644268) (lf 90170020954134) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 14295670931) (lf 9150666003643397701648) (lf 9076707909254282559538) (lf 14295670931)) (node (lf 3825655861) (lf 9298239976024551850036) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 137449960644730) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664330421) (lf 1071984264059142248) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6375596055) (lf 9371657643955939688476) (lf 9003083080138081812562) (lf 6375596055)) (node (lf 8523341883) (lf 9298077857433082495048) (lf 8523341883) (lf 8523341883)) (node (lf 6241869907) (lf 1157552661676752978) (lf 6241869907) (lf 6241869907)) (node (lf 139105067245805) (lf 8707773007988211138574) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1417261) (lf 7379535385880762466334) (lf 1417261) (lf 1417261)) (node (lf 5436416071) (lf 9372081028500401651824) (lf 5436416071) (lf 5436416071)) (node (lf 14966972575) (lf 945838394247364630) (lf 14966972575) (lf 14966972575)) (node (lf 3424553) (lf 9002920917566147346454) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43432789811215) (lf 5829855753602429288464) (lf 9224173768856100552742) (lf 43432789811215)) (node (lf 134702591025331) (lf 9371927868729675431980) (lf 134702591025331) (lf 134702591025331)) (node (lf 131406606491847) (lf 1125988427059118094) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 115459727917138) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47281013456919) (lf 6198817661073102192664) (lf 9003083062545895768114) (lf 47281013456919)) (node (lf 16711622837) (lf 9298086854736732602422) (lf 16711622837) (lf 16711622837)) (node (lf 65426781003799) (lf 1157560355305472038) (lf 65426781003799) (lf 65426781003799)) (node (lf 139654621749462) (lf 7453160223793056235534) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 270353) (lf 7527109337371195686940) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 9372026963314640552008) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356811) (lf 1157560359734657128) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711701987074490430) (lf 8781713106670514438158) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8707709976289488437388) (lf 8043735266125826129950) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044953874296258696) (lf 111061480046666) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1827033) (lf 137449960439930) (lf 1827033) (lf 1827033)) (node (lf 3424567) (lf 9003083047152732979222) (lf 3424567) (lf 3424567)))) (node (node (node (lf 927828394321764490) (lf 7895909104260166680592) (lf 8560235097389424853030) (lf 927828394321764490)) (node (lf 34638307680295) (lf 9298077843139431333934) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436448785) (lf 1098966829831716886) (lf 5436448785) (lf 5436448785)) (node (lf 62129722695729) (lf 1125991175703969830) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963857191877664914) (lf 8043555118842196099096) (lf 8707908146763358076998) (lf 963857191877664914)) (node (lf 138001528610995) (lf 8043681238323460374586) (lf 138001528610995) (lf 138001528610995)) (node (lf 118211661586583) (lf 1157559256599134258) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456473) (lf 1098968478562287630) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100067236446375) (lf 9150566931048665137180) (lf 100067236446375) (lf 100067236446375)) (node (lf 1564849) (lf 9372062994310682837068) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 1126035157578367094) (lf 8389369933) (lf 8389369933)) (node (lf 1056881) (lf 1107975678353915926) (lf 1056881) (lf 1056881))) (node (node (lf 131403384938639) (lf 7600959370658021179432) (lf 131403384938639) (lf 131403384938639)) (node (lf 119860459298954) (lf 88520753512470) (lf 119860459298954) (lf 119860459298954)) (node (lf 1908901) (lf 1107983373995786290) (lf 1908901) (lf 1908901)) (node (lf 3359055) (lf 909824992270172210) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 110512261177481) (lf 3408241) (lf 1098989370759610442) (lf 110512261177481)) (node (lf 16174686383) (lf 9372080988917983051816) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 141304022532218) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 675618018826567694) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252833928) (lf 7600878292670588829712) (lf 7748524321546269409330) (lf 7674638256168252833928)) (node (lf 135801968418983) (lf 7822338320538517733428) (lf 135801968418983) (lf 135801968418983)) (node (lf 6040502355) (lf 141301338374226) (lf 6040502355) (lf 6040502355)) (node (lf 68177774944340) (lf 1062960572129968202) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 3892559900) (lf 6641539521041959993372) (lf 9003074068540780544074) (lf 3892559900)) (node (lf 12685107357) (lf 8855401027962940342330) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 1157552661139882058) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663316666) (lf 9076599803072016171022) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 101716168319113) (lf 8855247890182446678046) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834058006599) (lf 9150666042126304673878) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054815) (lf 891790800672309262) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 9224173760060007530518) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112711552835723) (lf 3441021) (lf 1108016361223667822) (lf 112711552835723)) (node (lf 837769598330101906) (lf 7527172396562072010796) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912858300615) (lf 1157540562485264398) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091597) (lf 909809597496770582) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295670941) (lf 5829873772398985314328) (lf 8781596032871411892274) (lf 14295670941)) (node (lf 3825639465) (lf 7896044233139708969014) (lf 3825639465) (lf 3825639465)) (node (lf 16443416787) (lf 891803994342080550) (lf 16443416787) (lf 16443416787)) (node (lf 69827109511255) (lf 1071986463082397804) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696838159) (lf 6862963500321660567580) (lf 9224435013918372233320) (lf 34636696838159)) (node (lf 4228243487) (lf 9371873840927309676616) (lf 4228243487) (lf 4228243487)) (node (lf 6376087635) (lf 1157555960211685458) (lf 6376087635) (lf 6376087635)) (node (lf 9445872513899808129212) (lf 9224281842053018107918) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 97318390243469) (lf 7896044219945569435678) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047159881) (lf 141302814277665) (lf 7047159881) (lf 7047159881)) (node (lf 778321) (lf 1107967980832997398) (lf 778321) (lf 778321)) (node (lf 3391789) (lf 8707809041183276679190) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42882966880271) (lf 7526956208386795044880) (lf 8707755006783841157158) (lf 42882966880271)) (node (lf 12148170917) (lf 6863008546213539004462) (lf 12148170917) (lf 12148170917)) (node (lf 8781650092566125297862) (lf 141298251251734) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69276682272814) (lf 134151425589364) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 47282624118807) (lf 6862900447727854010392) (lf 9224480020227832070194) (lf 47282624118807)) (node (lf 1531963) (lf 9371900852629469298742) (lf 1531963) (lf 1531963)) (node (lf 103366625961301253300994070) (lf 909824989921361970) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139654554370230) (lf 8781325797102559870990) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 1319057) (lf 8043618171436002656284) (lf 1319057) (lf 1319057)) (node (lf 1056831) (lf 8855365009061525962828) (lf 1056831) (lf 1056831)) (node (lf 1126021967399051474) (lf 1157559260491448428) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 140204578824415) (lf 9076897040647423164430) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 4228243495) (lf 9298140884738121613342) (lf 4228243495) (lf 4228243495)) (node (lf 50033081294923) (lf 141302814539880) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 945847190340386854) (lf 1810649) (lf 1810649)) (node (lf 3408193) (lf 9224480004834669281302) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1225023081257508878) (lf 6420178585559972954128) (lf 9076743931454231822374) (lf 1225023081257508878)) (node (lf 65424633258007) (lf 9371873826633658515502) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027448525) (lf 1125988427595989014) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279994892218925104) (lf 1044932979480920114) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1253401) (lf 7600842268271616311320) (lf 8781713137456840015942) (lf 1253401)) (node (lf 137451705696443) (lf 9371846811632964010042) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116066455) (lf 1157536168196784198) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302006923448) (lf 7305658328797149446158) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1384489) (lf 9372062967922403770396) (lf 1384489) (lf 1384489)) (node (lf 1548465) (lf 8855419053356566134862) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 11007000712) (lf 14832853197) (lf 14832853197)) (node (lf 2105585) (lf 7453232285785140805654) (lf 2105585) (lf 2105585))) (node (node (lf 1071953480082833550) (lf 8855355982071061905448) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 59928820162635) (lf 11007000705) (lf 59928820162635) (lf 59928820162635)) (node (lf 134156258181284) (lf 1062958372838277190) (lf 134156258181284) (lf 134156258181284)) (node (lf 3539279) (lf 1071954578855804978) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 109962438246537) (lf 3506545) (lf 1062964971787092050) (lf 109962438246537)) (node (lf 11879653521) (lf 7600869300864496861228) (lf 11879653521) (lf 11879653521)) (node (lf 44535523106831) (lf 90170759168014) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117024664621220008) (lf 891790800940744718) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 12013723795) (lf 8043618164838932889616) (lf 9002902918560800620594) (lf 12013723795)) (node (lf 135802505322647) (lf 9371864822732938641460) (lf 135802505322647) (lf 135802505322647)) (node (lf 981902380739747986) (lf 129753378816033) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980582645) (lf 1126010966913269834) (lf 16980582645) (lf 16980582645))) (node (node (lf 1279072875734892573) (lf 7526983236581629083676) (lf 9076870052035007725642) (lf 1279072875734892573)) (node (lf 16980091061) (lf 9371927876426256826426) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 1098989367538040865) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084845) (lf 8560181040999756775438) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8560118009301034123428) (lf 7379517371482252951582) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5771952199) (lf 9150666044325327929434) (lf 5771952199) (lf 5771952199)) (node (lf 14967070935) (lf 1062927586512699406) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 8781541974282720559126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552966797) (lf 3359103) (lf 7305712385186817523750) (lf 112711552966797)) (node (lf 1482805) (lf 9150503889449974857772) (lf 1482805) (lf 1482805)) (node (lf 114912858267791) (lf 1062938032275816462) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 1071939184082403350) (lf 16980484269) (lf 16980484269))) (node (node (lf 116560313417874) (lf 7379400274593406222360) (lf 8707908135768241799218) (lf 116560313417874)) (node (lf 8120639529) (lf 9297996782744185028662) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254355) (lf 945847189870624806) (lf 65426915254355) (lf 65426915254355)) (node (lf 69277286588502) (lf 1099009160358297710) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 999887088878010510) (lf 6862972507520915324956) (lf 9224471044914414518380) (lf 999887088878010510)) (node (lf 12819325103) (lf 9298113886230101524552) (lf 12819325103) (lf 12819325103)) (node (lf 6107586635) (lf 1157559258746617938) (lf 6107586635) (lf 6107586635)) (node (lf 69827243728959) (lf 9002956941965119864846) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 130304812884133) (lf 9297996769550045495326) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 137449759055994) (lf 128107668906183) (lf 128107668906183)) (node (lf 761889) (lf 108862658117702) (lf 761889) (lf 761889)) (node (lf 3506479) (lf 9224317875248083648534) (lf 3506479) (lf 3506479)))) (node (node (node (lf 113809185431691) (lf 8855121781696298680336) (lf 9224263840848648126502) (lf 113809185431691)) (node (lf 16443220149) (lf 9150422825756193669166) (lf 16443220149) (lf 16443220149)) (node (lf 8781650092566125265038) (lf 945838390623084566) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 891803995080278054) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 100615985504407) (lf 8043492068447412797464) (lf 8781560015069509140550) (lf 100615985504407)) (node (lf 516155) (lf 9150666024534118629430) (lf 516155) (lf 516155)) (node (lf 135804250415315) (lf 1157540564901183538) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393785) (lf 747687707626749966) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12148121765) (lf 9371783744745506291740) (lf 12148121765) (lf 12148121765)) (node (lf 466993) (lf 9371900864724097204300) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 1157562559026380908) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 801730903692165142) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7449468943) (lf 7379481348182792060968) (lf 7449468943) (lf 7449468943)) (node (lf 6040436811) (lf 134151224230004) (lf 6040436811) (lf 6040436811)) (node (lf 1777873) (lf 1125991175435534374) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 945847192219435046) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79724190736521) (lf 7379409277394614468624) (lf 9003056034351061729318) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 9150666020136072118318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 97867541135393) (lf 14027432137) (lf 14027432137)) (node (lf 132507192074449) (lf 1107983374264221746) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056277933719577) (lf 9371765728147973521432) (lf 9076870049835984470086) (lf 1261056277933719577)) (node (lf 4094124085) (lf 9298077849736501100602) (lf 4094124085) (lf 4094124085)) (node (lf 9076770979996205891734) (lf 1157554859894734918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979451) (lf 8707610878401625505806) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10920940896786848227366) (lf 6862963501421172195358) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1515681) (lf 9298239990318203011150) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 111060070760522) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 8781397859094644441110) (lf 3514795) (lf 3514795))) (node (node (lf 3288719405) (lf 8855364989270316662824) (lf 3288719405) (lf 3288719405)) (node (lf 12249124504285802504266) (lf 108861046964257) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129453998121) (lf 1062960571861532746) (lf 62129453998121) (lf 62129453998121)) (node (lf 3539285) (lf 909835987386449990) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 13624254603) (lf 3424633) (lf 1126015366570393682) (lf 13624254603)) (node (lf 1466419) (lf 7600878308063751618604) (lf 1466419) (lf 1466419)) (node (lf 61029271330891) (lf 801718802353233934) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129722466349) (lf 1071934786035892238) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147957907) (lf 9371783738148436525072) (lf 8560199075189475590194) (lf 12147957907)) (node (lf 9076653869361651925142) (lf 9298086853637220974644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 134151425761396) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 1098993767195508818) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282853224588) (lf 8043492070646436053020) (lf 8781695129655400267858) (lf 990895282853224588)) (node (lf 9298010295745849426076) (lf 9298276008120105762874) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885001) (lf 1157560357721391178) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672658419772) (lf 9076689875064563744782) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3892690988) (lf 8043600158137004769310) (lf 3892690988) (lf 3892690988)) (node (lf 13826064583) (lf 9372063002007264231514) (lf 13826064583) (lf 13826064583)) (node (lf 14967038159) (lf 90170020921366) (lf 14967038159) (lf 14967038159)) (node (lf 3408159) (lf 7748542320551616135190) (lf 3408159) (lf 3408159)))) (node (node (node (lf 918828892453707914) (lf 3473791) (lf 8707664934791293583398) (lf 918828892453707914)) (node (lf 11363716799950966136882) (lf 9150539918246993887276) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 113813078204559) (lf 1098966829294845966) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 91270472106022) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 8043483061248158040088) (lf 8781713126461723738162) (lf 47830836387863)) (node (lf 12416639129) (lf 9150503894947532996662) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907539) (lf 1062940780182470694) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204444672215) (lf 738672811790483470) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1318945) (lf 6863008536317934354460) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 9150566955237920948296) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 1157554862176436328) (lf 138003542139091) (lf 138003542139091)) (node (lf 69826975227967) (lf 8781695092272004923406) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1062952877965025444) (lf 9371864810638310735902) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107668906121) (lf 141297311612950) (lf 128107668906121) (lf 128107668906121)) (node (lf 1056849) (lf 129753379045484) (lf 1056849) (lf 1056849)) (node (lf 3424565) (lf 9076843001849941131286) (lf 3424565) (lf 3424565)))) (node (node (node (lf 96217938911371) (lf 7379400270195359711248) (lf 8781559997477323096102) (lf 96217938911371)) (node (lf 31339772796967) (lf 8855337970971087274030) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436465225) (lf 1062938032812687382) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788145326) (lf 1062940780920668198) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 118208171532435) (lf 9371657641756916432920) (lf 8560235114981610897478) (lf 118208171532435)) (node (lf 8254873651) (lf 9372062982216054931510) (lf 8254873651) (lf 8254873651)) (node (lf 122609976631495) (lf 1157552659529269298) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 945846091231412238) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3087335463) (lf 8043708243428550230044) (lf 3087335463) (lf 3087335463)) (node (lf 1056817) (lf 9150666036628746534988) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 1126030759531855982) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 1044925283570614294) (lf 2105473) (lf 2105473))) (node (node (lf 131403519221927) (lf 8043618178033072422952) (lf 131403519221927) (lf 131403519221927)) (node (lf 120410416439435) (lf 137449759113338) (lf 120410416439435) (lf 120410416439435)) (node (lf 1712289) (lf 1044932979212484658) (lf 1712289) (lf 1712289)) (node (lf 3490121) (lf 1098969579550310438) (lf 3490121) (lf 3490121)))) (node (node (node (lf 114908697059465) (lf 8043492064049366286352) (lf 9076861025044543668262) (lf 114908697059465)) (node (lf 135802102669491) (lf 9372080992216517935150) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027399313) (lf 108862657576993) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107209818288) (lf 1044943974597197894) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119307280507017) (lf 9297996766251510611992) (lf 9076743951245441122378) (lf 119307280507017)) (node (lf 4094074925) (lf 9150512904345811009594) (lf 4094074925) (lf 4094074925)) (node (lf 5973401685) (lf 1098987168514752545) (lf 5973401685) (lf 5973401685)) (node (lf 69277555056698) (lf 9224119712466432475150) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 92919941079177) (lf 6862972508620426952734) (lf 92919941079177) (lf 92919941079177)) (node (lf 2105505) (lf 9298122900026426048596) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 130851280060526) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 7305712376390724501526) (lf 3408145) (lf 3408145))) (node (node (lf 3288702993) (lf 8855401018067335692328) (lf 3288702993) (lf 3288702993)) (node (lf 121509793849485) (lf 115459526590546) (lf 121509793849485) (lf 121509793849485)) (node (lf 61579698176040) (lf 1126010966644834378) (lf 61579698176040) (lf 61579698176040)) (node (lf 3375457) (lf 1071965573972082758) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1196170) (lf 3514795) (lf 1044946175231066186) (lf 1196170)) (node (lf 11879702701) (lf 9298239969427482083368) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769868) (lf 134151224262772) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712016073) (lf 1099005861554978920) (lf 16712016073) (lf 16712016073))) (node (node (lf 6493974569610265067656) (lf 8855247882485865283600) (lf 9224471006431507546150) (lf 6493974569610265067656)) (node (lf 105015642841239) (lf 9297996781644673400884) (lf 105015642841239) (lf 105015642841239)) (node (lf 49483795300435) (lf 115459727441953) (lf 49483795300435) (lf 49483795300435)) (node (lf 68727597867061) (lf 1126008767890014278) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107160605) (lf 6198817663272125448220) (lf 9076843030437243453514) (lf 6107160605)) (node (lf 8389107741) (lf 9150539925943575281722) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 945866983227408458) (lf 5973385241) (lf 5973385241)) (node (lf 140204578660539) (lf 8707664921597154050062) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128105521160359) (lf 6862999530218191224862) (lf 128105521160359) (lf 128105521160359)) (node (lf 696397) (lf 9298276022413756923988) (lf 696397) (lf 696397)) (node (lf 6376087583) (lf 90169484050446) (lf 6376087583) (lf 6376087583)) (node (lf 3408153) (lf 8781451902290172985366) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112709673787531) (lf 3375485) (lf 1099008062457282668) (lf 112709673787531)) (node (lf 102816619602099) (lf 9150422824656682041388) (lf 102816619602099) (lf 102816619602099)) (node (lf 100948774286038799349235726) (lf 909805195020738574) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68177036410924) (lf 747680010911137814) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 12147990681) (lf 9372026932528314974224) (lf 9224281861844227407922) (lf 12147990681)) (node (lf 3825655849) (lf 9372026952319524274228) (lf 3825655849) (lf 3825655849)) (node (lf 14564368595) (lf 141304022728826) (lf 14564368595) (lf 14564368595)) (node (lf 16443416757) (lf 1099005861823414376) (lf 16443416757) (lf 16443416757))) (node (node (lf 4228112399) (lf 6862945485923151052828) (lf 9076870056433054236754) (lf 4228112399)) (node (lf 4228309039) (lf 9371864833728054919240) (lf 4228309039) (lf 4228309039)) (node (lf 6241869899) (lf 1157554860700041298) (lf 6241869899) (lf 6241869899)) (node (lf 139105067180221) (lf 8781559984283183562766) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7315267629) (lf 7527109338470707314718) (lf 7315267629) (lf 7315267629)) (node (lf 5973286983) (lf 9372081032898448162936) (lf 5973286983) (lf 5973286983)) (node (lf 17114587295) (lf 1044917586049695766) (lf 17114587295) (lf 17114587295)) (node (lf 3457321) (lf 9076707893861119770646) (lf 3457321) (lf 3457321)))) (node (node (node (lf 43433863553039) (lf 6346364587667236257808) (lf 7453376409769309945894) (lf 43433863553039)) (node (lf 103915996995749) (lf 9372026947921477763116) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439662223) (lf 1157562552718147598) (lf 122609439662223) (lf 122609439662223)) (node (lf 69276749652046) (lf 127554355822696) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 387339256781275159) (lf 6346391613663047041048) (lf 9076870038840868192306) (lf 387339256781275159)) (node (lf 12416524441) (lf 9371873831031705026614) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907527) (lf 1157562554328760358) (lf 65427317907527) (lf 65427317907527)) (node (lf 139654621749430) (lf 7748308128972945932302) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 1319071) (lf 7600896313666168111132) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 9298276015816687157320) (lf 516153) (lf 516153)) (node (lf 138003407855819) (lf 1126027460996972648) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889967) (lf 9076861011850404134926) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1433647) (lf 8043744273325080887326) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 141300801273930) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1827025) (lf 801732002264268838) (lf 1827025) (lf 1827025)) (node (lf 3506487) (lf 9076870023447705403414) (lf 3506487) (lf 3506487)))) (node (node (node (lf 927837190414786698) (lf 8043483056850111528976) (lf 8707809049979369701414) (lf 927837190414786698)) (node (lf 34638307680279) (lf 8043708253324154880046) (lf 34638307680279) (lf 34638307680279)) (node (lf 7583965257) (lf 1157559254720086038) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991999184944) (lf 891810592150044722) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 963870386017198226) (lf 9371720692151699734552) (lf 8781695123058330501190) (lf 963870386017198226)) (node (lf 104466222637234) (lf 8855337977568157040698) (lf 104466222637234) (lf 104466222637234)) (node (lf 135804116164759) (lf 1157560356110778418) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360920) (lf 1107975677817045006) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 11678318759) (lf 9298140883638609985564) (lf 11678318759) (lf 11678318759)) (node (lf 1564833) (lf 9372081008709192351820) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 1157562559697469558) (lf 6241755165) (lf 6241755165)) (node (lf 2105599) (lf 1125990076863430678) (lf 2105599) (lf 2105599))) (node (node (lf 131404458745999) (lf 7822320299542938452008) (lf 131404458745999) (lf 131404458745999)) (node (lf 119860593516682) (lf 141297311645718) (lf 119860593516682) (lf 119860593516682)) (node (lf 2007277) (lf 1125997772505301042) (lf 2007277) (lf 2007277)) (node (lf 3440975) (lf 945853789289201714) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 110512261243017) (lf 3441009) (lf 1107996570014367818) (lf 110512261243017)) (node (lf 11879686313) (lf 8855220876281263800364) (lf 11879686313) (lf 11879686313)) (node (lf 44535523139655) (lf 675618011645919246) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803241) (lf 90169484083214) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237139) (lf 9150404794865009737744) (lf 8560181060790966075442) (lf 1237139)) (node (lf 135801968418967) (lf 8855355988668131672116) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410953392339) (lf 127554355527713) (lf 120410953392339) (lf 120410953392339)) (node (lf 68177774944308) (lf 1071967771384725578) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 6040272924) (lf 6715326497336932417564) (lf 9076861044835752968266) (lf 6040272924)) (node (lf 16980091067) (lf 8855419042361449857082) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 1157554860163170378) (lf 14564384981) (lf 14564384981)) (node (lf 138555311210682) (lf 9224173755661961019406) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 128104447385737) (lf 9150395795362336374814) (lf 128104447385737) (lf 128104447385737)) (node (lf 47284235075655) (lf 9298239994716249522262) (lf 47284235075655) (lf 47284235075655)) (node (lf 8523604047) (lf 909805199181824014) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 7453376400973216923670) (lf 3522841) (lf 3522841)))) (node (node (node (lf 95118293082253) (lf 3473789) (lf 1126030759733182574) (lf 95118293082253)) (node (lf 100067639189650) (lf 7896107278036934131756) (lf 100067639189650) (lf 100067639189650)) (node (lf 131405666967755) (lf 1044913185855119374) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091565) (lf 945838394515800086) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 98966516727954) (lf 6346382606463792283672) (lf 9002956961756329164850) (lf 98966516727954)) (node (lf 3825639449) (lf 8043618185729653817398) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716114) (lf 1157533967026012198) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511223) (lf 1099008060846669932) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52231030431767) (lf 8043555121041219354652) (lf 9076897090125446414440) (lf 52231030431767)) (node (lf 8523341871) (lf 7896161336625625464904) (lf 8523341871) (lf 8523341871)) (node (lf 6376087627) (lf 1098993765584617505) (lf 6376087627) (lf 6376087627)) (node (lf 9445872510601273245884) (lf 8560235084195285319694) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 130304007577765) (lf 8043618172535514284062) (lf 130304007577765) (lf 130304007577765)) (node (lf 12101532535098593321030) (lf 141303082745889) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 778273) (lf 1125982379342512150) (lf 778273) (lf 778273)) (node (lf 3457325) (lf 8781596017478249103382) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42884040736783) (lf 7600743184681767469072) (lf 8781541983078813581350) (lf 42884040736783)) (node (lf 16443154611) (lf 7600896323561772761134) (lf 16443154611) (lf 16443154611)) (node (lf 8191291231262545068174) (lf 1157516373765963798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 135250937217142) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 87421443301523) (lf 7526983234382605828120) (lf 7748542346939895201862) (lf 87421443301523)) (node (lf 4094124083) (lf 8855401025763917086774) (lf 4094124083) (lf 4094124083)) (node (lf 103367511432038939215151126) (lf 1157536166854606898) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 9002686725987477143566) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 8855274910680699322396) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 9298086866831360507980) (lf 499769) (lf 499769)) (node (lf 1126021967399051466) (lf 1157560360003092588) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 140204578824383) (lf 9224470993237368012814) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3154436111) (lf 9371927861033094037534) (lf 3154436111) (lf 3154436111)) (node (lf 49483258363979) (lf 141303082975340) (lf 49483258363979) (lf 49483258363979)) (node (lf 1810641) (lf 1044926382142717990) (lf 1810641) (lf 1810641)) (node (lf 3440961) (lf 801732004143317030) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10035389090458612408334) (lf 6641539514444890226704) (lf 9224317884044176670758) (lf 10035389090458612408334)) (node (lf 65425170161703) (lf 9150539919346505515054) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027448521) (lf 91270471270433) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107241) (lf 1062947377990434866) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1261038684137005078) (lf 7895990173451506008088) (lf 9003074066341757288518) (lf 1261038684137005078)) (node (lf 137451571470514) (lf 8043699252721969889338) (lf 137451571470514) (lf 137451571470514)) (node (lf 9076798002144061571270) (lf 1157540566243360838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854496202495295672) (lf 7453232281387094294542) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727649128487) (lf 9372080982320913285148) (lf 57727649128487) (lf 57727649128487)) (node (lf 1548449) (lf 9298140911126400680014) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 91268861460518) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 7748380190965030502422) (lf 3416479) (lf 3416479))) (node (node (lf 1071961176731410574) (lf 9150503887250951602216) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241755211) (lf 17248321676) (lf 6241755211) (lf 6241755211)) (node (lf 1908841) (lf 1098987169857306694) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 1098976176620077106) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 109962438312073) (lf 3539313) (lf 1071972171041849426) (lf 109962438312073)) (node (lf 16174686377) (lf 7822230229749414133804) (lf 16174686377) (lf 16174686377)) (node (lf 52232104534087) (lf 90169483993102) (lf 52232104534087) (lf 52232104534087)) (node (lf 1941613) (lf 945833996469288974) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 8855274904083629555728) (lf 9076689894855773044786) (lf 14161207443)) (node (lf 135801968320663) (lf 7822347327737772490804) (lf 135801968320663) (lf 135801968320663)) (node (lf 117661972979858) (lf 141303083204716) (lf 117661972979858) (lf 117661972979858)) (node (lf 139104933028053) (lf 1044950571666964562) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12684861581) (lf 7600770212876601507868) (lf 9076897073632771997770) (lf 12684861581)) (node (lf 12684992669) (lf 9150666026733141884986) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 1157559258209747018) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 8707754993589701623822) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8560118009301034123400) (lf 7527091324072197799966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5772001351) (lf 9298239996915272777818) (lf 5772001351) (lf 5772001351)) (node (lf 14967070927) (lf 1098956383531728910) (lf 14967070927) (lf 14967070927)) (node (lf 3473693) (lf 9002902903167637831702) (lf 3473693) (lf 3473693)))) (node (node (node (lf 774704907479523466) (lf 3383707) (lf 7453286337776762372134) (lf 774704907479523466)) (node (lf 64325255864371) (lf 9371864818334892130348) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967695) (lf 1157554856136638478) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906480301) (lf 1098960781846675478) (lf 15906480301) (lf 15906480301))) (node (node (lf 116560313417880) (lf 7526974227183351070744) (lf 8781695112063214223410) (lf 116560313417880)) (node (lf 8120639513) (lf 9371783759039157452854) (lf 8120639513) (lf 8120639513)) (node (lf 48934106587159) (lf 1157540564095877158) (lf 48934106587159) (lf 48934106587159)) (node (lf 69277286588470) (lf 1108016359613055086) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 999903581619609750) (lf 8043564128240474112028) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819325087) (lf 8855401035659521736776) (lf 12819325087) (lf 12819325087)) (node (lf 8255135827) (lf 1157560358258262098) (lf 8255135827) (lf 8255135827)) (node (lf 69827243663455) (lf 9076743918260092289038) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 130303739076749) (lf 9371783745845017919518) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 10805674120) (lf 119310502125705) (lf 119310502125705)) (node (lf 729169) (lf 111061681373258) (lf 729169) (lf 729169)) (node (lf 3522863) (lf 8707908120375079010326) (lf 3522863) (lf 3522863)))) (node (node (node (lf 96217938927759) (lf 5829873768000938803216) (lf 7748542329347709157414) (lf 96217938927759)) (node (lf 16443154597) (lf 9297996778346138517550) (lf 16443154597) (lf 16443154597)) (node (lf 8781650092016033906830) (lf 1157540563022135318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654084813006) (lf 909818393589792806) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 118208171548823) (lf 8855148807692109463576) (lf 9002920943954426413126) (lf 118208171548823)) (node (lf 8254906427) (lf 9298239977124063477814) (lf 8254906427) (lf 8254906427)) (node (lf 119311441748119) (lf 1044932977064558625) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295513) (lf 801730903155294222) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 98967590600869) (lf 9371846795140289593372) (lf 98967590600869) (lf 98967590600869)) (node (lf 466977) (lf 8855401037858544992332) (lf 466977) (lf 466977)) (node (lf 6241869909) (lf 1157559260625666158) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 891802896239738902) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 61026049777679) (lf 8855220874082240544808) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410416455883) (lf 141303619846260) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105561) (lf 891810591881609266) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 1044926384021766182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 97316511015053) (lf 7526983229984559317008) (lf 9076843010646034153510) (lf 97316511015053)) (node (lf 93696104730989123407757334) (lf 9298239972726016966702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948557) (lf 97867542044722) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 1125997772773736498) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893321) (lf 7600896311467144855576) (lf 9224444002425929318470) (lf 10268893321)) (node (lf 4094124077) (lf 9371864826031473524794) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061472918) (lf 1071965570347876385) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727731871803) (lf 8781397854696597929998) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1333122668064800809) (lf 8043555122140730982430) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 2105529) (lf 9298276019115222040654) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 115458117271634) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 9002758787979561713686) (lf 3547567) (lf 3547567))) (node (node (lf 3288719377) (lf 9150512894450206359592) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323595) (lf 141300532871238) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 1071967771116290122) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359063) (lf 945864784405479494) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 13624270987) (lf 3449251) (lf 1071984265669754984) (lf 13624270987)) (node (lf 32439284441139) (lf 9150404810258172526636) (lf 32439284441139) (lf 32439284441139)) (node (lf 52232104534031) (lf 801718807654973454) (lf 52232104534031) (lf 52232104534031)) (node (lf 68726792233005) (lf 1098956383800164366) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295441555) (lf 9371864802941729341456) (lf 8707773027779420438578) (lf 14295441555)) (node (lf 9076626847213796245654) (lf 8855392017465150701620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852433491) (lf 141303620075636) (lf 7852433491) (lf 7852433491)) (node (lf 136905641074869) (lf 1108000966450266194) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 8855148809891132719132) (lf 9003056058540317540434) (lf 1302559)) (node (lf 4228341815) (lf 9372062984415078187066) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 1157562556744679498) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 9224263827654508593166) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 376876) (lf 9150404802561591132190) (lf 376876) (lf 376876)) (node (lf 14362935495) (lf 9372081016405773746266) (lf 14362935495) (lf 14362935495)) (node (lf 17114587351) (lf 801723206171246614) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 8560199059796312801302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 918828892453732493) (lf 3506559) (lf 8781451911086266007590) (lf 918828892453732493)) (node (lf 1387172460931514421) (lf 9298113870836938735660) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 131406606491851) (lf 1157559254183215118) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826572574799) (lf 97867541872690) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 47832447000599) (lf 8855139800492854706200) (lf 9003074055346641010738) (lf 47832447000599)) (node (lf 16711622839) (lf 9371864823832450269238) (lf 16711622839) (lf 16711622839)) (node (lf 52232641470487) (lf 1157554857747251238) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672183) (lf 6124994650483552600078) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270367) (lf 8043600157037493141532) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 9298140907827865796680) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139083) (lf 1071984265468428392) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634747966) (lf 9003056021156922195982) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1062946280693858444) (lf 8043708244528061857822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1044953874766045382) (lf 11007172744) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 663585) (lf 130852890673262) (lf 663585) (lf 663585)) (node (lf 3473717) (lf 9224416954439885979670) (lf 3473717) (lf 3473717)))) (node (node (node (lf 113810124955787) (lf 7526974222785304559632) (lf 9002920926362240368678) (lf 113810124955787)) (node (lf 31339772796951) (lf 9150485876150976970798) (lf 31339772796951) (lf 31339772796951)) (node (lf 7583965263) (lf 1157554856673509398) (lf 7583965263) (lf 7583965263)) (node (lf 139654017433774) (lf 1071947980175425574) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 118209782145171) (lf 6862963498122637312024) (lf 8781596043866528170054) (lf 118209782145171)) (node (lf 8254873651) (lf 9372080996614564446262) (lf 8254873651) (lf 8254873651)) (node (lf 135804653068499) (lf 1157554858552557618) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955257345633878072) (lf 1044925283033743374) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3624206375) (lf 8043735265026314502172) (lf 3624206375) (lf 3624206375)) (node (lf 96718788214909369626001440) (lf 9298239989218691383372) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 1157562559160598638) (lf 6241820749) (lf 6241820749)) (node (lf 1056895) (lf 1062939682080129046) (lf 1056895) (lf 1056895))) (node (node (lf 131403519221903) (lf 8855274917277769089064) (lf 131403519221903) (lf 131403519221903)) (node (lf 119860593524939) (lf 78074721083406) (lf 119860593524939) (lf 119860593524939)) (node (lf 9445732885817342951584) (lf 1062947377721999410) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3539273) (lf 1107976778805067814) (lf 3539273) (lf 3539273)))) (node (node (node (lf 114910844559503) (lf 9150296708473952649232) (lf 9224434977634488516646) (lf 114910844559503)) (node (lf 101717107859607) (lf 9297978767246163886132) (lf 101717107859607) (lf 101717107859607)) (node (lf 16174948497) (lf 108862658060358) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 1062958373106712646) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12416393353) (lf 9371783742546483036184) (lf 9224317903835385970762) (lf 12416393353)) (node (lf 4094074909) (lf 9298086856935755857978) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 1157559257941311558) (lf 8120901719) (lf 8120901719)) (node (lf 68177976049722) (lf 7305712371992677990414) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 128104447402149) (lf 7600842271570151194654) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445588753034933305504) (lf 9298140914424935563348) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 134149814943860) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 7453286328980669349910) (lf 3440913) (lf 3440913))) (node (node (lf 7583703085) (lf 9150548923247225389096) (lf 7583703085) (lf 7583703085)) (node (lf 130305886871693) (lf 141301338177618) (lf 130305886871693) (lf 130305886871693)) (node (lf 65977744687144) (lf 1044950571398529106) (lf 65977744687144) (lf 65977744687144)) (node (lf 3408225) (lf 1098987171736354886) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 92919001391241) (lf 3539297) (lf 1062960573740580938) (lf 92919001391241)) (node (lf 11879702697) (lf 9372026945722454507560) (lf 11879702697) (lf 11879702697)) (node (lf 8707854109071898132620) (lf 141303619879028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016041) (lf 1099008060578234476) (lf 16712016041) (lf 16712016041))) (node (node (lf 7674638256168252850316) (lf 9150395787665754980368) (lf 9224480013630762303526) (lf 7674638256168252850316)) (node (lf 135802505322675) (lf 8855337974269622157364) (lf 135802505322675) (lf 135802505322675)) (node (lf 5772050515) (lf 115459728089170) (lf 5772050515) (lf 5772050515)) (node (lf 66528305913909) (lf 945866981818122314) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107389981) (lf 6346391615862070296604) (lf 9224416983027188301898) (lf 6107389981)) (node (lf 12685107381) (lf 9298113878533520130106) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1157540566511796298) (lf 8120901705) (lf 8120901705)) (node (lf 139654890217690) (lf 8781451897892126474254) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 128104447402121) (lf 7822230222052832739358) (lf 128104447402121) (lf 128104447402121)) (node (lf 5637767240) (lf 9372062998708729348180) (lf 5637767240) (lf 5637767240)) (node (lf 6376054863) (lf 747675612596191246) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 9002812831175090257942) (lf 3424537) (lf 3424537)))) (node (node (node (lf 95118293049483) (lf 3391869) (lf 1126029660221554796) (lf 95118293049483)) (node (lf 100617462112403) (lf 9297996777246626889772) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 1157536164438687758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517101) (lf 801723206439682070) (lf 16980517101) (lf 16980517101))) (node (node (lf 14295474329) (lf 9298275985030361579536) (lf 8560235103986494619698) (lf 14295474329)) (node (lf 3825655833) (lf 9298276004821570879540) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206611) (lf 1157522971909570598) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982617780) (lf 1108013061078171752) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6375596047) (lf 8043537106642709839900) (lf 8781713156148537688168) (lf 6375596047)) (node (lf 4228309023) (lf 8855365006862502707272) (lf 4228309023) (lf 4228309023)) (node (lf 8255152219) (lf 1071972167417741345) (lf 8255152219) (lf 8255152219)) (node (lf 9445872513900345131196) (lf 9002920913168100835342) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7315365933) (lf 7600896314765679738910) (lf 7315365933) (lf 7315365933)) (node (lf 7047028807) (lf 10805674113) (lf 7047028807) (lf 7047028807)) (node (lf 778333) (lf 1062931984559210518) (lf 778333) (lf 778333)) (node (lf 3506473) (lf 9224281846451064619030) (lf 3506473) (lf 3506473)))) (node (node (node (lf 43433863667727) (lf 6420151563962208682000) (lf 7748524314949199642662) (lf 43433863667727)) (node (lf 12685058227) (lf 9298276000423524368428) (lf 12685058227) (lf 12685058227)) (node (lf 131405532684431) (lf 90170020077590) (lf 131405532684431) (lf 131405532684431)) (node (lf 69276749652014) (lf 129753379078252) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 47282624069655) (lf 6420178589958019465240) (lf 9224443991430813040690) (lf 47282624069655)) (node (lf 16711622825) (lf 9150539923744552026166) (lf 16711622825) (lf 16711622825)) (node (lf 52232641372183) (lf 1157533967831318578) (lf 52232641372183) (lf 52232641372183)) (node (lf 136356019486902) (lf 8559964868217642598414) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 1319069) (lf 7822257242551085383708) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 9372062992111659581512) (lf 516145) (lf 516145)) (node (lf 9224371956933029675210) (lf 1157562558757945448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889951) (lf 9003083042754686468110) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3288719399) (lf 8855419026968287068190) (lf 3288719399) (lf 3288719399)) (node (lf 1044953874766045320) (lf 115457848778834) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 2105567) (lf 891803994811842598) (lf 2105567) (lf 2105567)) (node (lf 3522871) (lf 9224443976037650251798) (lf 3522871) (lf 3522871)))) (node (node (node (lf 927837191354318991) (lf 9371648630159615164432) (lf 8781596026274342125606) (lf 927837191354318991)) (node (lf 30239992635415) (lf 9150512897748741242926) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436416017) (lf 1157560354231730198) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991998988336) (lf 909824990659559474) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 963870386419859607) (lf 6862972505321892069400) (lf 9003056051943247773766) (lf 963870386419859607)) (node (lf 1126004373065261234) (lf 9150485882748046737466) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804653068487) (lf 1157562555134066738) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854497302812360888) (lf 1125990076326559758) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12215189671) (lf 9371927859933582409756) (lf 12215189671) (lf 12215189671)) (node (lf 2105535) (lf 9150539936938691559502) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 78074721927182) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 6567788570245471715350) (lf 2105597) (lf 2105597))) (node (node (lf 855780697969049742) (lf 7896107275837910876200) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679437) (lf 11007000609) (lf 1679437) (lf 1679437)) (node (lf 1941669) (lf 909835985507401798) (lf 1941669) (lf 1941669)) (node (lf 3457359) (lf 1044932981091532850) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 92369178460297) (lf 3457393) (lf 1126010968523882570) (lf 92369178460297)) (node (lf 11879686289) (lf 9297942734051098345516) (lf 11879686289) (lf 11879686289)) (node (lf 61028331806795) (lf 1157507577135939598) (lf 61028331806795) (lf 61028331806795)) (node (lf 132506789159081) (lf 747675612864626702) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1466515) (lf 9371765723749927010320) (lf 8707755013380910923826) (lf 1466515)) (node (lf 105015642742935) (lf 9150503893848021368884) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410953375891) (lf 127554355994728) (lf 120410953375891) (lf 120410953375891)) (node (lf 65978550091828) (lf 1098989369148997706) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 6040272926) (lf 6862900449926877265948) (lf 9224434997425697816650) (lf 6040272926)) (node (lf 12685058221) (lf 9150566947541339553850) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 1071967769371164705) (lf 14564384969) (lf 14564384969)) (node (lf 139654822838458) (lf 7453376396575170412558) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 128104984289417) (lf 9297969747952281223198) (lf 128104984289417) (lf 128104984289417)) (node (lf 47284235075655) (lf 9372026971011221946454) (lf 47284235075655) (lf 47284235075655)) (node (lf 6375989279) (lf 945833996200853518) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 7748524306153106620438) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112710479126669) (lf 3506557) (lf 1126034058268065908) (lf 112710479126669)) (node (lf 102266662445202) (lf 7600977387255553949740) (lf 102266662445202) (lf 102266662445202)) (node (lf 114912858300559) (lf 1157552657113350158) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 1044917586318131222) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 116558702772370) (lf 6420169582758764707864) (lf 9076743938051301589042) (lf 116558702772370)) (node (lf 8120639541) (lf 8855274924974350483510) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 909818389160312865) (lf 1761367) (lf 1761367)) (node (lf 66528440148023) (lf 1108015260101427308) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 86441664369572614550765582) (lf 9297933718055750565916) (lf 9003083094431732973676) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 8855392028460266979400) (lf 8523341855) (lf 8523341855)) (node (lf 8255168603) (lf 1098993768604794962) (lf 8255168603) (lf 8255168603)) (node (lf 2089087) (lf 8707809036785230168078) (lf 2089087) (lf 2089087))) (node (node (lf 130304007577741) (lf 8855274911780210950174) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035271) (lf 141303619682337) (lf 128107132035271) (lf 128107132035271)) (node (lf 761945) (lf 91270472073254) (lf 761945) (lf 761945)) (node (lf 3359023) (lf 9002956946363166375958) (lf 3359023) (lf 3359023)))) (node (node (node (lf 87420906365067) (lf 7895891089861657165840) (lf 9002902911963730853926) (lf 87420906365067)) (node (lf 12416622757) (lf 8043618181331607306286) (lf 12416622757) (lf 12416622757)) (node (lf 8781587041621250719886) (lf 1157522970835828758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735727) (lf 137449960472698) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615582834835) (lf 7600770210677578252312) (lf 8560199086184591867974) (lf 100615582834835)) (node (lf 8254890043) (lf 9371909859828724056118) (lf 8254890043) (lf 8254890043)) (node (lf 103367511432038939215052822) (lf 945853783786012705) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393833) (lf 9076473702282449567758) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 11611218085) (lf 9150422815860589019164) (lf 11611218085) (lf 11611218085)) (node (lf 499761) (lf 8855392030659290234956) (lf 499761) (lf 499761)) (node (lf 1126020867820241098) (lf 1126029657402867745) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 140204310388959) (lf 9224480000436622770190) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7449468967) (lf 9372026940224896368670) (lf 7449468967) (lf 7449468967)) (node (lf 5235114059) (lf 130852689346670) (lf 5235114059) (lf 5235114059)) (node (lf 2105565) (lf 1098969577671262246) (lf 2105565) (lf 2105565)) (node (lf 3473729) (lf 891803996690890790) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10035389090458612408334) (lf 6715326490739862650896) (lf 8707908129171172032550) (lf 10035389090458612408334)) (node (lf 65424633159703) (lf 9298140893534214635566) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948559) (lf 91270472015910) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107217) (lf 1071954577245192242) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028833030774806) (lf 8043564126041450856472) (lf 9076861042636729712710) (lf 10330573028833030774806)) (node (lf 137451705688242) (lf 8855355991966666555450) (lf 137451705688242) (lf 137451705688242)) (node (lf 8191327264458147414166) (lf 1157552660871446598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 7748380186566983991310) (lf 2056315) (lf 2056315))) (node (node (lf 57728185999399) (lf 6862945487022662680606) (lf 57728185999399) (lf 57728185999399)) (node (lf 2105533) (lf 9371927887421373104206) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 97865931227186) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 8560036930209727168534) (lf 3449251) (lf 3449251))) (node (node (lf 8781505959783715618958) (lf 9298077839840896450600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7315497035) (lf 91270270779430) (lf 7315497035) (lf 7315497035)) (node (lf 66528037642313) (lf 945866981549686858) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424597) (lf 1107983375874834482) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 900812294652559497) (lf 3375481) (lf 1098993768806121554) (lf 900812294652559497)) (node (lf 16174686353) (lf 9150395803058917769260) (lf 16174686353) (lf 16174686353)) (node (lf 61028197556295) (lf 141298251186190) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 1044913188271620110) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161436819) (lf 9150422809263519252496) (lf 9224263847445717893170) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 8855364995867386429492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119860996235410) (lf 130852890460193) (lf 119860996235410) (lf 119860996235410)) (node (lf 139104933028021) (lf 1062964970176479314) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14832345229) (lf 7822131141761518780444) (lf 9224471026222716846154) (lf 14832345229)) (node (lf 16980091053) (lf 9298239979323086733370) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 1107996566926999585) (lf 16711885013) (lf 16711885013)) (node (lf 68727329366109) (lf 8781541969884674048014) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8560118009301034107016) (lf 7822239229252087496734) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118211393167559) (lf 9372026973210245202010) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 1107963582786486286) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 9076689879462610255894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 918820095555379338) (lf 3408255) (lf 7748434242956652068902) (lf 918820095555379338)) (node (lf 64325524299827) (lf 8855364991469339918380) (lf 64325524299827) (lf 64325524299827)) (node (lf 122609439695047) (lf 1071934784021995534) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104127393965) (lf 1107967981101432854) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 7600761203478323494936) (lf 9003056040948131495986) (lf 1237015)) (node (lf 12416639157) (lf 9298059833138968330294) (lf 12416639157) (lf 12416639157)) (node (lf 65426915254343) (lf 1157552658723962918) (lf 65426915254343) (lf 65426915254343)) (node (lf 65978684325942) (lf 1108019658147938420) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 999903581619609742) (lf 6862999529118679597084) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325179) (lf 9150548940839411433544) (lf 17114325179) (lf 17114325179)) (node (lf 8255135819) (lf 1126015363751493665) (lf 8255135819) (lf 8255135819)) (node (lf 69827243663423) (lf 9224317870850037137422) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 130304812884109) (lf 8043681222930297585694) (lf 130304812884109) (lf 130304812884109)) (node (lf 128106595147913) (lf 17248125064) (lf 128106595147913) (lf 128106595147913)) (node (lf 1056857) (lf 115459727884370) (lf 1056857) (lf 1056857)) (node (lf 3375413) (lf 8781695096670051434518) (lf 3375413) (lf 3375413)))) (node (node (node (lf 113810124972175) (lf 6420169578360718196752) (lf 8560199068592405823526) (lf 113810124972175)) (node (lf 9002857885867424759972) (lf 9371783754641110941742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 1044923634303172630) (lf 1712209) (lf 1712209)) (node (lf 139654084812974) (lf 945847190608822310) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 118209782161559) (lf 9150296712871999160344) (lf 9076707920249398837318) (lf 118209782161559)) (node (lf 8254906427) (lf 9372026953419035902006) (lf 8254906427) (lf 8254906427)) (node (lf 135804250415303) (lf 1044932980890206258) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 891802895702867982) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 1056825) (lf 8855419052257054507084) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 1157560360137310318) (lf 6241869901) (lf 6241869901)) (node (lf 9445881521099197104318) (lf 909817294749253654) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 91277957943850287122137102) (lf 9150368779262130241576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813212455051) (lf 135250735857782) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777825) (lf 909824990391124018) (lf 1777825) (lf 1777825)) (node (lf 3424585) (lf 1062940782531280934) (lf 3424585) (lf 3424585)))) (node (node (node (lf 114908697059469) (lf 7600770206279531741200) (lf 8781713119864653971494) (lf 114908697059469)) (node (lf 101717107957927) (lf 9372026949020989390894) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432081) (lf 97867541782578) (lf 14027432081) (lf 14027432081)) (node (lf 132507191877809) (lf 909835985775837254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416393367) (lf 8043618169236979400728) (lf 8707809069770579001418) (lf 12416393367)) (node (lf 4094124061) (lf 8043708259921224646714) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 1071965571623272518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243499579) (lf 9002758783581515202574) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 97318121824421) (lf 9371720695450234617886) (lf 97318121824421) (lf 97318121824421)) (node (lf 1450145) (lf 9372062995410194464846) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 127552745177192) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 9076545764274534137878) (lf 3383707) (lf 3383707))) (node (node (lf 7583703087) (lf 9150539916047970631720) (lf 7583703087) (lf 7583703087)) (node (lf 114912724082829) (lf 111060070252577) (lf 114912724082829) (lf 114912724082829)) (node (lf 65978214719560) (lf 1098989368880562250) (lf 65978214719560) (lf 65978214719560)) (node (lf 3424599) (lf 1044943976207810630) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 111060205011083) (lf 3473785) (lf 1099005863434027112) (lf 111060205011083)) (node (lf 3624304691) (lf 9371765739143089799212) (lf 3624304691) (lf 3624304691)) (node (lf 61028197556239) (lf 1157522970298957838) (lf 61028197556239) (lf 61028197556239)) (node (lf 68177238007884) (lf 1107963583054921742) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 12147990675) (lf 9150539902853831098384) (lf 8781560004074392862770) (lf 12147990675)) (node (lf 9076653869361651826838) (lf 9298113875234985246772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852466261) (lf 135250937389174) (lf 7852466261) (lf 7852466261)) (node (lf 16980549845) (lf 1126015364959780946) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080563215) (lf 9150296715071022415900) (lf 9003074072938827055186) (lf 2080563215)) (node (lf 4228341807) (lf 9372080998813587701818) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 1044950569250865185) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672121417788) (lf 7748542316153569624078) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 475180) (lf 9297978755151535980574) (lf 475180) (lf 475180)) (node (lf 14362984647) (lf 9298276037806919712880) (lf 14362984647) (lf 14362984647)) (node (lf 14967038111) (lf 891795198718820374) (lf 14967038111) (lf 14967038111)) (node (lf 3375401) (lf 8707773012386257649686) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1171471) (lf 3539327) (lf 9002812839971183280166) (lf 1171471)) (node (lf 101716973740197) (lf 9298122878036193493036) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609439694991) (lf 1107974028549603342) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826572574767) (lf 108862658150470) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447049751) (lf 9297861658262689251352) (lf 9076861031641613434930) (lf 47832447049751)) (node (lf 12416622761) (lf 8855364996966898057270) (lf 12416622761) (lf 12416622761)) (node (lf 65426781003847) (lf 1157555957258895398) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775308983) (lf 6567716508253387145230) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270365) (lf 9371765730346996776988) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 9371927884122838220872) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 1157555961688080488) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186634616894) (lf 9076842997451894620174) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1062952877965025420) (lf 8855364983772758523934) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 972891882211819656) (lf 17248321672) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 106390194915959185433296928) (lf 134151425556596) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506485) (lf 9003074039953478221846) (lf 3506485) (lf 3506485)))) (node (node (node (lf 113811198697611) (lf 7600761199080276983824) (lf 9076707902657212792870) (lf 113811198697611)) (node (lf 31339772698647) (lf 9371846805035894243374) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436465169) (lf 1071945232067444758) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 1098969577939697702) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 7822194189957278826520) (lf 9002956972751445442630) (lf 118209782210711)) (node (lf 1007675) (lf 7527172404258653405242) (lf 1007675) (lf 1007675)) (node (lf 122609976631447) (lf 1157555958064201778) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775554793) (lf 1062939681543258126) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3624255527) (lf 8043744272225569259548) (lf 3624255527) (lf 3624255527)) (node (lf 1564861) (lf 9372026965513663807564) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1157560360539963508) (lf 8389369941) (lf 8389369941)) (node (lf 1056893) (lf 1071946881334886422) (lf 1056893) (lf 1056893))) (node (node (lf 105015105872015) (lf 9297996775047603634216) (lf 105015105872015) (lf 105015105872015)) (node (lf 981897982156300426) (lf 88520216641550) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941737) (lf 1071954576976756786) (lf 1941737) (lf 1941737)) (node (lf 3457357) (lf 1125991177314582566) (lf 3457357) (lf 3457357)))) (node (node (node (lf 97316510998665) (lf 9297870661063897497616) (lf 9003083055948826001446) (lf 97316510998665)) (node (lf 135802102669479) (lf 9371765743541136310324) (lf 135802102669479) (lf 135802102669479)) (node (lf 8855378520966094717072) (lf 141300533067846) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445818463007429755056) (lf 1071965572361470022) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14563877001) (lf 9371864807339775852568) (lf 8707908148962381332554) (lf 14563877001)) (node (lf 8389107765) (lf 9371873833230728282170) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 1157560357452955718) (lf 5973401625) (lf 5973401625)) (node (lf 69277487677498) (lf 7453286324582622838798) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 97318121824393) (lf 8043564129339985739806) (lf 97318121824393) (lf 97318121824393)) (node (lf 5704884297) (lf 9150666041026793046100) (lf 5704884297) (lf 5704884297)) (node (lf 6376087639) (lf 135249326571638) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 7748434234160559046678) (lf 3457297) (lf 3457297))) (node (node (lf 3288670225) (lf 8855419032465845207080) (lf 3288670225) (lf 3288670225)) (node (lf 130306155323533) (lf 141302814572648) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712081641) (lf 1071972169162801234) (lf 16712081641) (lf 16712081641)) (node (lf 3440993) (lf 1107994370991112262) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 110511187435657) (lf 3375473) (lf 1071967772995338314) (lf 110511187435657)) (node (lf 11879702673) (lf 9298275998224501112872) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472298815628) (lf 137449759146106) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15638012073) (lf 1108019657879502964) (lf 15638012073) (lf 15638012073))) (node (node (lf 7674638256168252850312) (lf 9297969740255699828752) (lf 7453376416366379712562) (lf 7674638256168252850312)) (node (lf 100617327796375) (lf 9298059832039456702516) (lf 100617327796375) (lf 100617327796375)) (node (lf 6040485971) (lf 115459727827026) (lf 6040485971) (lf 6040485971)) (node (lf 68727329169461) (lf 1044946173620453450) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107389983) (lf 6420178592157042720796) (lf 8781713139655863271498) (lf 6107389983)) (node (lf 12685107373) (lf 8043744288718243676218) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 1044946175029739594) (lf 5973286937) (lf 5973286937)) (node (lf 139654890217658) (lf 9002812826777043746830) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 97318121808009) (lf 8043591150937750011934) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 801718808124735502) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 9076599807470062682134) (lf 3473689) (lf 3473689)))) (node (node (node (lf 112710479093899) (lf 3416479) (lf 1099009161968910446) (lf 112710479093899)) (node (lf 102816619585683) (lf 9371783753541599313964) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 945833992576573454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177901) (lf 891795198987255830) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295670937) (lf 9372080975723843518480) (lf 8707809056576439468082) (lf 14295670937)) (node (lf 8120639543) (lf 9372080995515052818484) (lf 8120639543) (lf 8120639543)) (node (lf 14832804051) (lf 891803990382395425) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 1126027459587686504) (lf 2023543) (lf 2023543))) (node (node (lf 6375858207) (lf 9371702679952213475356) (lf 9076861061328427384936) (lf 6375858207)) (node (lf 8523341879) (lf 9150512912042392404040) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195859) (lf 1071972168693039186) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445872513900345000124) (lf 9076707889463073259534) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351139265865973805) (lf 7822257243650597011486) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 7047094345) (lf 88520216551438) (lf 7047094345) (lf 7047094345)) (node (lf 778329) (lf 1098960781578240022) (lf 778329) (lf 778329)) (node (lf 3522857) (lf 8560235088593331830806) (lf 3522857) (lf 3522857)))) (node (node (node (lf 25290780835855) (lf 6862873421732043227152) (lf 8560181054193896308774) (lf 25290780835855)) (node (lf 134702859460787) (lf 9372080991117006307372) (lf 134702859460787) (lf 134702859460787)) (node (lf 131406606491791) (lf 90170759233558) (lf 131406606491791) (lf 131406606491791)) (node (lf 61580100878382) (lf 130852890706030) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 387339256781275159) (lf 6641539518842936737816) (lf 9224471013028577312818) (lf 387339256781275159)) (node (lf 16711622809) (lf 9298113876334496874550) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 909824986230177825) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371592886) (lf 8707538820807587446798) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319065) (lf 7896044218846057807900) (lf 1319065) (lf 1319065)) (node (lf 516129) (lf 9372081006510169096264) (lf 516129) (lf 516129)) (node (lf 999920078253867210) (lf 1157555961956515948) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204578889919) (lf 9076870019049658892302) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3288719375) (lf 9150566932148176764958) (lf 3288719375) (lf 3288719375)) (node (lf 1663051) (lf 141301338144850) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 909818393321357350) (lf 1826977) (lf 1826977)) (node (lf 3375425) (lf 9076897045045469675542) (lf 3375425) (lf 3375425)))) (node (node (node (lf 927837191354310794) (lf 6346391609265000529936) (lf 9002956955159259398182) (lf 927837191354310794)) (node (lf 65424633258023) (lf 9298086850338686091310) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965201) (lf 1125982378402258966) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991730552880) (lf 945853787678588978) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 963870386419851410) (lf 7379481339386699038744) (lf 9076843028238220197958) (lf 963870386419851410)) (node (lf 1126004373065261234) (lf 9298059835337991585850) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976533143) (lf 909835981346619425) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812229816) (lf 6567788565847425204238) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12215238823) (lf 9372026939125384740892) (lf 12215238823) (lf 12215238823)) (node (lf 1548473) (lf 9298113889528636407886) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 82472768438294) (lf 14832853205) (lf 14832853205)) (node (lf 2105593) (lf 7305658333195195957270) (lf 2105593) (lf 2105593))) (node (node (lf 1071961176731410598) (lf 9298059825442386935848) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448843) (lf 11007172748) (lf 5436448843) (lf 5436448843)) (node (lf 2007205) (lf 945864782526431302) (lf 2007205) (lf 2007205)) (node (lf 3490127) (lf 1062947379601047602) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 109961364504713) (lf 3482023) (lf 1044950573277577298) (lf 109961364504713)) (node (lf 16174686381) (lf 7527082324569524437036) (lf 16174686381) (lf 16174686381)) (node (lf 44535523139599) (lf 90169483206670) (lf 44535523139599) (lf 44535523139599)) (node (lf 136904835670185) (lf 801718808393170958) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1728659) (lf 7600896307069098344464) (lf 8781541989675883348018) (lf 1728659)) (node (lf 135802505322663) (lf 9298077846437966217268) (lf 135802505322663) (lf 135802505322663)) (node (lf 119861130461395) (lf 141302814769256) (lf 119861130461395) (lf 119861130461395)) (node (lf 68177573347380) (lf 1107996568403755082) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 1286173) (lf 7379409283991684235292) (lf 9003083075740035301450) (lf 1286173)) (node (lf 12685058205) (lf 9298140900131284402234) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 1157555959674814538) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 7748524301755060109326) (lf 2072701) (lf 2072701))) (node (node (lf 6789194545579406164104) (lf 6863008537417445982238) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5235081287) (lf 9372081014206750490710) (lf 5235081287) (lf 5235081287)) (node (lf 8523603999) (lf 1044913188003184654) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 8707754997987748134934) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112711552868493) (lf 3539325) (lf 1126035157779693686) (lf 112711552868493)) (node (lf 102266796662930) (lf 8855355984270085161004) (lf 102266796662930) (lf 102266796662930)) (node (lf 131405666967751) (lf 1062927584633036814) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484301) (lf 1062931984827645974) (lf 16980484301) (lf 16980484301))) (node (node (lf 116560313385106) (lf 6862891440528599253016) (lf 9224317890641246437426) (lf 116560313385106)) (node (lf 3825541145) (lf 9150422830154240180278) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587207) (lf 1157536166049300518) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826975031351) (lf 1126029658610942060) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 855771900802154638) (lf 9371720694350722990108) (lf 9076897092324469669996) (lf 855771900802154638)) (node (lf 12819325111) (lf 9150539933640156676168) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 1098993766457311314) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243729007) (lf 8781596013080202592270) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 103915460010125) (lf 9150422816960100646942) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912455614601) (lf 134151224172660) (lf 114912455614601) (lf 114912455614601)) (node (lf 761937) (lf 97867541839922) (lf 761937) (lf 761937)) (node (lf 3457327) (lf 9076743922658138800150) (lf 3457327) (lf 3457327)))) (node (node (node (lf 96216999387275) (lf 8043465042451602014224) (lf 9076689888258703278118) (lf 96216999387275)) (node (lf 12685058213) (lf 8855274920576303972398) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125297806) (lf 1157533965952270358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 801732002532704294) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 118207768879251) (lf 7822131139562495524888) (lf 8707773038774536716358) (lf 118207768879251)) (node (lf 8254890043) (lf 9298140897932261146678) (lf 8254890043) (lf 8254890043)) (node (lf 119311441748167) (lf 945853789087875122) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393817) (lf 9224047654872394416142) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 12148088997) (lf 9297996768450533867548) (lf 12148088997) (lf 12148088997)) (node (lf 499745) (lf 9298113888429124780108) (lf 499745) (lf 499745)) (node (lf 1126021967331868874) (lf 1126029660020228204) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140204310388927) (lf 747687708163620886) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7449600047) (lf 9372080983420424912926) (lf 7449600047) (lf 7449600047)) (node (lf 6040420427) (lf 141303217193070) (lf 6040420427) (lf 6040420427)) (node (lf 1810593) (lf 1107976776926019622) (lf 1810593) (lf 1810593)) (node (lf 3506497) (lf 909818395200405542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1225023082331373585) (lf 6862900443329807499280) (lf 8781695105466144456742) (lf 1225023082331373585)) (node (lf 93694038668630720082395158) (lf 9371927869829187059758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027448465) (lf 141298385584166) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107185) (lf 1098976175009464370) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028833030774806) (lf 9297942723055982067736) (lf 9224434995226674561094) (lf 10330573028833030774806)) (node (lf 1548349) (lf 9150503897146556252218) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 1062958374515998790) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979483) (lf 8560036925811680657422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1333096279248805926) (lf 8043537107742221467678) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1515697) (lf 9150666037728258162766) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 108861047504966) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 8707610882799672016918) (lf 3482023) (lf 3482023))) (node (node (lf 1071961176664227982) (lf 9371864816135868874792) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7315529805) (lf 97867340546098) (lf 7315529805) (lf 7315529805)) (node (lf 66528037642281) (lf 1044946173352017994) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490133) (lf 1125997774384349234) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 9597722763) (lf 3408249) (lf 1108000968060878930) (lf 9597722763)) (node (lf 8855234388183685070992) (lf 9297969755648862617644) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 43435743043599) (lf 1157516373229092878) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 1062927586781134862) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537345171) (lf 9297996761853464100880) (lf 7748542335944778924082) (lf 10537345171)) (node (lf 9076653869361651925158) (lf 9150512901047276126260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119861130453138) (lf 141303217422446) (lf 119861130453138) (lf 119861130453138)) (node (lf 16712114389) (lf 1071972169431236690) (lf 16712114389) (lf 16712114389))) (node (node (lf 14832607389) (lf 7895918118056491204636) (lf 9224480033421971603530) (lf 14832607389)) (node (lf 16980091037) (lf 9372026955618059157562) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 1107996567665557578) (lf 14564368537) (lf 14564368537)) (node (lf 68727329366077) (lf 9002902898769591320590) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959808045) (lf 7896026205547059920926) (lf 3959808045) (lf 3959808045)) (node (lf 117661570236615) (lf 9298276025712291807322) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967070879) (lf 1125977981296001038) (lf 14967070879) (lf 14967070879)) (node (lf 3359007) (lf 9224263832052555104278) (lf 3359007) (lf 3359007)))) (node (node (node (lf 918828891648401546) (lf 3441023) (lf 8560090982201348735014) (lf 918828891648401546)) (node (lf 1387141674337476658) (lf 9371873825534146887724) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 131405532717255) (lf 1157555955648282638) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399170220) (lf 1125982379610947606) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 30238650343447) (lf 7895909108658213191704) (lf 9076843017243103920178) (lf 30238650343447)) (node (lf 12416639145) (lf 9371846809433940754486) (lf 12416639145) (lf 12416639145)) (node (lf 48934106488855) (lf 1062940778772611105) (lf 48934106488855) (lf 48934106488855)) (node (lf 69277219209270) (lf 1126034056657453172) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 8191210140627843072142) (lf 8043591149838238384156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819292335) (lf 8855419050058031251528) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 1157562557281550418) (lf 121510733439179) (lf 121510733439179)) (node (lf 69826975227999) (lf 8707908115977032499214) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 846773498580074636) (lf 8043699237328807100446) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128107132035209) (lf 88520753479702) (lf 128107132035209) (lf 128107132035209)) (node (lf 729121) (lf 127554355789928) (lf 729121) (lf 729121)) (node (lf 3391797) (lf 9003056025554968707094) (lf 3391797) (lf 3391797)))) (node (node (node (lf 113811198713999) (lf 6862891436130552741904) (lf 8707773021182350671910) (lf 113811198713999)) (node (lf 1499191) (lf 7600959373956556062766) (lf 1499191) (lf 1499191)) (node (lf 5436465229) (lf 1157552657650221078) (lf 5436465229) (lf 5436465229)) (node (lf 131957436039342) (lf 1044926382411153446) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 100615985488019) (lf 9297870665461944008728) (lf 9224281872839343685702) (lf 100615985488019)) (node (lf 483379) (lf 9298276005921082507318) (lf 483379) (lf 483379)) (node (lf 119311441649815) (lf 1044932978742722610) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 909817294212382734) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30239724216359) (lf 9371864809538799108124) (lf 30239724216359) (lf 30239724216359)) (node (lf 401441) (lf 9371927886321861476428) (lf 401441) (lf 401441)) (node (lf 8389369947) (lf 1126030756914511905) (lf 8389369947) (lf 8389369947)) (node (lf 9445881518900173848766) (lf 945846091768283158) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 97318524477583) (lf 9371765736944066543656) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410282221707) (lf 141303754063990) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105553) (lf 945853787410153522) (lf 2105553) (lf 2105553)) (node (lf 3457353) (lf 1071947981786038310) (lf 3457353) (lf 3457353)))) (node (node (node (lf 97316511015049) (lf 7822131135164449013776) (lf 9003074048749571244070) (lf 97316511015049)) (node (lf 101717107957911) (lf 9372062977818008420398) (lf 101717107957911) (lf 101717107957911)) (node (lf 16174948553) (lf 141299190890546) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014928) (lf 945864782794866758) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563877015) (lf 8855274908481676066840) (lf 9002956974950468698186) (lf 14563877015)) (node (lf 8389107771) (lf 8855364999165921312826) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 1157555959406379078) (lf 1777753) (lf 1777753)) (node (lf 69277555056730) (lf 9076545759876487626766) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 101716168335525) (lf 6715398556030482104350) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105521) (lf 9372081009808703979598) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 129751768432748) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 9224119716864478986262) (lf 3375377) (lf 3375377))) (node (node (lf 3288703017) (lf 9298113868637915480104) (lf 3288703017) (lf 3288703017)) (node (lf 130306960629963) (lf 141300801306698) (lf 130306960629963) (lf 130306960629963)) (node (lf 65978214719528) (lf 1107996568135319626) (lf 65978214719528) (lf 65978214719528)) (node (lf 3539287) (lf 1062958374717325382) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 86321394720907) (lf 3506553) (lf 1126027461198299240) (lf 86321394720907)) (node (lf 3892740147) (lf 8043618180232095678508) (lf 3892740147) (lf 3892740147)) (node (lf 61028197523471) (lf 891790796242821134) (lf 61028197523471) (lf 61028197523471)) (node (lf 68177238007852) (lf 1125977981564436494) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 14295474323) (lf 9298113855443775946768) (lf 9002920932959310135346) (lf 14295474323)) (node (lf 9076653868811560468630) (lf 9150666023434607001652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262711230546) (lf 141303754293366) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16980549813) (lf 1062977064804384872) (lf 16980549813) (lf 16980549813))) (node (node (lf 4228112407) (lf 9297870667660967264284) (lf 9076861049233799479378) (lf 4228112407)) (node (lf 4228341791) (lf 8855355999663247949896) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 1044950573076250706) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 8560199055398266290190) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 475182) (lf 9371765731446508404766) (lf 475182) (lf 475182)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 909809597228335126) (lf 17114587343) (lf 17114587343)) (node (lf 3408169) (lf 8781559988681230073878) (lf 3408169) (lf 3408169)))) (node (node (node (lf 25840603766799) (lf 5756068777307456864272) (lf 9076599816266155704358) (lf 25840603766799)) (node (lf 12416622771) (lf 9298140892434703007788) (lf 12416622771) (lf 12416622771)) (node (lf 131405532717199) (lf 1157560353694859278) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856700463) (lf 111061681406026) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29688827412503) (lf 9371648634557661675544) (lf 9224434984231558283314) (lf 29688827412503)) (node (lf 12416622745) (lf 9150512902146787754038) (lf 12416622745) (lf 12416622745)) (node (lf 47834326425623) (lf 1157559255793827878) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310192311) (lf 7305586271203111387150) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270361) (lf 7379535384781250838556) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 9298239987019668127816) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356819) (lf 1157559260223012968) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186097745982) (lf 9224416950041839468558) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1062952877763625100) (lf 9371873817837565493278) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249747592) (lf 141300532838470) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1827037) (lf 135250937184374) (lf 1827037) (lf 1827037)) (node (lf 3359031) (lf 9076861016248450646038) (lf 3359031) (lf 3359031)))) (node (node (node (lf 783713206245908618) (lf 7822122127965194256400) (lf 9224281855247157641254) (lf 783713206245908618)) (node (lf 65424767508519) (lf 8855355985369596788782) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965261) (lf 1157555956185153558) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 1107976777194455078) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003801809042) (lf 7895981166252251250712) (lf 9076743949046417866822) (lf 819742003801809042)) (node (lf 138001394393267) (lf 7600959380553625829434) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804116164807) (lf 1098976176418750514) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 1071946880798015502) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 100617059377319) (lf 8855419025868775440412) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564857) (lf 9298276018015710412876) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1157562559563251828) (lf 6241820701) (lf 6241820701)) (node (lf 1056889) (lf 1098968479099158550) (lf 1056889) (lf 1056889))) (node (node (lf 131404458746023) (lf 9371783751342576058408) (lf 131404458746023) (lf 131404458746023)) (node (lf 113263389532298) (lf 82472767594518) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007273) (lf 1098976174741028914) (lf 2007273) (lf 2007273)) (node (lf 3539277) (lf 891810593760657458) (lf 3539277) (lf 3539277)))) (node (node (node (lf 114908697043081) (lf 9150359758868735950864) (lf 9076870032243798425638) (lf 114908697043081)) (node (lf 135802102669463) (lf 8043618184630142189620) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728595) (lf 111061681578058) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1098987170125742150) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576584) (lf 9372026936926361485336) (lf 8781695125257353756746) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 8043735281518988918842) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 1126008766681628705) (lf 5973385289) (lf 5973385289)) (node (lf 140204713140443) (lf 7748434229762512535566) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 128104984289447) (lf 8855220868584682405918) (lf 128104984289447) (lf 128104984289447)) (node (lf 630857) (lf 9298239993616737894484) (lf 630857) (lf 630857)) (node (lf 6376087631) (lf 137448349827194) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 8560090973405255712790) (lf 3490065) (lf 3490065))) (node (node (lf 7583703081) (lf 9298140890235679752232) (lf 7583703081) (lf 7583703081)) (node (lf 130306960629901) (lf 141303083008108) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 1098993766927073362) (lf 16175145161) (lf 16175145161)) (node (lf 3473761) (lf 1126008769500627014) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p39207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aec20084070032493c2ef8d490c2e28740178031111a24f456682b1055a275c53e91872381493e2e685d717521d8c3b28adb0ed22b543318ab706fa2aec203840100321d9c56c85ed1a72185c50e802f0062223449e8acd05660ab44788a7d0132000a926c5df1a91491e0508002933f1d943b18adb0aca1da456a8467040205043b38ad90eb20de44cf4acd8eca1d8c56d85650ed22b54233820102821d9c56c875906f21a04280899f8db620643b6877b0ffa01ac2de8125007a486c4cf46638bae174c33185eb078a1d8c3b48ad50ece2b6433185ef13ae0024446800b11e22b3492387630ed22b54233876715b2492e2849249827e48de0378ac38ef61db43c280f0825702d43b2876315b61d642e2837906ca159418185bd06b604ac099899e8cc72ea43b1876915aa1d9456d85d70b9a198c30b8615143a2aec203802f0062223449e8141040215941818ac30ef21dac3c78110a3df00a40014ac3805e22340a091ee8cc72ea43b1876715b21da456a876515b61d645e58d39076a491c331880b0eda20645668ac315921a0428086da95871d8c3b38ad917522f2c5668d39076a33c41cf8ac309f60e42566c2b10566275c00588f095872ea45e58d39076a1d8c3b48ad5248e198c405876d10321e145d5876715b21d9456d87590db61b643418acd14fa03bc91b466397521d8c3b48ad50eb2175c2e685c50cd2198c22f845b08ce18e455d8ac3111a101c0388450a48f07fc10089d700122232566c0b50d4e2ea43b185d30b8a34e41da8cf109e6131c56651ef88ce01ba5d4c7630ece2b643b28adb0eb20dcc1b683650c2647bc2f285dd0bc61b0c5d48d411a7e1b4434086830d9e2b2453e80a101520954053893d045e23c42b2830301e21e0c3b588250e3a491637682e8a48714d468252418402119c334523f85fa1c7a91ec3030aca1b6c38f923b902e48e64138824a46f029c4785235893e1fac40b51ef8ec61da456a876715b217b455b85ef13ae17ac30987590bae174c1bb837306ca17941e281910012002c0b3888d11e2050410084670566142407887850eda1dec405806d0cca00f48f747b98f72206c41452338ee61e2a918c14b032148be0458132a45b0db41b2914505cd48ae6a381cd197548a6132815ca44f13841ce52258ec6167c2ed52238ada0462910c3330269487e30586eaa43b15642be91ea925b487417b82f3125948764948301129d47ae8f58110a3eb17143b191f4a4370d942e28134a433006400152178b7a1cf441887f8a41305142b69208a42b1dac3db823aa4230cdc90852138ec61da432a5211840a057c0f2520f828a0c24197837aa41b0234115520b840606f2904c5930bb5481e13482208cfb1da423b867ca40b09a41368e4ea40717142e3837aa4031da433e51ff87a6112a8fec7c906b547ee0e1819aa3f313641ce51f78cbe191a8efd1df06b504c60a18130a3eb195422851f38ee620128f8c15f052947be31c81eaa3db1db440c51eb8b7a1e3c41387faa3d31f248f3c8270f5108de18d8236a3cb027c00147eb904e1faa400c771100216f28f1c535021947862e0844aa3bf1f1c418c8331061476680c8531201908de17882a104360d6c8ec8236a3bb209c3db51db84760d6c8ecc7b7104e1f228ebc32f23ab0cc40b351d38bca06f28e8c10f0155473e1708281045d473630786ea91ab235c34188d4a3972fac5f3837aa393082c186814b036d32866508ca306f5471e0a391a30ba60dea8e2c11104761e448e1c81b0f7147060a5830d04a946fe2ee83c4a37b17740dc51bb8bca1002097c143025d46e63a58654a36f05dc0b251b5867e1d0c0f551b3857202aa8d8c32f05c546ae05591ab016146be0d0819aa35b092411651ab8a2e468a8d4c2490155469e140837aa34b051c28d80fea347051c07f51a186620ba28cfc143066604ba8cec3032329466e124822aa3331d0c3645197811e000a3a0c75b0e8146563ae856506b604443e49193904e1e3a8c8c7610cce463e1ad880d101e1f32404c82710111fce41987f28fc320cc3f04a618ed21d943b18b770c7a2dc2505c765141629828a2c1550ed21d943b185cd0b8a0ddc1b2914522da1c14329865503ca017421f8547231b0254001518b8396067a8c4c11b021946063b487672301461e0468002a30b04740865183882e0f428c0c5f10be62e228bfc093000545f63b487630ca5455e25e8392a28b1d943b187050eca1d8c28f91570e0e0b248bc8d2922ee354c2f39144a2f745dc6a95179859244ea8bbc49b090d45d6341821ea2e70b5c8af5171839a066a8b7c08b000545b63b2876306da0d948b5c2e30e0d45a60e9815ca2cf126c6ae51578eca1d8c2a191570e0d45966aa841519f9458e1f283cea2c30994632515f84ce08828aec09d0005283600b806294171da43b28a0d1415455e164913b22ae456e2f28c96a2b306841f28636a2af343c28f8d4722ab0fb41e7515384ae05728a8c7670ec6137c360514f85ae08828a6c01700e2018a8a5c095045d45262eb85c5012613841ce80e7089e016c0014a0d8ed21d9430c861b14e5282e50686151415451e0488002a28b44ec64b5143802e000a8a0c6c1051613b289fc4e1092d44f60e68c5ea27707340cf5139839a34f289bc46303fe17c4333513586ee0dcc0af8190a267175c2e983950775) (ReplayFast.packedGroup 6 0x1d642eb85cd0b8a0de49388029004e005c01180191486259c90d88a308020c040fc813d0aca2734232861302062e542a586ed0e3a20943b592738ef201ba938c7690ec6175c2e6837906da100c1eb801b172a046490d896702062732937c78f24b549b615986d724d703c440f926990061e22655ccab074a44e689c8cb4995732ac0e68cf6a4cf006c00152658be22f22931c7690ec6078432a526199da342420a8d3ca4bf03548d1525d85261b0a92dc303022149660478492a47f1a0c91f52578ee204fc3c480f0a4ab16f4035877d0ffd494e3cb87f8a4a31e1440d87fca49b005c90d477d8ede1df23cbc8330f2d47162e985c5011e022c276516181e22bcc0884cc184ae1ada5d4c2db04412d862eb837906ee0e64007801f00a202125aec4ad09092d5e62d8cdb06e60d9414c8d4b04d204aa5a8c1290bce178c4eb88fd19251ee63dc823896471d9c3b186c295ab03cc04580e293df33c469184bd1a9523f63b487650ec623f44f78ba0959b14cc2444ac987da3462548c7670eca029405186a494fb1d943b1876717461da45d085d70ba60f145a385ed179128ce27686c093df186452341c18eca1d8c3b48ba106ee0db40e08a470c322ffa47ec7690ec623f24dccce322c2330247ec6150c36290a404c7670eca027c04e86a482531d8c3b28b6302522b543b48b5d1012185c4eb8a3290132b5447e880892af005c8c348fd9592493244dc11d18592026094880915aa275a404c12915aa1d8c3b38b610eca2d8c3b48b5d06ee0dcc51986171a7217b42f78b2313de06540048bff0ed21d8c5ae889b08ce2b543b28b631466185c5d5830103f61d6401b8ac900de00643bc8a7d0ed6209438c412995aa1d8c3b38b610eca2d8c3b48b5d025227bc2f788091466185c2f08d38901305443b3876316c21da45ae812913de17bc3b28b6315221a0c2f385e11a7d04a63b1876716c21d945b1876916ba1d640948b230a0a118c2f688091466052c5488683159920260fd86170602069c33488090f5104a63b1876516c61da45ae89570012226c0a0820108ce01bc3bc876b0f5204a4548814b1466185c18081a682531d8c4ab800b11fa002444d876716c21d945b186830251255e5d487630ece2d843b28b6312ae1a0c3408a9116a2052c05485d706f20ddc01d8039002e021a4abcba90ece1d8c5b0876516c6175c1bc83771372226c043801716ae255c01c85650606052c54882ad177f04f48e24b5797522b543b1876516c61da45ae802b177d26e656a87630eca2d8c3b48b5d1372052c519861704a635224dcc7690ec62d74233820102821d9c5b0876516c61d6454882fd055a08ec3db876b0ef21f24035835b007a1d8c1bc921b16ad04a63b3876316c21424156876516c60bf43b48b5d08ce08040a087590b8a0de41b2823b0f6e1dac3bc87830f9201ac076835b007a02d4094813713712ea656a837706da06f45d4524f8a1203c25d4cba90ec61da45ae8ad50eca2d8c5dfca330c2e179c6a44ba98ec61d9c5b0876916ba2ea42f68b230bde27bc91b8ad50eca2d8c341868115222d440a58a33127a2efa91bc5d706f20ddc0048088975317845d4521584ce04aa5d4c36d15aa0ddc3b1876916ba1d945b18d390c2e06f45194ad595aa28762f287650ed2287431b4ad58ed21d8c3b38b6116ba2b5456485dd17522a4415685e31a7e2eb42f685ef164627bc004800b113623f410084670a1248da5d4c5e317512efe054895697531d943b4863703662b5456485dd0ec61d9c5b08b6316ba0de41b9836d1a7e2eb412a85ed0bde023459189ef0012002c001889b11fa005c01282010566486c61d8957233a2d5e09189b895931d9c3b18b610eca2d8c341868115922a42579c78f104e1e0a56ac7670ec62d843b28b6315e61a0c56a8a9095e71d943b4863703661d9c3b18b6116ba0ddc1b985dd032a27bc2f785e31a7d2b663b7880c95ab1d943b1876716c22d8c3408ac996a202a4053895711fa04f42b2830302221424159878f0ed61e0c0784ab78042000a53ec6ed0ec61d945b185cd0b8a0db41b282e90a962bcc3798b56943b0ddc1b681b693af0ddc4cfc36d037124f608781a10c2e00ec5ff48f18ed21d9c69f8c9b03161842446cbbf074a2f22331c80f0fad04ae3b1876915aa198c55b84630ece2b642f6876515b6223450e86170eb207ec334880d0ede1ffc3e6880b0eda1e144cf8ba91a921a0c53e8ac911e20acc09f89d70a0a02a4076812b127922363b1876715b22ea43b28adb06ee0db4446868314fa05440dc4abb8ee61e9a446c763159223c44cf876915aa2ea43b28adb0bae17346a48615157622342034ac993ae1d8c3b48ad50ece2b643318ab70bda14143b28adb0eb22b240538a7d159b0bf415686db242a205a564c9d70ec61d9c56c876515b61a0c564499f8bbe2b32446c7630ed22b543b38ad90cc62adc2f6850508c61d6415986db10321db44cf813f0ef624f4015888d040201ba4cfc7630ed22b543b38ad90cc62adc2f685050eca2b6c3ac923d133e1854446802f15752b3633f89d70ec61da456a876715b2198c55b85ed0a0a2ea43b28adb0bae173469c86170c2a287455d8407005e00c4446893d133e0acc15688f11593029c53e49d78eca1d8c56d876715b22b24340876915aa198c55b85ed1752175c2e6837306fa)) (q (ReplayFast.packedGroup 6 0x13bc3b586a7102e1b5a3f7c7650ec61da45d083030aca04f43b38b9f0eb21a0438d882d0ee21e5492d47cb8bc6101a3c7c8fd17fd02a63b187690eca2e84054876b0f1e1ede2b2813d24b51ea647e81288f3f1a0c156823a8f0b04f408840a98ec61da409e8767173e1e0c05488ff0a120acc07640a9815201a45f140a980d203cc5da40698eca1d8c3b48ba10ece2e7c03488ff027e1424159878515e61e143b287630ed22e843b38b9f01522a8c341879f0006022c4048c628f0b1d943b1876917421d9c5cf80a915461a0c91789cd00d223fc15985090eb20dcc1b280b5016e04ac3c282990d4e1b5c40b876b0f1e1edc3d489668f6f04fc2b2925a8f531d8c3b38769173e01a447f82b30a121d643b28ba101522a8c34180b5245e273405b812b06e60d943c282990d4e1b5c40b876b104a1edc17e836d04721e7c001809f1702157438d86ed05b644f23cfc7650ec61da45d08767173e02a45518683004a009c521863702522d443cf47858ed21d8c03488ff245e273405c8b8d016a1d945d08767173e02a45518683181a174c2e280db09de0254001801923a2259c0128027148618dc3ba879f0251036e3b3876305121b0a054c0db0ec61d9c3b48b9f00d223fc1598509027e1d945d0808d0152000c07887830f0a1dac3b6878f0ef6496c4b38025003e009c52188a3025207e4230806e8f471ff43f7476f901e1e8a06dc0db0ec61da45028c0d02ca1dbc33f87a88f9304fc8b047a98ec61d9c3b48b9f00d223fc284813f0eb20dcc1b287a90f911dbe3b1876901b6281460681550ece2e7c03488ff0566142409f837306da0954078878702a21dbc52187a303ee05ba054c7650ec61da45d085650aba259c0548b808f531d8c3b4922f139a1d9c5cf806911fe0acc284813f0eca2e843ac836d06ca02d404580ed00061e143b682e30f962c5c17b831f06b607f40fb88a30042290a06dc7630ed248bc4e68c0d0ece2e7c03488ff0566142409f876517421d641b987a92382290c18080db016a022c07680df0f0a057c3b68a750f960ca40f8835a81b70dcc3d491c1181a0db412a81790bc21d8c3b48a430eca2e843b38b9f0bae174c2e6837306ca0f1406d8b410d0222345c0839b073212ac93c84df05311ea63b18769245e27343b38b9f00d223fc284813f0eb20dcc1b2867f04a61ea462480b702561f2614c86a724d91ea65a887630ece1da45cf806911fe0acc284813f0eca2e8405a808b01da000c3c180270ed6259c2b2926e81b71d943b187691742290c180922f139a30343b38b9f00d223fc1598509027e1d642eb85d306e60d941e28b41111a0e641cd927902be29d419481f106b61f243e5876b0eda1ea440c81a70dae23f43538129053249c406d8002a4f31d943b1876917420c0491789cd181a1d9c5cf806911fe0acc284813f0eb204ac0b380b7064a49e445181f924fb0d6c07787cb24f7206c3c252798bae0de41bb8057010d49d62e2837906ca0244099522fa49a48bc0014af392ce159492d8af301d949ce3e5835aa49b0de4926522f8b8a0de41b2922ea27b0b9c58b4c0d981a45bc3b487650ec60de41bb8365002e49d40f2921b14ea273401f88a300460084094863711fa44f465d4c0d8ec61da403488ff181a49cc93a80030ed21d8c2e2837906e60d940468133052a273405b812aa4ef0dcc1b6808d04a949d63b287630ed22e842e685c506da0d9400b8019182e4514174854b18862c5c3798b94a4e730343b187690b8a0de41b2803d026e04744e651e9a3d20d6a8bac4450ca544f63b4876306ee0d9401e9174981b312c3b4876306ee0d9489e8c0d22eb07948ba513d989644f40e18bb900d201c4006922d82d2056289ecc4b0ec61da453a8655227945d60e58a74904f1ea4413877895231da43b185d723ea19623f7c5610b791f163c2881b0ef51dd62eb85cd16a2178c20040cf8ee21fba034c069019e1da43b1876517421d642eb85cd0006005c00c8a9112ce04f42b2830324b61e543b8882d0ee61dd438f8b510c2610023b9c7650ec61da45d08767173e1a043418b81014e2a8a067c0b50ed21d8c3b28ba10ece2e7c3ac80cb012e033c0668091139a259c5c6812b0d8e13ec35682a7064a338c0809175162e1b5c916882104e61dcc3e251c783a232f23dfc8330f7d1dd63b287630ed22e84181856506f2486c4e680b50ece2e7c3ac85cd0b8a0db41b28c3b020604040918b95162e152c17186ed228a086438d8cbf10460a1c3ba812b0f7e0a9c137406986ee0dcc1b6836500d2471a548c7650ec61da45d0876715222e7a034c06900060de43b287630ed22e843b38b9f0eb217342e28365011e026c04c809702662e0455186a512ce27342ae868105fa2eb492d879502061dc45ca882d0a921bb438d406986f21d943b1876917421d9c5cf85c506ca005c09b89cd00d2259c548c0a51522009c0128b81025218dc52186810f3f186c6a440698276005c3b287630ed22e843b38b9f0eb20ddc1b285650606496c3c7876b0f3e1f240348a4324e6281415881f706b60ca453a81e502aa05ba939c7630ed2002c0028b41114607e493940698eca1d8c3b48ba10aca04ec92d878f0ed61de41818767173e1d640108029114604a4230806f00d207f4502800b1682141409291eaa4e7119409e9272a4e31d943b187691742) (q (ReplayFast.packedGroup 6 0xf0c504800b12020acc92743c3856205ca0ffc0a103820ed41bb836503fe05e40f5816283ff34f461687650ec60ddc1b281ff19690706050838700621d943b18767174601a43ac837706ca2d1c23185ed0a0a0eac47887d9100620442f08c2d0382229c008820102f2199c65a863903ff074c47f41c18bc21d943b18b4706f2175c1bb8085038202840ff839a83831d943b180310ba6173425581c1170d07fe05085e100d21d943b1876717462d1c2f6808f09c2000c3b88c56838301a43b287630ece2e8c2f6837d09362d8c6908023232d02860ff87630eca175c05085d3077a07045a385e1111907062eb87650ec617341e185dd080e07045b141ff8eca1d8c1bc85c506ca259c0ff85d706f2028401887650ec6174c2e683730eea006400183bd0116023c5a380ff0956223405985e124ed1dd63b287630bae0ddc1bc80a1010e229c3b485c508962ddc0208c25184210543298c368ed7006401a41ff8eca1d8c3b58775139e07fc001477586f2486a3b5c7650ec60de42e2836512ce025c8e2808f011a1e543ba41ff8ec61d942eb837706f2028404388a700d21da42e28019004a009c2258a470c6e2d8c5bb86190ed502863b1876500d21d9c5d180a10bda2d1c2eb85d30bd60eea050c0a1031600bc3b18765124e229c0a081ff10061dfc03741ff8ec61d9449388a7014207fc017818b0ece2e8c03487590f4a20443338639113605540c28a09125f0ac40b849278142062c3b287630ece2e8c0048007141224043c4c2b1027e1424078878910061e940b9402f8eca1d8c3b38ba300d20de42eb83770b6616bc233845f114e2d8c0428009000e00bc0168a091202291c4b582b10f170bfc3e441ff8142175c2e983ba831701a43b2876303fe08045048009114d02863b2876303161e2c050489b8bae17141bb836511351e2e0c587670ed203a43c58611030a003c497916e8f171d943b1876717461d641598b470a0a062c05a813f01de01a4231878b0fa620141bc85c506ca249c2de895312cf04d44e74953824a30b2493c7650ec603a41bc85d706ee022c0078003010a008c00c8b6307d634220c5c7650ec62d1c1bc85c506ca04dc4e7818b1202254c4938c5692a7062c3b487670c2206144a9800f125e000a4a9c7650ec617141b28379026e254c4e7492f8bae0ddc1bc80850ed21d943b185c506ca008c010801916c6177422581e511fa29e432c922a83171d943b185c506ca0de409b89cf0ed21d9c4978611030a062c00288a7182a1d943b1837706ca00fc0f28a7892a71d9c3b1837306ca023c04691c5052a1b1c4b3492f8eca1d8c2e2836506f204dc4e78c2d023a315a493c13b0eca1d8c3b38ba30a0a01a42f687590ba6171415980b9171e13cc353926b0db1226e22881ed113523fe0f68a7891371d943b18b7700d229e431f87650ec62ddc3b48a790cb2010c61b480990221fb6401877e80d70804233806a8f2b1d9c3b186c08ee31d943b1924d002e226c4e7403180621dc2050c0f3120100c601880a08eeb046c4b3808b01c100c65a8837706da00c41fd85e7037100c63b1876516a200c44b580290eca1d8c1bc85cd0b8a0d94001808f0116151c0998b9b0206273a1e1c0690eca1d8c2eb85d306ee0dcc0ca83c3141249945a3477191fe1dc400c87748ee319fc47f87650ec61d642e685c506f20d940018809011e023404580330266178c4938a47125e0c0c09e856502221e543b8882d0e361bb42a487ec924f0d942e28379026601a43b28763124e185c4b589cf12a6259e3b287630ece2e8c2e985c506e60d942778299171e04ac35680bd18c9254e2f387650ec60d942e28379026601a430b89cf0ece1b0425689531911249e1b285c506f204cc3b387650ec62d5c69186c1095a249c4b589cf12a7040c2444927860219fc3ac8bab0bce25942ef87670ec625a4034837706e634e42f785ed124e254c004819492cb159492d871f105a2546401879491ff2d442eb85cd0f951db63b6896512a2041c490476d8eda26cc0818b1091471d943b18706904b024c89f481985ba0b5c67247ef8eca1d8c2e685c50e0e152a3f6c76312ea040c52040a98ed21d9405481288f1f463c334477380d21d9c3b18b1b0bde277a3b6c1050202272a050c37706da178c0de40698ed21d8c2e6837906da01a4050811912cd0b9e12480ae815318dc3c740a18ec61da43b68b81014202a405a80690ed21d8c2e2837906ca04cc4e68103172a0b9c47f87730eea30123b6c0a1015202d43b287630ed22e8418185650ece2e7c3ac85cd0b8a0de41b286810a0204cc4e68103172a152c2a386ed08fe1c6c1ebc8290eda0f5a3b5c0411865028605480b50ed21d8c2e2837906ca04cc4e680a102062e521ebc7ed093d02863b1876906ca171405480b506f204cc4e6836d02022c5c0508b81248a1fba050c7630ed20d942e280a9016a0de409989cd05ce23fc08e87730142006c1eb8b5118750286050800285cf1d8c3b483650b8a02a405a8379026627343b28ba10ece2e7c3ac85d30b9a142415980b9171a122c27785490d4e1bb4173867f09550b9e18185650e3648ec36b40a18ec61da41b285c5015202d41bc8133139a040458b876517420c0c2b28767173e1d642e9836d011a0b9c37685430fde2e04050809b154623fc34182ad0a1202e438d8b8d104a) (ReplayFast.packedGroup 6 0x174c2e28b1c968f024c14c4b41844228742444a098e5e1bf24e7c9cf143a282259bc0690ed21d9459b4b398e2234fa504c7650ec6282259bcaf70de22dc259ad1530d852ca63b487670bae174c1bb8373031e0ef43084b278492092c2f44b2586ee0dcc0a78190963b45043614afd9a3227cc6b14afb8ece1d945a186ef16712bce08e804a95b7266c020888a959f1b3435a49e18ed2278456785f30bde2c92567c7690ece2dbc2f88b2694b71d943b185430e0927ee4fd8d5493a31d9c4e849e18ed21d9c4f049d599da350425e8d2093a70b248c549d193a6296c4ea85ed13a127e60e591c693cb1d9c4fc89e493f733dc25e8d2893f31d9c4fc918113f529f62e285d309e61d9c67b8d3d074a29f44f2c9f9166a17bc4f24acb8a66490a500c7670ec601a45cc85ef14012b0e2e685c50a9529a65348c42945b28b450e8765025628b43788ace95631da43b2806917261bc45854aa38e221bea480c7690ec624023d4cd191a161cbc3d449fd8ed21d9c59b8b910be627f24e9c7690ece274a53ecd55098e317a53aca75154633f253aca7d14e929965ba8a650c7a2dba553c7690ece2e243558aca954733ac2608c4e94fb12f42638c5293f31da44fc4a79850e039a52bc4bf072526e652b8c4b137209a46524a038ed21d9c3b28a0294eb34cc25f8c6493f327e48c08b3294b717bc2f88a5a93a729c44e985f314b129be263839294d30d941b98297186e305c61f8c1d0e5e4852533c6ab0441298e4bd87690ec62bdc31e8afc94a3095c1104a498ed21d9c3b18a4b14aa29445278a490d5618ec6aa4a579372099c1368c4c948f293c3788a7293e71d943b18a6914ce27c637783d093c327c44f985ed13c1290e132822094831cbc32449fb8bda27ea51fc26702b9280e5ce8a030be62cfa516c76502562aac3778ab0943b1bd4379802e9413273c5b686f116d528166a3841519e1277e16e819e939f1d943b18af515fa1bbc57d49cd8e221b3458c49bf8eca04a457886ef15d5259e3b1802f14de1bcc52a437986ee00f41b281eb078e17342e2836d05d2152c4b3837914962bd40e8897486f30f1c2e685c50a960de401e921b083a25d44d580451499259e1e385cd0b8a152c1bc803d243625ac0e8841d12ce041c531493d8dde2892202c3c70b9a0db41bc811901fe175c20285c506ca0ba42a589cd137e24f429a8c08927b1da43b2893c939b0f1c2e685c50a961d946048535137926fe16e8c08927b2c2c4a4893d161d26f650f86f1147d25ee320863f00d125d629a8d5a92d70b746ad4969997a05e45e740438082010c4be49678ed21d8c4df89bd0c7a25ea4a9c2490161249e09487690eca2d2431d8a2d0c2e2d2a480ca57165218f459248ff827a0abc07848fd841a02121e0c5950ead0a0e141822f0666037a1dfc3bf0ba20f02478c46923fd226e23885690bb5199e3b08666901b11e404246a18d4215c439347d78eca0b0434a86e68f4f025424b479586061c723c4c7970f011dfe2de9253025904460a0856302211dd609e82ff02211dc61b5836908ea00b404445058eba1574343871e89f7023c254849488c70acc28480ed8b7a494407641ff80320f720e0c077030e0042017c1c1005e005c0ff41c18b9a175c0e08403005e006c0ffc7650ec60db41b28003011a0b8c58e8707103107061bb836d143a06f4054418b8bca06da07fc5d70b9a0ddc1b681bd080a02a2050c14105661424561806c805f00bc0e08c14806306dc2018636805f0de42e28365026a0284231802f076a0de43b187650bae0ddc04388a706ca273c01f8a7903ca1d943b189cf08c602842eb837706f200bc1da8087114e01045bb8395171e16243b38ba309f607041b985d3031603fc04580e700d2119c0a080310eb217341b6828704aa2a9c2ee81ff014a12ac001896b092e0bec1ec91eb0802158c5b141ff83821d8c3b280310ece2e8c5c386851935062e0508463005e0ed40ff87650ec6240405083790b8a0d94047818b09c204d4070418b8ec61d942eb837706f20284231802f076a021c45385c506ca04dc4e7804116ee0e545c780b9177100be23187650ec61d9c5d180690a0a17bc50481c106ee0dcc0ca87630eca0024453818b005e1d9c3b88ba288c701a43b287630ece2e8c5a385ed08c614160e08c8e88c71d9c3b480a10bba1d943b18399073618440348b4708c62e8c28283870bda0eac3eb880f0f0e1f6440188110f9e207c01883790ba617141b983650eea04dc4e7813b0efe023c26f878917a603fc5eb89010da203c23c4c7650ec617141b28379026e273c09d81c10ece2e8c034875906e6061400189d7053a291c56d81fb054e0c94334835b11fa0bfc5b1896b004e2faa3bfc1c10eca1d8c3b38ba300d21d642eb85d30b8a0dcc1b284ef03fe1a9c59181850db20a541a8808d0cd2199c00189d711fa18e45b183d5089d1dd6050839b0062174c2e6808b09c207fc25580f3015a2d8400141ff80622f4c3b287630ba617345e384ab09362e1a0e0c1c103fe17ac53e41ff838217845e441c18eca1d8c3b38ba300d207040c581ff0012001c50489010bde1e220ffc1c1005e062c3b287630ece2e8c03488a703fe17bc504877180162404159924a83ff1d8c3b288a702820704017818b0ece2e8c034875903fe18e4333880d1026203c3e987870f4e)))) (q (q (ReplayFast.packedGroup 6 0x31e412b826b04be09b41338b571ea63f7c3f48093045e1254164849923160e1422c8426a5af4b0404a914f1fbd4b0624b84ad25814b4e96283e9227a404c7f98e4107462dac2058c83190e0fb41e7857f147e4b4c0d181a525ab148c94243a3874612d41c852d3882e3b64204815d03864b468a68db4a59f45cc7a852cba5960572966c10700954b2e0e19214a58b0fa489e8fd11f9a0fb45b592c5082e3b441e7851f1c7212549298017093206841c2839f1b5a01c400780a500654b16049809525894b26164870ca58f12b41c852c59e9e3f2c95ec269229d0fa689e92bd07da2dac20483cf0a3e0fa48098c6525714a9e76c928d1ead0fa61f68b6b079e15fc28f8409227a184c1cc839f070a12642a992a708120e742568399073e0f1c6438c831c8236d41da900f07d2313404686cd0da6000c24f80170fd63b6420787f8a5871b3413686b4a583057435b92bf838647fa06cc0d902654af689e8fd125770fb45b5840907320f3c1cf851f25730e1495bc499254d4ad604784a709294ace3668c4ca563105c8c183930a3e12b424b52af8d4617a2956c4770a260eea955c5390a7e176a954c72d0e194a9e0478494a54b1c2c395835d0ead4a8e16b9036a543023c24b529f830609ec0b251818cbe4a5c8c085f8a3e71b348f94cc1879e066c0ce86230a3e070c164870f02ce3304384529d8116450a94dc65f0bf14a660bf8162a52f197c32283cf033e1874396851f05921c3c384529585661f42949c61d0c8a1c3c3968708a52310541c9438d882a0e32947d28502b94a360e5928b84da05723cdc79b06b5485690a8392a51310248ff528783960572942c26b04be1f42941c7e50ff90e06242838107214a0628786e6a4ff147c2445279876a36b293bc6b524e317cc0ad526f8592095c117526d8396066a935c70f0c3949960388010a4b703cc0095253833a188c1648832a4a30e941c8524f84ae05a40b2524d82f2054a925c6cd0d19491616f822ca4872dac204839d248312b45b1523f88ea021a91ec51d015d48ee3a48652a45f07640ba8162a45708c40a95223980a2d8a5dacfdf176a3b4a910c4bd09823d4a90fc6b10bee1cb432e8619243b3034329521b82ce058c12b86b70e5a196c32a91eb88da47aa90ac4090d6e47fe396865aa3e71ad412b816502d217ec2fb839f0c3247c66068398a3d7084c9004b618336070c5b04cc18e5a3302229c6b30bee1cb422951d184ae059a8e6cb6307a2471e2568c48977f14c45df8398a38b147c38551c183c2058a51fc19b079a18840e18a3ea33b0c54395519b84ae067c0e18166a32b0a1c0b3518f81220a1c117518182d2070c0b1516195b219928a0c08d233544fe24d8484a27b0fb489bc531079d198633081a30c4130162568c04994b200441d4c65873e0e62631c2210d6e0b2439687090ca61c3c32e861c98a71b3412b86b4989f1ebc3e64c4d8d6217d4396865d0ca53126204839c984b0e74606c409079930161ce840917712f8e343821e97af1cb43584bc9812208ba5e3c51f177f10241e84bb98a620f425dac41707252e8e56c87fc9743147c4194b9f8ad215225cdc13d23d52e4e09e921c88c704fc2314965827a25925c8c2fb177d2e3e3ae923c954f04f48ca48ff827a467240dc50311fd0a0e0488282901f2a9c034479f85fa1e7a3cac75d0f2920163af923e90071d9c90f47ff856e47c23e9c76723991b6e3af86da8db31d7c36c473d8eb61cf239fc75b0e7d1cee3ad873a8daf1d7c36b47198eba1c62037c14100dd19a63b0866881e304fc07840eb827e03aa077c13f01dd1c6e3ae871a8e3f1d7438f471d8eba1c72332c7610cc91ece3e987b28fcf200c3f347d990061f623cdc8030f351f9640787e48fbb203c3ee47af901e1eba3d5c80f0f551fd640d87f48fab206c3ea47c190361f022dec8050b791ff63ff85bc8ff71ff42de47f98ff616f23e7c7f90b790d6e3e7835a8f9b1f341ad406d828201b2096c13b025923c62c988f087831d8c1e046a18eca1a8247ec14911f920360a4880c971b0c1c905450585fa1412035c14100d52e263b09240970f05149114b81828648825bbc2bd238129864bd8a608113052404440838292020a043c149010d02160a480848233051408c4137828604da099c143026519ee3b4867a8cf31da433c46778ed219da5bac761226d1cae3b2872a8dd71d9c37547578ec61d5a374c7670dd11b9e3b386e68dcb1d9c37246e38ece1b8a09ac14302691d563b187548ea71d8c3a947518ec61d42394c7650e511c9e3b287268e4b1d943924b6f8cae0e5c32e839f0be91e8640d87a096db10245b5c3ed07992d861f68621079a28fe32e84090cad1f461ad85bd23e61f4230fc5f90cba195a1f4c3e91fc228fc0e581c304ce401c80090051dae457c164819716c21adc244872d0a3e187a5b0c4ad097a11347f843e9a2e63f9c7f18b6118e231d40cd81a3034a0574135825f06b61f443e988050a62122424383cf097212c42ad83e90b792d860e58fe91da62d845b1c53109111f1e3e3835a96c312b425e844d1fbd2d5e1ad87d30fa12d4600b8071006d20ce387870a8c3f1c24387861f08a7197432a444d888a0e720f7c4530b8611320f4c1e906c207ba3d6c8330f592d2e256848894671b0c1498a3296831d9c3b186c304ae2d0258ec7670ec6) (q (ReplayFast.packedGroup 6 0x1d7c153825704d6099c5e4850108b633343e8468b87d2178489e807507d21a2c0b4819b174205e45fd8dfb16d6379c97c841703c236325fdc5e71bf62fec6ff4ba1a0c22dac2048ba1208a0e942fd86cd0bce419a5d0c5e7073a419c256921e8d1744f403a83e90336067c0d082c90c26054c2f382310d1648bc0b1816503c2077c12b82b5174247143968c790d661b3479892fb21b9471638687070ad64b4a63cc72d0ca24b3a5d0cd1f1a420fb41bd83cf06224712345d06120ce1b341f6868b17420f3a5fdd1f30d9a12b463c4bf997f62fe41bd51b983be46e2980c6cd0bf54bfe24d868ea5fb099c10e52f78d9a1a2a90fc6cd243d4bd62399200a1b7173c2ec81450292100401a4cc1828e173c0a285d5095602b2121c2432489283624d8f7280eb0fa42f0807485cf083c33c40d38a2213aa03ac0d303860fa489e8cc121b64bd497b81cb16d64bfc1d2840907224bf41f68385093201d48a69173011603cc1738e6680eb45cc6b98dd7002e023412480af00ce03441154073941a01d403992010cad4bfe6c683ed074a45cc1c283911dfe12642638ec3011a092407980aea5ef4bd497c92fb25ed4be6309921b02c605a497c8b6aa5f7105c5b552f5a5f62dac20b8f2aa1b7070c73b8b6b08124bd40b181791bcd330686d8b6b0812105c6608f2ea5fb10242638e2b229a368297dce931bf62dac204914ca5f310241c4861ea5ef39547768b6b08124b9a97ad04503964ba478752f384ae056a978c08d1ef94bbe38b85570fa14bb60d0819ca5d7023484452e9a29a379a973d14d1b91490e079800ea3bf12f41c840d39a4a034a693c46d073134962f083e897af05ec0b140d38386490c0698bd720ca072c7978b6b081233066fe914d1d2d2f5e92180d31a4e446469283ed0386059c12b816302d21bb41e783cd0cc215fc2048399073a0e7c25685fb19821adc36a81a506562dbe8ef873e81a7070c1f486130d4e179c97381cb01a63cac7988b6b0d9a10245b7865b095a2f5a973c3e90bce184c1f68b6b08120e641ce86570cb60e7c256865d0e5a0e14358921b0c3a1a0483340d3888a0e641ce86570cb6143433e84770e920f14109821509de00340698064a5cb12b41ce52e3842619f2949c51f090d460622283990cfa195a645c39f095a0e6a5daca5102cd1066256839287d30fa420c91811916066c5da9279879a18643234bb5882a107476a8e3d2286024c04a8bb49917460404783e903a210648c08c8b2286496c71e4c8ba4b63b5220cd2e324f246041f4819b033e068c0d282c907da4a5c1e683cf08121064206851f244e0e641ce9293073e12b43b0863b0d6e1ac412b831b054e059464581851b3209a48a58dae9917322c1c28b570aa614042de52e3a4f2070c0b3825707d20fb41e692dd88121904967c39d254f12b435b5279a3020fa41f683cd079e102428f92cf033e4a5c16492930c7649e49538497095a138435b825704da099c1178f50a4f33f4c93c8398a59f0f3420e8409038607347688e39229a36b2953c093012a4a2c967518187d244f48c08ff324a710545b55181a27a4a9c7e883e907da2dac204839924a60e7c8c0900ea54f44f41f481cd1c82067c16492a71db2450c0ae8267257702347f152a7807a45a4953825704ce2f247f1525b882a0f4428f8497095a4a423f8c2d71b850fa61f487f124b60fa495d8ff90fe24ac476f92d9a286391a95dd2bb0fe1496e04980951eba4af47f44c6384ae08aa624c5710e552ed65da8f5287d31fc404783e8976b4af47ef43e998920fa43f886130d4e4b742ef91550a3e125424b8499095a4b6492d92b125c606140b1816507da2dac0f08257050e10246318bb4a5c735a48a18d82a4b70fb41c2839f24b636c296ec6130bd212a49714c4987d21fc43538c490bbe4b4404792dd25c531263f8808f0c260fa43f885e925c61a74624870b092e0b24256819f0386486a971c49525c3147c8aa52dda58a2eec5de84a709464b7296fc4950926133c95552dda556176c26c8496a5b71c2c383833b07814b66245850b09e616fc3a492d78e1a1c14185872aa4b7061492d52d582be1842969c3110e55312628f848b18920f42968c3b5030a0e641cd816302ca133c327861125970aec37352c5885e4ae61d68398a4e312a492c4c87881210bc1ca83d1078a147c289848e989b025411647f187d244f48098b6b081239043f8925318991fc689e8e4116d610243f88c4d9fe6105c76c81e125a11fc689e900f07da28fc0d281a3079e2dac2048c83190e184c1cc839d073e12b41c28c4d23e6486c2a986d30daa070c24f819f0fe20b445ab525387320ed46da4c79873a0e6c204839f079a18642fa4be9822602aa229c6cd02c6059c0b4825708a50a7e12b86b285370a7c1af829a87d34b141f68b6b079e102428f92d307d2105c5f492b91dbe0e7c6dd8e4700e2453400881c324592fa69628b6b07d2105c20592d307da0f3c28f857f0812494c0d181a518f20e8c135825f04ce2fa404a92ca97d3097c13583a30a3e0fb424b84ad07220e949388003002e2f945f492d4a59731d463885230fa149c66098c0f0fa246442ab861c98f34b2c96084c70126025496743e9a5a64b141f683cf0a3e2dac2bf840907d23fe492981a3034a31e496b4c7b892e125425684990d6a49c41c24c7998f6) (ReplayFast.packedGroup 6 0x456c2eb92130b8a31bc22492e694b334041d28d4493e7174c2eb83bb24261714637844922b6240444687690b9a29644e889f3083a30848a68403025218ec52f49d18ba6175c1dd92130b8a31bc224915b19da2744480888d03a232ac6108179260529662e985d70776484c2e28c6f0892456c480888d082a0e944f9913914b207440bc8c2d26074534018515ba426456a97cc7690eca0f9431b81b3180100c63b487650bae17341bb836d006131be90985dd18de179452e8c9725cf174c2eb83bb120228de5fe83a517e528d64bd87690ec628d431e8a3694bb00641fd83de94b3058c65549d193a225ec4f049018ed21d8c480897b14b218ec52e4c6f8b8a175c90984510812174c1dd8c6f0bca4b9c5f992e917f94b9e00d83fb25cd4bde06b8132a5d30e941c74c6f8bae174c1dd92130bca058c6378c8f192e07344e852e786ee0dcc0ca8071001e00d4971c09700054b7601a809700194b3e3288756a5830aec37452a382821ff43fd877d24f601b41a880f0a51f046418780aea50b15cc1848118a4f3159c2a5522d826604d490fc08b24cd46b604691aca4370c4c0de51f3830605928e8c2090cf1469e0f481eb040a05928bcc33d02694486289850b072d437632f8620a1b31cb43214d3ba2f208b2695c207011108961f485e100e60fa489e89691a760fb469592970336067c79581a105ae3a4c8528dfb002e05e40018165044a054a695cb6b082a10244b481c31a563c3c9748e769a7701cc89e896907da2dac2048d3b252e067c79582d71d26255c8524d3b8386073477692e71ca934ae96e8d258386474268ec091045933e616b819e976b070c0cb8bb499eb10541e64cf382d2054a66ac2b50531333619b829898af0e7c1cd4c5598ae31541bd4c87811a40d263dc4bd252131260e6815897f71c6c5d0d23923f928fe260848492d310740e8865da4f2066a0bdc17b02c901ce1f485e100e50ea6528816480eb099c0ad4073947e2dac1f683cf0afe1024330807300ea0fa45fd819f033a070c0d283a9174205540b1896902f237745e6865c8753481c5da83a90126457c7b84bfb87da0f3c28f8b6b081201cc03a83e905920b5c95b8385073e0e941cc86d3211d2e8604783a98a3e125424c8385073e0e941d383a9073233cc2918cf520964a1463d4b6184da056a5a3c4ad0932124a51fc0731a7634f403a83e9147e067c0e18ea1168e42cc04a865d000641bc00b81cb1e712d1e8b9822123a241ba51fc2c905ae42cc369c249189919760b1816702ee05d404a8243234d01ce1f485e100e601d432e819f05920fb41e7851f0e1a1c2c396870f0c3a023c36946d585ae4242369c497092a12b424c86b10bda0e1232ec65d00e601d40cd819f0346069416483ed16d60f3c28f870b0e1e187422d815d04ae452c135826704be334c8c8465d80e601d41f486130bce0fb45b5819f079e0b2428f870b0cba025412186d28cbb10241f682c90e161c3c30e865d0cae1b5420b92a303c20b5c78046d587da0b24385870f0c46068436a82d71cd11b5695186d5011e078491782c907da179c30983c7147e4714386870702a614e438781790e56187418b865d0ca610bc0438401007528fe1f687630ca20e641cf838509320b5c66a8dd9075e4b7a36ac2d72115114e2d0813480e701d422980728da7312424a45f788120e4a229c453038a07240e183e90c26179c1f68b6b147e0f3c20481a1034a147c2bf86570cba18743ae8557168e102432b865d02d22e842fb85f90daa1b4c36683a508b233e43e8445387d2179c0e1861308a602541f68b6b079e102428f865b092e125439684ad0932486c35883850d9a0e7c1d283992099114e1f485e70386184c5b083ed16d628fc1e784090342147c32d86570e96197430e870f0e160b8c1b48305061248040a9847308f605a401d85f9074a114a5e4c17902c5114e73f84531ca12d8630983ed16d60f3c204851f22fa196c32b839d07321d24267867d08ee0dd45e4407380ea01cc0e183e90c262d840d083ed16d60f3c204851f0cb6195c3a5865d0c3a1c3c3858b47029e084c900847308f62fec04a822b04ae4b025fdc2e3061200ec8b98e68968f1c3c38581c30cb61d2c0a9830504920b8a039c07507d2070c2f38bfb0c261a9c039816302ce486c0bb814f095a2d1c04a8c4d092e147c38183d10812196a5a3c3ed16d60f3c204851f0cb6125c3a58b4680e7184c8238e5716d6105c20480731ddd2fee3098bfb20e20fb45b584090cb6195c1ce83990e5a1974256839f0c3a1ac463cc68107092fee0b1921b02f22e842568c8707352f2695a85da9743195c9718398874704cc033407587d244f41d180750bc24462345c30d04060dea03ac3a3227a01d41f4819b033e06841648ba120ca0fb41e7851f245a1a2a5d0c3e9074644f403a819b033e0b240d083ed079e37f428f81790d17054c2f382310e1644842a8c70f25ed0e8e692868b00ea48b41f4913d0d1601d40cf82c9033606940d181a10c26054c5d085e704620fb45b583cf0a3e15fc385870f06221cac30e85510ec2116c5e492f71a5643741d1928e97931d8468e866721b220441d1880097430fa42f381a50346068430986a702a64714396874907da2dac1e784090a3e15fc1ce83990e1612b4286839f0e1e0c4439586b10d6e13bc1c2861d0aa2))) (q (ReplayFast.packedGroup 6 0x45242eb85c50892498c22540d9853e04ac2eb85d306ee0d942ee87ef114610248be839903d60f145fe801700060e742e2836500e2036403048a3853e17748a489dd1a111fbe14f85dd229234244ee9149081245f493047738ed21d9c59789e30bde2cb2363c15f0d850a7e14f86c70ee6294459147738d8e08643b988a310311dce10c836d06ca0b8a363c36d06ca1b1c56182e88d8f0a7c8a4812b06ee0d9445187ef0d8e079c06d8acb19951b1e14f88a30fde1dcc8a4812b0ece1d8c2e685c522fa28b44ff915102be036c2a28cd10d8e332c2978395167528b68be829f11461fbc3b985eb229204ac2eb85c506ee0dcc22581e10bca06423f7c12b03861d9c3b18ce501b62cd46614773a2921fbc3b949dd8256070c3b48765148e0f3214fc9dd15860a7c2f18d5e853f27745618d63145a04ac0e187690eca1b340cd85fb0bea06840b4863707ca0f34204917d1ab62cdc31d829e958704ac0e18a718eca1d8c89c4a2da29228062f28c8093bb2bec37685eb229204ac2eb85d3077627fc5618a710ee6057c51689dd22922c6c5008b3c963745243b38765143a1bbc58c8a018d562b2c68c49dda2921bb45618a7116362b2c8b286cd1a311dce4ee877293ff04ac3b4876306ee0d940f3917503c91dce3b98a1d140127763b487670eca27fc50e86ef162a2c642f789dc93ff1d945588b3d0bde27fc37889d8967b1d9c3b28b970de22c3258dc7670ec62e6450e8b1a966f0ddc1b2816503cd2bee59b839908124c3457d4031a29217940184afba2ca1bb48a487670ec617342e28d190d9a2d142a58afa96771d943b18ae1167a1bc459d4b37966e45968a48acb0bc6344a565c12b03862b2a59bd1490ed21d8c59b8d19261a10243299164966f04ac0e187670eca1d8c3668b43166e2d12674cce90cc946fe69e83a519ed458e3b4876306ee0d940f381e5087e194a8accd4514b6348498484850ece1d8c25686c113a945262f287690eca452431b83fb14c9452609581a123f5338e0bc888c95fb1b343584a6586ee0dcc1b68365239528de3b48763086e194a4e8c409071d04ae09585e30bca326a095c5dd13a204ac2f292130eca1d8c1bb837306da0d9464b8afd193e323c3668a3714ca10e460a81d1033e2904164870719412bf64e885e50ece1d8c8a886c1191227c6256913e92eb174c2e6848b0955120e24d848282572bf43b1876502561c1428f8975228a27c46574afd8ec61d9409587050e0e179401889d12426175c2e685c506ee0dcc1b6816702c617740ca8547236202541118003002e113c1cc839d0016122c057412b8256179465149f18ed21d941e883cf12f6291a4dfc19f12f60f424bac12b24261d943b18d0f1ab61c1c38282c90a3e4bb43b4876522c618da095d213025626fc2048d0f0dda1d943b1836d06ca25ac4ba82e90fde2c444f88b0e937f484c376812b1a1e26fc1bcc379186d26fe4e889bf073a0e640b18167242604ac687837306ca4c0c91b801700ce000c06e9275262e0a624dfcafd242604ac4e885d70ba627e461b8399137e4be4018914d237d26fe37685cd0b8a152c095921315fa27e461b8ce30dda0db41b282e90dda484c4b589be99c727441cc85dd24ad2bf60958afc966f1bc40cf4afda426343c565c9cf0ed21d941e78a47a2b2066a4e7ca1d033d26e639786ed0b9a17144dc8a470c76273c57e91510a89291e3b48765148d26e64bd863d166d04ae09586ed0ed21d941b6836505d21fbc4dc8a1d0dde2c5431e8a5293731d94558863d13722932095c6ed06ca0db4174812a92cf48e43fc412b8256259c8a58aca92cf259c565c5cd0dda17142a28763159645224b3c12b19c6058c90985d70b8a025462693070fde259c4bd89cf2286113a983c7690eca175c2e68403239218da671cce30dda17342e2837306ca0a7498381cd0a96259a983c9d1195e4c6465786ed0ec617342e28545196614bc8a4c2dd1621338e09586ed13a217342e29151051215144b3897b039a4c4a536c08d045926e631e8a6c82571bb41b6836505ca04ac6718b2304ae26e2671cce31a320b6498a930693734c5c5d48cca8257274490986a70e5e4c740b3812b1372452498d531d8dda17342e2837306ca0a6498d809309c2152c24b531b8dda0db41b282e50ec617342e2854510322b2c5885319a44e10249865307a60e4c3298bc9d116461d8c3b386c1095a095c8a8930f1752334298ac97b2619322e64585faa6274c346574a65946e1da43b3876314c94c460e6815ca61f14bc244530d8ed21d941e683d107ca28749768636a6171b3439786b294db1bc453653099a42126c69f4a4b94964c1e3b48763260e2952699cd330e5e34da983c63b149d4c166a2872f1a814c0e2e2836500ca037409952578bae174c2e683c5229a100a4e8c5dd13a1456e0e881cd182d33a656c883898df1dec610d27b01e129de92b835a94e30db41b282e8946f25ec3b487670ec629c431d8a7693a3175c90985c518de11242e983bb22b624044e889f39a120e9467449d1a2b6174c2eb83bb242617146378449120222343b4876513e60f9431b81a1146e45344e8819a93e7174c2eb83bb24261714637844922b6240444687650ec627cc52c8c21229a274489cc19f05921c1a4e8c5d30bae0eec90985c518de11248ad890103a227441d28c2c9843) (q (ReplayFast.packedGroup 6 0x2b9665a85df197d2b763b1876715b92b7e0e783e5127a147c3b187670f322b765a586c0927b1bb4018876506ee0db41b283e100320ba40de89bd143a24f23ccc1cf0dda117c05480310eca0ddc1b683650f320f945588d3315ba0f8400c82e9037a14cc4de4add8dda17342e28548956301a430a802e8f331e64397802f0e222a442ef85e119352a46034865f14c6299e2f38c8e94c701a4017865f16711e6686e8d410c46177c3888d5c839f117c05487650ec6073c3828a631ac61e646514a638ec61d940e7870501521d9c36084ad19461d8c3b287051a6e179c89f8d5e8f3334dc3b487670ba617342f385e10956357c6a2849b0cbe1b345be41cf94ce298c28f845f01521d943b185cd0b8a15243839145039e32cc16480a9033e070c0e88c290036059c25cc2270005073e54882c90912067c243819d021a042c26084b903a2073c2af81a5025a1e648c98784952329e48bb8d5c94f3179c64f4a6781521d943b185cd0b8a0db41b2916b0a91298e28f80a90ece1d8c36084ad12d6122469b496b8ece1d8c360851f01521d942e985c506ca1c1c8a282c912d613b4099916d01b6458c6259185182e10e452dc01b00cd25ae531916c88bf00c43b3876314b6316c4b58d51228a32ec92e8031015225ac6a88a5b18b61d8c3b287050e0e0b240188d231a9635448a28cbb0a3e17141b28489095a27bc1ce845f08721abc09a822119b612c60488a7888bf00bc034851f00622eac3ac8489090e12b425884b90aba0e741e9812908be1fe408592390f2925ae01880a912d6348a531c7670ec60a2c3614a5b806202a469187650ec60db41b2896b1aa21c1438391450a3e0b8c65d80db1a962736260848892d71d8c2e685c506da0d94376853305ba15241748b11156218f40cf40a992d618e44e685d70b8a02a4228801b232d02a60548a5b12d627348a8843914c6289e0e8819e8153296c1b2836d05d225ac31c89cd01520ddc1b98819189a452c533915108720a740f58163029e289a533ca5b103225ac31c8095139a175c2e2926708a1298e0188c33188630fc3978069005e197c3888c2d0bbe30ea4b5c9cd12d60f648cb496b94c627340548a5b0ba617141b6836507c2000400d849705d2299c21b8a9109e6070c4b5819e94cf17141b2813318be30dc08e8a6694c7273452d87690bae2b7456f896b14c600f406c91f492d71da43b1881901b6458c32a896a94c72b7c52d8add14c61d9c3b186c304ae273421f8a9122c6036c1108c1c94c70d941b682e914c6356a56fcadd015217144e683d30ba613cc95040bb9352263c05d88c895bb02a42e28365026627341e98a5b06da28dc21c8c5f186e04741748a679ab61d943b1896b135626c44ebc6ef1365273652d836d06ca0ba44e680a906ca45f452d837706e6206404a8c4d2296275c8a8829d0732299c93381eb1792289a533d17d0bae174c1bb8365078a181c0b1926703d5275e52d8819012a02a44eb4a2785ba27fa4ebc5d70ba6275c1dd85e1000600645f549d793ae486401885d70b9a0ddc20383df00360214008814f17d5275e1b2917d0062175c2e985cd06ee0dcc8d19219080e0f7c00d81eb165e2faa4e6c0a90b8a0d94099917d14b600c43b487670ec6175c2e985cd06ee273452581eb003601841f183df080e01c4001848d0d820e741de8a27111a2b742f089ff13ae327a513ca6715c5275e01887630e5e01a4017861713ae289a4e6d17d14b611fc6ad8a631636325c0188d470ece1d942f385e11aa6273469e4a63992e00c46a387650bae174c2f385e11aa60eec8df83d58e222b9a054ca5b06ee0db41b28093015245f417483d51032499c0f58a4b24323002525ca631495299e56f863b15d10f56054809324ce2c8a054c09314b600c43b485d70b9a17141b68365165213842718b2505ca000c00d801907aa0f6440c91f5026a482c08c80a915e22fac2f0881906da0d9417287690eca2b9458a8b0b2266299c3778a5895e324a450f810312e12b9640c836d06ca0b94018876517d62b942f08d3919e244cc1d28a6695cb186430b8af095bb00c45e54a6790320db41b282e500621da43b387650ec62b8c5738ae915ca2b7430a8d4b14ce336a594c0931652125a592c4e116492ca61ec8002964b296c1b68365164a0a1c174914a964b1da42eb916323ea006c8a34b238126296c2eb85c506ee0db41b2917d244e07ac09a82e9189a452c591828701aa2cbc5928b29228e00640428b37801a181c0074b2586ee0d948be81eb164a174c2eb83bb22fa000c009801925ce2f3a597d17d0bae174c2f0814f0776004c4468901179d2c8e0498493014e0382590c1b900652c6e6aa91511a512bee38b87d09597105c1c74ac3882e0f32523c7690eca186430d8b3e945b1da43b28b1f0c2e2c821c5c6a90715281e0b18cae940309a435a49ff86ee0dcc1b683651941278e353873c93bb05e400948a386ee0d940f38769197e354c1f681cd14bd1fbe1f68d1a8d631cbc358429f829606e2018d14900622802095c16924c903660e1819e81970e7c3b38765140617c42f68a06806300c4065840913b9032e63280d88063177406c839f025617141bb83650bca2234018829f22fa07ac00b80710006003c03080cb02650a7e2ee80d9073e452409585d70b8a0ddc1b9844b00ae0a7c0c88010853f) (ReplayFast.packedGroup 6 0x34f41d08d550d82325c2f391bb1aa60fb41f787111ab61c1438389750592117c30b819c88bf1da43b38b590d022d321f7c7690ece1d945ad89ed0bde2d7a1d0c0cb1a7a00c46a380a91a1e1da43b387650bae173420083ed192e179c6a986cd16be27ac5ac86170be228c41c281510d0e2a320e7ca2d1451032e2f08c9681530e841f781cf015200c43b287630ba617341bb836d06ca06e42f385e1029a12ac06584830e0a1c1c22f851f05c645ec3b487630bae174c2e28365146e194c32a843f077613ac8b1813522b227942588a748197073c1f783a106da0ddc01881b90bce17840a685cd0ba602a425586230b8a1bb42a480ca8c4700c42eb85d31a8e352469c8a3709360eec67883a50ee5120e2eb85d31ab6357c6a28a3709360eec52c8772819717341d0836d06ee00c40dc85d30152179c255814d0bc20fbc0e787690ec6175c2418623146e19541dd8cfb19da458c24d871101961dca311c7690ece1d946a98d3d09361c445bf8b830bde27da241c5cd07420db41bb80310372174c05485e7095605342f083ef039e1da43b185d7070e0eec24186551aa634f48df849b0ee5120e2e985d707420db41bb8031037217841c383bb07de06f400c83e107ca05342f380a90b8a458c39984eb09061c446ae8d3f097a2792241c3a10342188a22fc7650ec625ac38243a18742117c24145f7803245ba241c1cf146e0fbc64b85e7227e354a22fc1cf074228dc1f780a90ece1d8c2eb85d30b9a0ddc1b284ad0d8235541ce839b087230dc0f58c970bce17842558d531a7a0f1424d86cd179227e453543a1839e02a43b48763074233dc32a91630e66117c53a87690ec6073c67b86550152458c3998cfd07de1d9c2e985cd06da0d945f98c7d0032179c2f08003095633ec676809109361b341718cc505ae2c0a22fc3ef07421da43b181cf19ee19540e18765033e0b2463e87070bce340467d8a1d09050e861f781cf01521da43b3876308be19541d086c1163a45b42568cdd1682356a1d0c1cf0ed21d8c22f865501520e842e985c509d627ec2fb8c970bae174c2f083bb237e28aa2fbc0311a8e1da42eb85d30c2e325c2f083bb237e2cca22fc3a107de02a401887690bae174c2e691630e6647ec22f89ef097a185c64f85e70bc20eec255916713aa0e94596445f839e00c43b487630bee117c6a345f78b8a174c05491630e6613ac1f785d70b9a17dc64f85e70bc20eec25591671a820e9459545f7874247ec30b87690b8a174c05491630e6613ac3b1880f02be117c0e785d70ba6300464b80190bc2000c1dd808b14f9117e2fb86528743073c05487690ec60e84363845f0ca91b1e3b2836d06ca1b1c58e916d19ba0b946ad82d914491b1e3b285d30b8a13ac4fd8a3c88bf47ec1d0c1cf015200c43b487670eca1d8c2eb85d30b9a117c36385e70bc20eec2558d3d1a724c24598865503462e0c5bf83a1111a458c333817902aa204c4fb8abb125d1b1e0e787690ec6323c2ef86c70caa325a363c5cd0ba602a425583ef00621d942e291630d8e352424d873309d627bc5bc47338ece1d8c2e985c514651b1e0e185cd0ba602a425583ef039e1da43b28763192e326c329849b16fe18645a783d30e0a2dec4e789fe88bf1da43b185eb08be1cd432986550812458c36385eb0bae174c1dd83a5005e1d9c3b28763168617bc4f3815f0d861ccc55a46c7a2c617ac1f780a90bae174c2e685e709560eec36380cb8bd6338c06546c7805e1d9c3b2876316862cc41c585ef22ce1b1c4f3473587de073c05487650bae174c2e68c970bce12ac1dd8d53237e126c598445f8bd6073c01887690eca1d8c2eb85d30e6a19545398d47192e117c30e83bb1956291a39ac5eb0bae174c8b1845f0e6a057c1dd8a028e6b1d943b38769173a00bc3b186c315a61cce3558c9e88bf17ac3b487650bae174c1dd8b3f19c6280a1f7c0a9039e34a451b8ceb0ec61da43298409191217849748d20839f02a422f81cf07de1cd438887331a611cd61f7845f01521cd432f8d210bc2322239ac1cf07de02a4376845f0b9a17141bb837306da0d9430e83e517f200642a483e08e67179c64443ef8f32073c22f893d0cbe298c30e83e507de179c5f5801907c229e41ef43ef88be073c3cc8a63127a197c30e80690e6a1ccc05483ee94f3102428f8647032e1bea1f7c7650ece1da45ce85d30b9a12ac5bf81a3034a156c280875909360fbc1be8bad0fa20ac42fc4a63839e117c49e865f00d21cbc3888a6314f23572531c65f00d21bbc56e493d839e117c49e85df0bc2298c3888c9a94c7073c017872f127a178464f893d0bc2073c05487670ec61b042568b4114c62c7463b4a63839e1d8c3b386c1095a2d043618257127a177c5488ce101b62b94531815c95231d8c3b389f10d81298e530843922b524f60e7845f01521d9c3b1893d0cfe1c44531872f1a821b0436184ad04ae2d0466c80db163a32d48b4815d185a10e4530493d94ce34fa3ccc1cf08be24f454881cf0152117c49e80690cbe00bc3888adf156204a43b187670f321b0425680310bae17342ef840700322d048c38ce095bf34842ef8d30927b02a422f81cf15be1bb42e685c515ce348432f893d0c412b9e054845f039e2b7c37685cd0b8a177c69887110c4624f61f2854912792b7e3cc81cf08be2b7c56e86ef0c45))))) (q (q (q (ReplayFast.packedGroup 6 0xeec0a7814d0bce0f2c05487650ec617342e2837306da2d4401b844f00020e7405784ab12ea45449138705053a0ba41158a69103227e452440db819600bc30385d70ba60eec01880a9005e05a4065839f0c0e325c06d8d0b2536342206dc7630eca036c38287070592147c4df8c9681b70db41bb80cb005e0dcc303819101521d9c3b1836505d2066436086c322a2036c2568395226a206452589ff1a1e4c3c69441998b9a1714054854b06ca0db4174802f0196181c018837306ee06542f481b903220f2c2eb85d317d62d4422781eb073a059c27d84ef050e206452583791a1d04a601887a91a35032e01780cb029a073a065c0a90062032c6858d0f005e05a42eb85cd0b8a04a42f091bb1a12197c5fb85f913e6188c5e1412981523204065c0cb0bc2325c06585e106da0ddc01881b90602175c05485cd0802177c1f6838d0732326c1f685e106da0ddc01881b90bae02a42e684010332175c05485c5089e17340188401025217841b6837703722fac00b82b10c7a185c5058057006d0e362eb85c508921ce449342b18bae02a42e6803108021da43b282b116b6491c22f4301819617841f7419982521da4517863b0799032e054802f0062175c2e6837706e6032c2f38401032a073c0cc8bff006234e46a385d70b8a0ddc1b28b510e66113c0f589008333032c2f38c970602197c0cc430194ce032a0ccc0cb0bce175c05485cd006210040e783ed0331073e1bb8031133d0666017837706e6065405487690bae17141b28beb16a2113c0f5892712f6297a065c02f015200c42eb85cd019646ec0a781991a7a34e469f83ed074204a415883010819066601780cb029e175c05485cd237605340188199071a351c1f682b10a8a17b40e745458ece1d945af861714610e360cc802f0196175c05485cd237605340b480310a8a0e343998bfe871b00c43b387630bf61b346a586c1095a0e3467891510d8d1cce01885d70b8a0e946788bcb0c470e645a8844e8a8b066401780cb029e175c05485cd2376197c1f682b18ed21d9c3b28b5b16b21a0c54541998bae02a42e680cb237600bc0188d491aa62f4c32f81791145032e01885e880d314c4243402f856206640658069005e18f43cc865d0eb1066603487990e660ac405480310ed21d9c3b287630bae17345b881990d820e543088a031a120fb42008b5a8333175c05487650ed201a43cc8b710e660ac40cc80310b9a15142008b5b07da188a2a2c7690eca0f2c5ad87650ece1da45ce802f015200c42f48ac90c221aa41ca8b8a879702a401885d70b9a1002034c7990e660ac40cc80cb015200c43b487670bae17342008759079617a4308854500d2203c1f68b5916920e545a986a91aba1c440cd8d62901f1da43b387630d820e541f68b48881b103498243cb85620f2c3cc87590a8b18541e643cb8a8a1d8c3b287050a3e1d643cc82b107da0f2a2a2c0690eb21e6439982b10332032c2a28ca301521cbc3778ac90795151603485df0bae02a42e6803108021da42e291510a8a203c6a283ed0dde2d52407c5cd015217148a885450ec61d9c3608069101e1bbc651480f8ed22da41ca89fc8c47177c06582b1015234243cc862323ed123605485cd0b8a12342a347998196175c0cc87990eb2107420487330ba60e641e28c150b8a0d94532801700e245bc09980608f331ccc0cc87690ece18441da8bbc8ee747b43fd4759833202a464047398e723202399c199015232040cc80cb0e661ce620a8c7c8e6706641b68377006206e405485d70b8a112415880cb0b9a1ccc51a8a610c36100449347338562197406543ef8062324a158c0310332324a0cdc7650ec61c14383851f059226fa0ccc0310152179c2f081991a9234e415887330336126424d8d2322a249640478d4b095a138462d8a0119b62b3c1248c628337032c2f381990062178469c80a905621ccc2e985cd07de12ac04780310bce3524346823102a606840188bff0006066c00b81d118650fbe06585e7033200c42f08d3901520ac41f787330bae17348dd87670ec6174c2e28b8513ea18ec31e85f117fe2d945358773089e017402b83c525ba000a39ac09700691cce0188d490ece1d8c39943ef833200c42f38d49015217841588d390ece1d8c1f787338d9a352c3609151095a1b1e89f8d2287df066401880a90bae178469c8bff056217142fa839f07322f2c932844e856300c469c8d0b0bae174c2e28449077628144f04199815217842f380cb0562342432f81991a12344c3b487670eca175c2e985cd173a280c36683bb1a32454468284ab09362dfa0ccc0a90bae17348dd85e71a261784684865f07de1d943b1861b0e22346c38382c90332188e0e181cd140d0fbe3b4876707de2d644f486810be60e12158c5d7015217348dd85e10bce032c3b487670eca1d8c1588d3f07da04a41d083011a821cbc6a28705081a2d6c5ac845f0d5225d45a9440d8c7a29c21d0c0a90bc249841e643018ec61d9c36084ad0bc2179c8a88d2126121212158c3ed0cbe01a42eb80a90b9a46ec2f085e70ed21d9c3b1875907de2d644f482b10be62c7c1d08bad09062d34280855d0602357436b86c1103e44cc5a4858b081a2002180c2b10e5e1ce486e830103ee2fea241c49907090e863b4876718f22d62065c0a900621d9c3b287630bae17346878d470196) (ReplayFast.packedGroup 6 0x2c3c2b28303028626ac2c7832d028e23d40a488910eb604e42ec837516b60d6c5ab883d10421d043538b5f161648042f5838b161a182457084650a0e1f421c5c1451292173c1b586ed0e522c3c2b281431356163c0a388f5029222443ad81390d52142458388010db6119422e871115c20e2c57a839519dd2d7e09c8b571026051c47a8149112217541b884670f8a1f442f585090dd22c325adc1431356163c196814711ea0524448875b0baa0dc409c82af054a0acc15589d915562c3453f8b591616119c5ad86e916721a9c35e8aff0e822c1c27c8ca496b717ac307866715c22044283880096b317641ba860b24012d562e7836b0dda1ca40a181450eda2d3c5a68949161e0c0c4d5858f065a0524448875b0bb20dd431c8679161618f4100846706ee051c47a81491122050c4d5813906ea0d8c0f381eb007a1e6c555815f13b20abc5a9c06d0efa1f323cdc0b7054a1e6c0964b4f8286051437a86f107192d360a181450dde0de61bc89b096971a5c3754b498512483414487430d860b040b2869905121d0c36191990a1e18143754b458002150c480848f0ade2d0e53c837a9683147c1f14b2186ea0dac0a281491641294e5988a52967f04f40a0813b10a6001c4874b3d8b2213b259dc5010d021b5a59cc2c10d361baa599c29313fd2cc61cd846b07392cbe08e80be965b0f8423483e296571c843854b298b461d4a592c49b24952c8e11682b5045d24f62348569092e24f424a4b1f89be0e7258ec4a309a6124207dc0fb00192c6e0a4814500692c463a1865295e305240a3800e95d312fc2444ae78292050c21c806095cb0c0c38d4adf893202ca56ec2df0e0d015e237805695a737ec1d28de695930af415a81648337159c2c8819a837f0ed41cc41bb83760da40df4ab586de0d9c15a91d302a52ac620f92e88f8b0804233866689eb0acc28480ef0f8a01b2278c4f50b8213c254dc03f065204b2548c2b30dad2a2e04a8a91045e467c199813509ba2a2a548c0950672037409a8a8b8b2e125a53ec533090d29e6289850b073529d62a6854b0b2647e2539c6c90d86135437541b18b7e172c22741ab836206ac1764a71835206bc1764a6b8676166c35f875694d31ce41ce4a6786221a82532c01b08720f7a531c67d1a4e4802530c399073a14341e24a5f849e0bb2146c28d02cd296625f848493bb277452ac2b902c92776006880d13b9294e1e2839a946728cc529841d083e421a529d09d082e423a525c3410b4604d2524c56b0e51291e92682b506e528f61268152946f131c0644a35a50a02aa519cf051df6105477e4057840e015c0424a31867e27ba517c59f145b0cec3a94a2b8ca628a632d8209240128961cc839d081b16442064a1d88ea0222507c59d22f1282e4b3871a940f142c2794a0588ee19ea501c5190dd527fe0f0816693fb093c5f449fb89d2038a4fcc1fb046d27de234844e93eb1b0c364850f0dd527ce2cf87548f831f0493949ef8b3e4b3a4f6c2c301bd27ae29783d093d3164c2cc849693cf150c24b49e5830a058a206c50d0819278615d85e30dd52756253837a81bb0ce406e859d026d273e20e83d0937f16842d1865a93730e54225499f8292051c0bc800c932f05140a3808d235125ee2f384aa92eb11b432782090cf525ce1d285f892d711dc33b49558b3a04c249ec50b125f16641bd49278e861b02482c6550cb647ac0b149018a860f82451c3330b2e04ca44dc3910d5a056a446c01b07c1206615d880f8bba1baa3f7c6bd25951d6630b87588fa7143c37447a98a16122c2774799861a0c1c1b3835d0532313427747698b5a16d42db86f106422fea3b3c09309c6124a3b2c2c50fa51d8e15686830dad1d660fd86648d8f166c363473980ca1cce2ce80dd067204ca363c33b0d7e1d4a345d2010c47177c395461589d20e722edc59d1701175e28e86ea8ad315a42b784948ba7172408a84a7016202b415f91a28b9b00641fc83de8b8b012c8e380c88307060c2a2c27d02c900be017868a891b00bc96f445f805e4aaa206c02f11351016017920887df00bc907437b805e176a176c02f06f50bae175835d05d9066607c81988797047413489968743468c055438d806227221bcc103129d0dde5298a550dde29321b9c17902c90db62c7832d242d0d96196873e844f089c8d843018b1e0cb43e842b192aa26dc0808aea839f24144b9810512e1066e2458546833301c400741298c2a185c50740db81b62a6a054c6cd0bf6493c35a4031961e04044b1402f815200c401787630ed21d9409487071a3619540e189de82531d8c1648769005e036432a40ff8a6a0f42018c7630ed200bc32a81c314e202a407f89df00621fbc6a840ff8ec61da490e802e81b7185c50940cb8a6a0f3a017c0db005e174c06586070bae0f140bc80a901fe4514657819b197903fe05480cb079600bc06d814d0ec61d9c2e985d70c0e0eec07f83950d820f14004819900623004202812881ff066406d802f0ba6032c30385d7078a05e41bb836503ce00241dd814f0eca1d8c1b6839d01fe018c981800104560b8c3838c011032292a07fc5d30bae032c017860701b60eec1ce8199078a05e41bb836503ce02a401887650ec60db400e80ff0006123438282e9180226e4604419981b600bc2e980cb0c0e175c1e2817906ee0d940f3800b0012)) (q (ReplayFast.packedGroup 6 0x20bc39e86a70dce19fc349881495bf17541b886b913771ba43fbc5df0dcd1c4e0a1814506360c844cc834392c61db2021c143059e04040a4887905ea26f40a2834312de07f415787130eda010c4e2871588ce49221e1c76f0785010e0a4814310f204e42ec83750cf2192c4b089bb00ca25f422e8043063a2e9c5a94713937a0abc0a48143020221e417a81390eb60c84389434382860b3c080814910f226f405d8139028a0dac2e787150fee0d0c15282b3055626644e3898716b2271423389630eda1cdc35386bd1386161c39e883b10022d544f7c6950e551cde0a181450202258c3b6814910f2119c17a85d506e204e43eb86e925962d544e487090bd619fc6b0871b105620b456c88010e6e1f124b1c5d506e21aec37485df25951fde16887f692c317641ba864d0cf11fde16781010e2a05240a18879017604e40a2836b0bb2173c1ba87f703e608044be89c50cf21fd431c864f0c9a26d44dd876d0e1a11942c587290e7e2d5465248158e3627223fbc139059e040438a82f524e649ec07889bc8feb17641ba860d24011c560a187610ebe27145ac89c68c4705140a38ade859f05141b585cf028e0b3c4b1872b0c461a5434980b28e2707f453b46238b9e0dac0a282cf12c61cac33f814312320c7c0a48863137a17641ba896105661424173920112be080423386230e260bcc178892b126e1c5449285ef0db6207439dc77d00dd1c561b58375053d1c4e0a2814910c6119c100850905661d7c33f813916ae1f1c1ad88210f2e1eb43f686db152217bc38981450292218c0a18919024a01b2389c5c706c61a9c3ab8639028a0524431820102862464389893313de2564020806a8e272a6c01f8b6103a9188e0a282cf12c6173c1b5870d0e510b9e2e7836b0c450b3e0a1814512320c7c4de82f7059e2584159850910660b9a292c12101dd0b9e3ae81450292218c0a189190176171c09c85d906ea0d8c6a782e70ea61db42c785250bd648044af82010cbe2dba292c143028a24642c7875d0292218c09c852512be08042338b570fa2208438a86da8a4b050c0a289190b1e1d740a48863027217641ba86790c721cfc41b883b107a47b45ab86db03e61c5449988010c9e11744ac42e78eba05140a488630176050c09c85d90d4e14942f586d9102a20844188b5703f207cc100892b1266257c173864d0c721cec3b645258d4e02ec6a7875d028a052443185d5028604e42ec85cf06ea48046a1895f0cbe08042f7861716ae2494495883d10421cec36b8b3b0ec61db433f895b126e2ddc2558095045e1afc3d342cf85ee1d743878143028a246418f814910c626f405d85d506e204e42ec8375059e1c243b68d4f0a4a480437486eb1a86257c353867f0cbe080439d8835107a48e45ab871b0556157449b852d8d36256a292c0bb09972f640a4814715e2183c0064377802a2f62167c70f0b8e0d8c167870b0ea50b3e17b875d0286051448c831f0292218c4de80bb027217641ba81470d4e1aec35c893b01ca02dc1528c690e8619e44af820105ae09c63e387bf04e102ee2e383630dda0ddc3a982cf0d761ae405d82dd0286051c07285cf06d61bb43948149027205142ec837513562244587894911ea2c1c555875d0aca0c0c05e84fd0b120a941928c590e22318436e92011616080423387d081771bb42e383630ea61a9c3aa85cf06d61ca40a18139028e1494299852d05aa0d241bc875d0e26040c1c580bb135213f43fd87f509951c4e0a18145121a24e44a380b7054a13f426587f7246603ba16ac143028a1c4a167c3770b9e0dac37687290286051416782d50e27041c08286f3123d0b5637685c706c61d4c3538755029205145b482d50e260e2c081885708ce11744a5864b12851c4e1a485090566173c1b586ed0e520de43ae852d0a4a052409c81450bb20dd43b988010bd6207c90086d70e261f445af810310ae08044a54b5f8292050c437820113590b562e7836b0dda1ca41bc83490b8e0d8c3aa86390ea61a9c5af82d496d3050c0a289af020625321bcc143028a0de25afc149028a0e2c081832910ae24c4233864d12950e2e0a4814310de119c22e89ad0c9626921a4c143028a051c457810311910b561a28343069214b42928143027205142ec83750a121dcc40085eb103e204490086d70e2219944d6810312950b3e37685c706c60ddc3aa86390ea61a9c2e7836b0e5205240a181390bb20dd40a3838b24022dc416789ab11222c3c47a8b0d16161d7418182b30a1208042338b5f24662d5c08f80ee859f05240a18139059e0b544de8101138e272443c8b6913892dc60a48139028a051c4a4896312c2218c45c895f059e0b545b4c75d05661424100846716ae2d7e41088130dae1c44332438b8dda171c1b183770ea61a9c3aa85cf06d61ca42f582dd07152d6e4b08101138d2d560808565139126f60a18145028e234408088b88ee71d7c15985090ee61b621c5c6390292050c09c8145028e26ac4488b0f129223d4586875d0aca0acc28486d9103a207c56c87c51616192c57a858d08ba20021bbc5cf06d61bb43948149028605142ec8375028e1db43ad8b4f169a26ac4488b0f129223d42c7856516aa0e2c0fc820103fa07cc4de8b0b13b20ddc17392010c1618343278b0d15c22bd4284846500824a8a1c5c1451292173c1b586ed0e52) (q (ReplayFast.packedGroup 6 0xc41a4829f16d214240a18145008624342ac813906ee16f415986d1a46603c21bbc031053e2da40a18145008624342ac834901760dac2e783750afa14ac294857f1352269419389ad06ee1b4438986d70e52353c6a183790c2e17bc0e7896d029a06e236bc7430dad1c4e0a18395086e26842f68d068daf17542e3836b0b9e13ac27980930e160b3c24a46d18a12050c2e3836b0b9e0d8c3ab87550d4e1c2c395867f0d3a2a4491a89a68d9f171c2ec844909be340a1bbc043028600c42bf89a5064e171c1b585cf06c60ddc3aa85df0e561c2a1bbc5eb0086050c4d68031029221bc31c82e70f8a0de4408895106ed0c9e2ec83750c9619e214fc63d0286010c01881450d9e0c9c14f857d0b0226a456f876c8c7b050c021836b0bb2173c1ba87610eba26b434589b0864f050c0218145121a00c41a485d506e2140c27e8507134e26a44d08adf0eda14945af863d0dd21bac59c86bd0d26260c4c7837905fa0aac1938aa68c7b14945af8143135a1b3c0a4886f06ea0d8c2f5860f12da0abc037877b0fda1e8440881710cce055431c863d03ce25e2292c5d906ea1492367c143029221bc2ec837508ce11944d689a10a4b1824900429f8062050c0a28043121a156409c88010ff216f4416919324660a7a265c2af01e10a7e0188143028a010c4868559069202ec1b585cf053e19fc395837906ef050c0a287b712190a7e0a18145121a0dac2e78ae513621cac34a898302470aac07840438b9e0dac021872902461c32021c37702920514018810310ae0a7c4a584670402050c091876d0eb6010c2c18349017604e41bc87090aae353c6ac865f1a86132c5b482b30a121f444008717103e1b6a1bbc149028a00c40818857053e252c23382010286048c3b6875b0086160c1a480bb0baa0dc409c836b0b9e18e439f883910762b6433385eb0e1a1ca41bc8557100214245b486eb0cfe20d491c883b027205142ab871b10020bf428189350d36251214fc143028a048c3b6875b0086052401881030b060d2405d85d906ea051c33c92010c7217ac173873f06f21c2441b883b107a155c6a791ed053e2da45ac860906ed0a7e0a4814510ae04e415985090db6200438b845d16ae250c0f9864f1261048e0218149028a00c408188570b0602ec2ea8371028604e42ec83750246252c33c920112c2192c173893112860194292837903e600fc22e8c3118821d743a185df187a1b9c61c8b690d9e1b4457d4123808605140188103069202ec2ea83710286051c091829f0dae2da44b18adf1272039405b8c690e8626ea36bc639029205140818857126200fc23382010ec2160c1a481390a12149440087cf0f6220443cb81d50cce2a6c2f780b702b50a7e01881030086171c1b1829e8247010c01881030b8e0d8c091829f8eae1a9c3898b690a4a00c41a48509056605240a2810310ae119c10087610086160c09c836b0b9e0dd43b987d1100217bc40f89230dae19fc3958379125a0bf414f89348e27171c1b1875702920514081885708ce08043b0858306920dc40a1813906d6173c1ba814712c62b7c49c80e5128e02dc1528c5909fa317432f8c550dba1cac63092ef06f1048e0a481450206215c23387610b060d2409c865112860104292812316d2258c56f8939128e02dc27e877e824714240914525828a0dac2e785570aa6253c4a282cf8d3a1caa091c149028a215c23382010ec204e492a404382920514018810310ae0d240a18345065a048c08f8329064a1db4498893912c2258c4a58b6908ce13d2018c143028a010c4d58713161600c419683290eda25845264031828a010c4a48143135617641ba8713161619e490082e700620c0c2b28639028e23d41678b0d0a120acc2928149112202ec09c87150eda163c39f883b107a20045ab845d03e62bd43278a4c8e2b17641ba8679029222440a189ab027225843258a4d15ea07cc2c6845d0fa10d962c783648e27051c02188f5059e2c3428482b30292224410087148abf048c08f84f486db08041ad87ed24d201ac08e80ee824f080428482b306060db4093812124f9118e93480ee86db0c0c2b284670402142415987d1023e118a167c5250086051c47a8145129205244488143135602ec2ea837102720dac2e789ef059e0abc15282ab13b22aac53f8b5912c62c2c3b684670b1e157c39586e70eca00c43538ae10aca141c1b6455f828e23d40a28949028626ac09c867f0d361a5457f80310abe140c50545258086050c4d5814506d617642e783750ec21d74585868b00610b3e0218b3b13de0b3c0a388f5028a25240a189ab017617541b8813906b647f4939926924721e8429289d910362bfc38986eb0bd605ca292c043167627bc1678149112202ec5ac852508ce2c2a59dc1431356051419683250eda258c55549ef828a010c4a4814313560dac2e782fb060629fc4f780308a4b051c47a81451292050c4d585d502720d6c8fe92692472271c57087650e262bfc2af85030a4a1f424e3d2690feb141c07847138cfe1a4c01885650e350b3e0a4889103fa08044ec8b591615010e05d8149028604e40a289bd059e040417a88790086169c2da85ad0a0613f428385091382270c4da89c70e262b7c3b68815160e2d5c0fe820112de1fd44e24b078baa050c15782ab12de261c34d8764902b17541b88143107a) (ReplayFast.packedGroup 6 0x1ae01885e3028e23d433287970a121d7c1aa8303029222440a189ab027201ac585820108ce157c1b6406b828626ac01881450bb20dd4035832d06521db452681278c9a177433d406b828e23d433287970a121d7c1aa85b50606052444880310c2604e40a285d906ea1b6c2f5867b00d62d5c093882f180600ec314838d0aca1c7a035c14711ea19943cb85090ebe16d418181491122050c4d580310c2604e40a281f903e6287c526806b0c5a19341c68aeb0eda159438f84610b1e259a36dc75f0c262e3c36d8b0f104218ac5ab81f9143d19961aa85b50606052444881470062184c2ea837102722cec2a98baf0dd617ac3c78b0b1006182400a8bd086ab16d4181814711ea00c4309835505660aac3cb8a7f0cca1a544b2838c8ccb051c47a82b30f2e0a943b980310baa20622dac14711ea00c42ea867f0b6a0a94159877310321e5a2dac1491122199450f81f90606051c47a81390f2216d42d685090eea1e5c4a88b3b06b51e460a488910cca287c0fc814711ea1e442d792488f23051c47a83030f91199633f8303029222440a388f5028626ac01885d506e201ac1c6875d0aca049c1a881fd0402276458588030c5a1e5c575850908c21e145cd87910242158e93d80ee824f01ac1c68565029222440a189ab0062184c2e385d9024e2c2c3168aeb08c2158c3be87dd00da0fc401e803f00820f1c5268af50c9e113a2b1c149112200c4035838d024e2c2c3168aeb06061e4c08841278eba0524448814711ea050c4d580310c2617541b88139024e119c3cb86eb0bd60d365c488110fda01ba035c303006218ac31a8b0b15d6158c03587930f0901ae0a4889108ce080401886130b8e17643be87dd15b201ac1f88665007a10741e38639089e2bd2181c03106960d3417f82fb0606287c53f8b0f0c562c2c0a4889108ce051c47a80310c26175403792490fda140c284881115fe1e5c33485eb16711e3e10084670f1d20ee2338ba3171120d60a1814512be04044e247c5828605142e383630ea61db42ea83710dd200c40a481470cd6182c30480150f89206e0a18145124a04044b747c597b22f543978bcc8f2f1e5c586438d828605141c647b786421cf23cbc143028a2d6a3b9c143028a2aac4c7810312711da600c83e08e2f1d5c3844715806218bc385471389be125a350c2d9033d1a6e046822e8d17080433246178a124a522a9c5e300610dde39786b6864f00641fd83e0859f092c536429f812a313435084948297052c37986ef1131052e44b86f5114d02ee20e83cc8087010c37986f11395010e4eb89aa806317541b88149028604e40a2836b0b9e051c05d80310086041c08288a910a60a7c48d87610402119c19383770c72052c3b6870d06421ca439f891f106a20e4418855705ee48e456c87cf0e36199c284867f0bd61bac48e414b86ee18e419381450062010c083814902860414429829f1236119c3b0813906d6173c292814b0f8a20441678800829700c40218107020a14941bb8327028a05240a18853053e246c23382010ec2051c45480bb0baa0dc409c836b0b9e0dd42f585530d4e1d0c3948d4f123e155c17b86170ff21fec40081cf247247b438d867f0dd6247415985ef0ec60d6c48189090636052c5bb890b051206422a9c5eb028a050c0a388a90baa0dc41b585cf0dd22474159868b059f155c2a9891f059e2452345c525028a05240a1885308ce1d840a388a902721b5a1bbc327028a00c402181070292050c0828853053e246c23382010ec2051c45480bb06d6173c1bb872b123e155c17b868b0eda1c241908d4f1ab2197c6a1869b0a0e1424487860312391a6e0a18147028a22a42ea81390f9e1f4441882a505661cf4485891d0d4e4b2a345c5cf06d61cac2e383630c7b1c2c3aa4525828a050c0a388a909fa142448b8adf12390dde19381450062010c083814902860414429829f1236119c1008761028e22a405d81390cfe0ddc48f855705ee1c6c41688010a0613f42848915122e247434d8adf12121db4155876886ef1a7c0a281470d3a02ca193c031028a050c0a385c706d6173c1b185810eda0c9c3aa870b0e561a7434f80b2864f05140188043020a041c0a1836b0b9e0c9c17b82f1123e242434f872a864f010c0188107020a050c0a285810eda15fc4898651120e0c740a388a90afa245c56f891d0566169c0a48853053e246c100876105cf04e453b429f8062010c0828107028605142ec83750cf20a7c2c0857f0eda192c489429f8062010c0838105064e0a7c0a181450bb20dd433c920105ce247c17b85570eba05240a380bb0baa0dc409c88010b7a20b4919871b0cfe14941bb891d16b21b9c00a8bd90e861c221bbc143028e05141bb88a88a4b0c9c0a18145028e22a4292891d06ef0acc07843278286051c0a288a90a0e1424487852512390a7e02181430062041c08281450bb20dd433c920105ce247c17b875d0c7205244298147115202ec09c85a908ba1194489890f064e193c292876d120e247419081f305662dba021c031017605240a18139028a0dac2ec85cf06ea0d24021890d10de18f414f8b6905660ddc2d4846708ba26b44d28679064e193c34586390eda25e41bc832b03e60c0c5b743778286010c0188349028a243414f8b690566142431e855902720ddc3b685810daf1b442de43778c7a)))) (q (q (ReplayFast.packedGroup 6 0xa942c083430ee503ae01f80150206050c082803112da178c01f8015020a050c081814910de07f44d780310c2617541b886eb008601bc0a1814910de0dc42ea86eb008617ac0a388c903fa0abc3bd87ed24f6204433489ad0c121fd44d0404388ce11944d686091341005601f80310c2617541b88149028a04442a981010dd6010c090834910ae0054075846708ca252c304893e81d705240a28857124607f4092806c802b05240a2885712460abc0a1890d06e2175437585eb0c2600f408e8041128600544a58b89102249a407540158b8e05242ec81470c1219ac00a8451176e07b6274839a824b05240a28857124607f415783710baa1bac2f5877b0fda49ec4088669129618243fa893e82430dc42ea803f0aa61bac2f581010d4e00c40a48143028a051c08388531152048448182af03fa049448d86090cd600544878bcd0a0e119415887a502e207b4637806c83db05540a1814506ea0d8c01e81d303da241a158c1450292050c4298465028e22a428385c70bb21fb43ec806d075600f41c3841f08a2244a092c143028e051401f81071152052442980310c262e24403881110620494292876d0dea1eda092d2690995010e01f811106e217542a986eb0bd600c43098043056205240a28857024a252a158c3710baa00fc2a986eb0bd600c430981490286051408388531236049610084670699048601f8143028a16042be876d15be245a088c143028a2da4083891c820317541b885530dcd010e2ea8371028a0404021894c820300fc2ea837102860514083891d0087154c401403f806205240a280431292218c01f81f9040224ac313883481db047409280ec807f050c0a280431232051c45c814910c625240808121007a047401f8041126625641b682b106960bc449b83550f2e14240778031028a010c0808121007a050c48c814910c600fc499804112b20db44a482b105e224dc1aa879705e624ac31588350eda0bd40928111063e184c3c0878710622b641b286690bde206a158c143028a010c0808121007a24640a48863007e24cc020895906da1db43ad82f5024a04744a4831f028e22e42ea837102720e343cb82b10f8e49cc418927b0e7a03bc35385030dce1a4c4ad438d8a120acc93e436d86ea0d8c32881ea86cb05141ba83630e7a1cfc35586391276057c0f642f5820200c41b585cf05e90486080803106d6173c09082f58dda0b9e2f18726824304040888145008625240a18919063e052443180310baa0dc409c806d0fda048417387970dce0ac43eb8b2b126e2ec4178835a85cf05140a4804310c6044403687ed020225240a18919063e051c45c803102721d7c15982f4824305140a4804310c60444036877710621fb44a4814312320c7c0a388b90d4e0b9c3cb84f5016e02e4090893b12ba1cf435f876c85cf04040a280431292050c48c831f006204e415882e705eb0d6c179863112550b9e0a28043129200c43b0862510690ac60a38145008622e415282ab127624dc4b18354820304440a280431292050c48c831f0292218c08085a505ce0ac43b682f500da1ddc1b2883113c50d961738145008625241c682f70eba050c48c831f028e22e401886130baa0dc409c87790fda48e41ad8719056619fc373879685eb050c0a2804312320524431837506c600f401f893303d6010c0a2814312320524431804112b200fc49982b10eda0b9c08889490062184c31c864f06ca33a441a42b1828a050c1c681010ac20ac402189190292218c2e3836306da256417a803f1266194438a875485eb010c0a2838d0202050c2d2894905ee1d740888919063e051c45c814910c604e417a436d828a010c1c68101028616944a482f70eba044448c831f028e22e40a488630272010417ac79b1276258c3cb82b316a50b9e0a2804305ba2522080c145008625241c682f70eba04440a18919063e051c45c814910c604e417386f10eda04044ac80410b1a1e6c30b893b12c61e5a080c6ed0b8e0d8c0a18145071a010c4a486f10eda1d4c35387550c7200c42ea83710202178c4078b7085cf0514021894905ee1d74088814312320c7c0a388b90062184c2ea837102721c74411882d105e20c45ab82a505660aac49d8797126e258c3b6858f0e7a200435385030a5a1b9a088c145008625240a18919063e051c45c814910c600c430985d5027216e42d7846108ce1174158883512b218b4314838d125a040438e882f16ae0abc15282b3124a24ec3cb860b13c104062e38143028a0d8c37686f100d71db43258754808701ac021810105a20b9a080c149028601ac0808031028a1d843ae8835139218a4315803b1749010e0a4814300d6040443c80310b8e05141b181f903e608040e7897d106a18ac021864d0c79010e0a4814300d6040443c8201106a00c40a281f9039e18b44db862b16aa0e3417a861300861e54416895102210b9e0a1806b02020bd44de8139028a0dac2e782e70b4e16b427e85030a12141c4e189c10f2e26d456f8b070eda2d5c40a86ed169e1a4c39342e7828601ac08089bd0062184c0a282e7054a0acc15589990f2e261c4b1876d06aa0e345aa8709169e1e54416882310620db42c389c30d7a1f1439b883486db05240a1806b020221e409c880108ce1cf441a86a70f890d561b585cf0d2a0c0e386872685cf01ac17a82e71379) (q (ReplayFast.packedGroup 6 0x124c3608537094648921c6c74307190d2e1a585250a521d0c295438b864e0e2a295c52b0a9b177452e8edb0a5b1024974452ba5260e2a292c3790a4a14a624d8ee08a4b00647698c111dca2ea4242848704ae12b428f86c90d8a0f841f18327165a0fe42f486e124490e2e00c838b07c1140e37e82570e5a1b2227ac4090386196a265c3f906f5119e16d821e86873b541a18ed887e310341f1438d8032150c480832707170fe496b43798032461a1b6c511072d0d9621b8a5c869700641a5435594ba17a21a6c4bf227d0d2e76a8ee1086e126c1a4d29307c50d0e21b8b1e86031d6c18041f582f22772093c201024d010e0fa8042863f0adc55a43038a122a4217bc08b16390bd62c887a885e30cdc3ff41038122040a018c33500610b9e28a8b3885ab006c57342d186822ca2159c5190ec90ac616385d6855f143c3f742a5812a124a14fc3a5113617ea0fed153045507ce2378084839f0244115412788ce01b4404868a824b153c2df854c824307640b3411f800203cc56a85db01bd04462638390820b0a4c0b34103851608aa080c56b0e4d03b610181e481d704fc15591fc814307d433340438c7e199a01fcf111e72105478f40318e0616543aa40158b8e050c0a283630062184c01f8043020a041c050876d01da03ac2d285a90afe244c00a891f05ee1c744158ad90c7a05140a4814310a618e4325868b123500560a18145007e010c0838105006203b4075852b0b52169400a814711520acc0a488530ebe184c09c862f122218c40e783f10fbe0b4408040ed86d6173c37682e705a903ae02182d10286051400a803f008604140a38107115214243af803101da040c0e782f301d6155c2aa891f0c5e2442075c82f0c26050c09c81450b7a1c74075891e820705140a4814310a604e408185bd08c2119c488862d1235040e0a18145020503b600a803f008604140a18147028a041c45482b30292214c3af8031027204040e780ed0207155c2aa891f0c6a2442076c145028600fc0218107027200543af81050292214c0a388a9056604040e7803101da18c448f410185e607e45ab40ed802a00fc02181050286051c0a2810711520acc284814910a61d7c018861302720bdc38e8b57105a08040fc88011236073c230862d1221028600a803f008604140a18147028a041c45482b30a120524429875f0062184c09c86f50b020c84050891f0aae0bdc38e882d105e20045ab846108ce07e4488891b0c5a073a050c043064200fc2c086f5002a04140a18147028a041c45482b30292214c3af80310c26175409c85d90142155448886290c6a246c0e7820105e61e3c5ab85eb0bda20f4487873f0e7a18ec35483bb12260e5448b40a1806200fc0218105020e03ac19085810dea1cb400a8143028e051445482b30a121d7c1b8813906d60d8c3e785bd106248cc39e86a70d561aa4485891701da03bc05a80a081db050c0a38145115217542e384ef016a03ba075c1450292050c429846108ce2444314891a81430a64386829e808700c42f1803f01d6040c0a2814910ae010c4a58467040200541a482b30a12028408e80ef0e761e1a050c149028a215c23382010141010e01f80eb0206160c00a83490a121d7c01881390222010c2de923306920acc28480f080d707e40374043807e03ac081814500d6248c0a48857002a0d24159875f0062050c230845d08ca25044a1893f0c5a1834494804303f21db41968121020101ae018803f020604440a4814510ae160c00a8349056614243af85c7028604e41b180ed08c211744a089430c520de408f86ed0dde01aa08fc103028a052442b81390692160c08880ed08c2250431483790c5a24b40fe861302021c7408f8563105104460a285570aaa0de4314894081db07f40769254820305240a288570c2604e42d78461128218b4314892d06f22d5c417871c81d7005401f834905661424018814902860514437890d0ab203ac092846108ce268c4d6862d0f16073a075c14301d625b40a4886f002a00fc01885c706c6040423084670716268c4d687550c521c2a080c349028605244378145121a156415985090ebe184c09c86d1102616f42bf89a5020226b42ee8042820317bc5c440eb828605244378031028a17641ba80eb16be07e40f981cf12f218b44d18461024e0492075c03f028605144868559029221bc00a8349056614243af80310c2604e4075876d0b0204044d0811102420494230846708ba268c4d689a50c5a18a44ba81cf06f225e417f871d06562e82092c03f028605143b681210b0224342ac8015069214243af80310c2604e41b585cf100220b43ca830306f104861b585cf0dda1c9c5a641118286052443781390bd61834088410188ca1b5a075c03f028605144868559002a0d2415985090ebe00c407585dd0201044641d89ac8203050c0a4886f027217641ba8101135a19ec1c586d6820304e423386d681d7050c01f8349002a00c430985c706e20dd41b185a90a5614a42bf857d134a26a42ee8043135a03ac3ab87550d9e1afc38585e50c5e0644446836d02cd03ae0a1814910de0acc28486390d161b4440940438bb20dd4325867a802b00fc01886130baa0dc40a48143027205140a3801502061564082886f119226bc07585530eca1bac40189a10bd6010c4d685070ec22e2440889c71002) (ReplayFast.packedGroup 6 0x202614781df02cd201e77f849b1e0d0ede0c2807f076e0042401c16502ce05fc30291b50d851ffe35f870d0e0a0c2c8d847f5807211d401947ef865e0bb2265c3f509951fb621a91f88da306140b2452b82da175c29586d10f6d1f7e7928acf1e3d12d625a8ed68da3023c36884df095a08ac12b83a10bba1f5a3eec3af001d1f5e7708edb159e3b8a1d0c3a10bd11f26380830b0e4d14ae2eb816d0a56073c3db47c781e603d406a816502ce1f1610281948f6f3b4c3d4c2d70f2f466c110452b811e1b3c36d852b24b2125c25187970ca2177428f8ed51dae1e6c1e88409082a3b7c378837b24f219b4588479b9daa3ae43c384c71dc51e5e047852b092e147c32887748a5714ac2ee8795895a1e1a3c9c2d702151e1e76a8777a4a23b6a295c08f0d9e1b6c3bb84a309161e1c29587919daa3b7476b92531dbd14ae29584f30b36166432d81df03b21e447698eb9257a3b8a3c8cc4d045609d490182df0f1f3b7476b8ee50f170fb4065452b8bd214ac6c1478780321dee1f18b2d125d1dde04784950a3e48643bacedd22aa3b5a13dc27b13da05923b9d1b123aa0b8a3b6c7430e091d960c081648e9f194c31287048e772ea478d47378b2e04c238ac66f03b2195a378c5dd0b821d3436489e10d811b8620a8f208db7023c253811501611b5e04786d68d9f051c36743a18da2133c26c84e1011e31341158275055e0e840b181b5073206fc1d685d3234a0dec367c145015506d61ca81b50d9d0e860bf818507de0e8236bd2c525a2174c1bd46d1811e49641ce8b31092e129c53c8593080a0dec0a380aa8d9f0e54308846d0c9e19e21d8c4cf07620e6a0dac2090c2106b60da81ad05d91a2e04a868a8d571d0c36146958d8a1b0c288859b09d918b600c83e3165a18b41c54693811a1a2e144822a8ce3104c1da81bf030a10a40b1816523a20abc30841cf850e073a305c743071514ae0c2816504ae0a248a78ed282db05b4295860a8c7b0734945457d875e0e62295c6650c7a12647688edf1dc23b5c29584ad011e15f424a8edd0a3e17741e88edb082a3b5426f84e10cd33b8c9618eb88ccb3b8424d8ed88ca300648cb463d80323b8424d91971db1182e0b685d70c1618ba31ac095045518be7688edf1dc2304476b862f1daa12d42ee8edb1b0618d4772863d0a3e0f442048399073a14341d7845e8c7b209475c91970002125c26f81cd25163b8a31ac0ff0812489c1ce8eb909be3b8c136930a896b17a425a8edc8c5f10541c783a51db617745b58edc8b53128c2d4462d8b3e1142315c2dd2275189e19782e88c17175c0b68ed10032182c8bf8eb88c173b7c04785ef1a763b4a2ebc5d70c15185e5ae839a8c173b64304c0691dad17be13293108bb70f8c596838b0e8a11422ebced90b723b542b1c487090a147c25683270ac617a22dcca590bee3ae22dac5670ade0f822d7c71105b61bea2d6c4930ace2d0a2d4c4cf0925160621b839c89870ec42ff837b0b2a194a1f5c09309a6128c24943e7886e0d961f18a2507bd0bf692c84950b2213ca165c01908560fd41ef41fd8726102493f83e28393023c4f3416d85963b447718ee107ce3b540b6849909363b64295808f095a13840578eb901d2031613680c482db3b546078c131dc20fac30985dd1db61b341b28ed700d23b64047917324961a2476982fd189a07f411582c9038a072412b819d02b6069c0b691e887d73b542f48edd07d63b5c25acb6b1b0610240df43eb8bd23b5421b81bf1b050f9e2c085dd1db60e9414f849b1db24b1c295429f9dc6177476d86cd074a184c7688c0f182618e42a68ed7070a0f9c1f583a524a2130c25a829f0bea1ff40b591608b4f0e948ef45819da23b8c76e83431db213d4047857d24323b5a27acc110b023b5c1f68385073e360c5b583cf0712147c04784f5092e4ad424a8eb90a161374079837b00fe003a2c0c0190b0245bc27a8eb88b4b150c480893d07c513d613686b70e5a0e4c27a928a8b0312b42638eb90126279c24b8ee50a3e1c4434486a90ded0d0e24d831d897a1212165c34305960c7476b8ed51dc230442c08ed909be360c1cd8b31073a49641d9844113a916062ee8ed50936360c2428487095a14bc1cd8ee5076646644f08926863b0b2c1a185e91dae3b5418e8ed909be158e6c18413876a0e6a18ecd83076a2efa165c5810686158c76885dd1dae3b6476d9251095a14ac2ee8edb074a0e3c92884ad181e304c1c28d830792023c92c84a30b4a3b4c1658eb901e6038416b918885970e941c283eb071e104c205925104ca12dc0ad815d044216f40b5816d063a0b2c5ab45a58bba08ac11689e10592249c3608ee50e5a1bf22c7d2590b0712b492845818bd20d0c2b18ed718223b6476e83ed1b0615f41c2839f079e2dac28f8409011e4ad424a84970946136c1bd86710ca6195c3a786b903ca0634308457d87da126404784950a3e0f3a2b1c5630bba3b8424d85659dae3b6c1d2838f070a0f2424345639dc2126c2afced70a4a3b722a9c4bf24a114961f6838516d60e241c0438d9dfa0fb4781434b8a5e121a1a1c34b06860d2c1bc8525071a3b62292cee100323b4c76c8ee505b2153476e87110df6149428f92b68a4b1bec2928b408a9f1b2c362452b89324962292cc110d121b2c29245298e5a1bda292c08f081210ac1c984ad092e))) (q (ReplayFast.packedGroup 6 0x225e0e891f6911b02347a844b5a3321aac28784b49037059c15b81628e8f0844487443d811a22320ccc001087a0f7c1f283e3121607f40cc85e101161d1c1d289250116179c76587d7112d1d1e00083e31d8a1f5c6d1443d8a5a022c0cc80010812242c0fe85e70bc2206c762849b087e10f47da8a7d090a121c7dd84bd0a3e0e2c7dc872d0e8e192491681c300be01c46d1490b811a07f4485892300020f7c1fa83e507c60e940cc89250116179c4948ab11f8124a62f3808b0bca178423f8a2b0b2a2e7c3a185a71f8d249624d8384924714b44854915831228f2485c1fd0332179c2f080011036126c1a481990bc2179c0fe881b093600f41c3840914fa0e4c25684bd01163dfc7dd89151f763ee48cc885785ae294240dc08b1f6d1e1e0e19228833306643b4851f0f0e215c3c381990bbe206c488483b81163d423c3c00103320f7c1e9c40914ad06664858387033200f4486883b01161e1c1c38485095a12f47b08a7d1ec60f4c48ad2930c590f4e49387430bfa0e2c1e9865283fb00040fe490b92160e942ef890d1221242e486890b07ea0fec4e885df08fe00041f18a2b0b2a2e7c37691df01163d8c3cd8f609217177c1c3819912160e9480d841f14ae24460458f5892170e1c0cc890b121b12fc1c0490b9136240620f838e9133022c7d9481581163e020ccc899102a24040cc85df1b6e022c2a98d9883330004038819907c64534030833d0b2e48b20ccc5df13a210f4204839f074a2bc4265819914ae3d62480c1831b7a126c24284bf1219226640a889912162402487c16302ce0adc0ca490b8bbe178c00083df0812242c9748db6921700041ef843f00e200d404b808f001a404c807901102d2197c4b94901913202340c1890100020f7c204808f15a60e3a480c5dd0ed2147c0008dbd1b6a36bc6dc89010b5e370244cc899102a00041ef84091216295c486c08b1b31242e2f1800100e22d4401a80970226003410581b89133060c44c490981163ef2453c08b1eb5226e0458f5c91331da428f800107be102452b9177112f022c6d3489181163f02446c08b1f09215e41d8486907b36e42ee8db69077126c41ac08b1ebd205676a808f102a3b6240dc3a5000220664e883de902b05b404585df1db6154c75c47938526059239ac00100fe1cd440d4183811a023c0c188150ed21e4c28f8ff322ee3fea40ac071011600043c38819166e0f8c0a380fd10291e4e038808b011e00043b480350a3e043c04b8b37106a1e4c7f14835906a3d7c2a9901c906b126c949876883fb12fc0fe481b80fe11ac007481987a61f5a40ac43d09951fd624d80688faf000403887770b2e01823e2c20705d91dde00087768f6f070c8a6479b8bc6177c3c8c74314522c423c7c3e10e0a0f94935478787f617a23bbc071229a0184334c33d0265199625f8b628c4712fc1c8460984ea059a2ebc6910e0d14ae2df85c909d912d62768b3d0b320f8a0b6c16d0306175c3db852b011e188c5648245096a1822311c5a9073a124c24b8b31094e164c608837a8c13059c0b2914b040a475c60882ec896b14ac26f84ad096a177412b87d687ff0ffc1bd45658b2649e22b1c0f315aa283c06f452b9db219942b18608836b06fc0c2816302ca0abc0da44b5896a30442f4801907ce19c400180190aca14aa2ebc1830c4617742eb808f0eee126424984ad09be13847688ee10cd23b6a3bbc16d0bae023c0c186230bba08c47708c111db616a4160924b1dc6137c3608493092e0e7459885672449175e33285d68ca30064265837b08520f7a311c4b50ca212d476c86650ac516e625684128a9b051408a837a806f083c10a8036853f0f8c1ef8591173d00e621a84ca806700cc91f8038830705b414f8183011e153424c8493095a16e4311477584aa0c3c05645b98bba1e1a160c2c10dd5153e15f8511234515362dc8ac90c4608c42ee8ee10f6e15343cd8787051212b42a7868c8daf05140a480328c5f0e946c746238c4617a40c1808f1dae3b743c787910eea0fa428f8ee3092e2d243ff88028acb0c3c18687f50ac9188e00c85b9a32e060a2b2c369061e0c3404380328abf274452e454d81160a1c117816502ce047c3e2452b811a2b2412a429f83060a7c76a852b0a990c0609d83008a9b023c24c84950a3e124c25692511db617743ba452b811e126424984950a3e12b42a18ee11daa3b9427a8edd0bba1dda27ac71105ba1bea14fced5030614ac0b6808f04623b44770862f09ea0a7c2ee8edb04624944256868d0926125c37886cb124e49e227acee11dba13d477187750d1e147c38787110eda3b92295c16d030608c4295854d1db914ae6088ee10032023c2d28ee50e221a3a0c1c66503063b5429585dd0aca3b62295c54d1da9060e0c18ed90b723b520c1ced90abe3b520b6c16d0a5612640c186230cca023c92c8651092a12b426f851f0bba3b8476d8ed70dae3b8a3cac07f006d1dce08a80388daf0f3c1be80a88c47060c2ee84990cca1e5492c43a19e76154c76541838c4612642f48665011e1b6c92c8495016202bc288859102260dec39581830ca20e8426f84e10dae0edc2a591a30ee60d7c1e0870683071b6c08985110b220dec04785e92432000c1db801f004e060c94f80d502ca059c0bf86010c0e0bb423e81df03dd060e28884f30306468a407c2d70339) (q (ReplayFast.packedGroup 6 0xbe616a82f89347000421b83e70bb2267c53046d58bce08640c186d51346290c82649a38bce060c10c86d50f2e37aa4d0c00107ca0e0c94983e08ce3184c33f85e9093619c44d182d71342290c6d649a3830625e47e646718c2619fc2f48001134624443388dbb17760b5c17c8a271b05268e0c182d7075206146d849a196ba104a3cdc79b13330b5c3d4898794863f3a4c1c001089a07844ff84450e66019a3cdc6130f3624443d4898305ae203c110821f2276068c0d2826304b631ac63691da93073f5c4bcc2d7148525ce13291688f37060c16b87a914863f3214fc001086e0f9c1ce85d90b8e175414f879b09dd259e7fa85df1ff52446000843707ce0f7c2e785d91642101a40ac39f081217d432186f18d961cb436043f1867627ca17cca6508720e641f8839c8307023437882f911321bc448885e70bca0be40c18835102a257c21e49658a3e17ea378c9831222179417c86f1129302344a446f1811a1bc41f68983016a24442f085e505f2000456183cd081210540478eff2152399c4c38dd68de3260c378478d811a1e324b1d13d213d257685a87f5213125664ae8093012a3d424a7c5531fc9252604790a69223023417c883b05f224440478fe29223060c17c86651fc124267bd8093212d229e15d86ea86670ccc0994899811e252241ac08b1ef520ce09d88008f1b023c84b46f1811e0be40c1808d212d17ee3a1870d0e0a0c2c39582e3236217241af86eb0d5507f60fe87908ab3022c0478f6a85f7105c5dc42f985f60be42ac81830bf617944ba87f512cd17ee4a8849b00d225ba2acc2f905f6102a262c78d0bca179c884440b921217942f1883485f317ec1d282fb03061bc42f2862305ae25cc9288221098a12dc13280bd101e067c10f838f0212043417c8bb50816156465c8b9a8de302d42fd83a50bd6060c419867f0bd2188c4b19251095a131c1c78409082e10540478ed91b6a405c72090130de21dda419c5fb05f6154c4a7478da00a178c80445fb85f620cc2fd85e50bc222622fdc9110bba229a17dc61305ae1e342f583a505f619fc2f4880f043e0684118815302d217e42fd86190d0a0e1217dc2fb0306252c29289510bce022c0478fac929725e42f3896e8f1b0bec0c1878d0f0a1fd44a3c9510bc2023c4ac478581161e123c6c183128e44f44a547859eaa17847cd452587da0f3c1c084810a490bee30988330bd60e9416b89650cfe17a4928822104c6099405e880f033e087c17d8109021a06840d281a3046215640a9878502d21e3494d87ad03a9259616b88331306060c4b283ed24a20f3c110852304b602f410f8b91021125964b185e712c9261e038877700c2170c2d18a2a9067260c16b88330bc2023c6da8221125609947e848339066023c6fd8797148641824c1c4bf24a2060c5b1913f128f251c2f085e7220125f6047808b1f3125e60458fa092a3023c4a84975811e022c7d44973811e43d24a7c08f129d242645385e71211259e0c18967200925b64b985e512d925ce87e85e1200925be0458f5492db17748014967830617942f090fd01160e943118f9c9297023c4a54965811e43da4b1c08f200125864e8914c92bf126c2924947a012177c80141fd88e62c420c1c08f03fa060c720808d128e35cc73382d704421e5c1328e5492bb3f8c0488f56838f10240e3495b823a28da4acc08b1f4d25460458f56929f253c80a85e52239253e2f3894d8bc640424a5c94b202a178488d494b8bce177c807494981164bc24a3c08f011638aa4a2c5a102651066204841892873a642ef8e9292830234733493f811e42aa49ec08f214924ee3a1870c9273154c7344937893610f249ac553069a42d240cc2d70f2d07f649a85e70bc2022c0fe8818926b060c0fe808b1c4120660c180011c5a38cc1d2849b070a0f9440c4933846a313a2d7c5330b5d24c6006880d002524be2f385e31c8924b610792008faf3ecc2f28f58833333cc0ad4183811e060c0cc83870fae02340458eff1fc6375c2f285e100e21cd417f90a7214a10fc854865f12e605a4006801101fa0eea3ebc18303320004046808b1efa3f8c6eb85e50bc21cd485283a5071e102420f83e307be42a45158595173e1e448568355898e49420e3c73707c5060e04781c703060d5404583a503320004928838f08120f8c28f82d70442067c08681c3023602f40338ec286ab17840cc8f2b1bf60b5c04582ff0f2e10fc830913b22310bfe00087d707c5071e04781c685f70e9417f87610ebe17d20e3c1830bc206641aa808b05ae24b408e892f0212087c17d8233038d24be6fd8bc505fd071e0cc808b05ae071c496d18b033a067c5da8f6a838f0b5c0cc8001023a043408482210a3e156409e878504c609941f191930812012c0e181c7179232c48fe479782f20ea239ac00107ea1cd41ef4355830617843cb81991a5e446c0458fad05ae0bfe08e83a524a212dc1c78109021a067420882ff1725060e04787970306023c0cc808b1eae36d41aa8fd10a5b072c914435583320b5c3cb892b06aa14b4807492b830a0ea2494c19302a5249648a8a5f2499060e0cc8387030636d23cbc08d0f2d20ce047900e8f2f179c0cc808f01163f8c7ab84a185ae088413287971fa1123e250848e8f1f0f8c492878e8d1f147c419868e924b102486c492385ba0672485c1c32515) (ReplayFast.packedGroup 6 0x30424e825d01e2492493d83590ff5071e2f289490bc2055400082630cee205440381d1023a012c20483e307320e741ef896b081a071c68f43ff836a17a21b2c5e3204d0896047803307fe0d942508fd10bca418c6e483ed0bc2179c6438219044a3bb45b584091caa1edc67c4225a0c625a483283cf0a6a1484835822520d1148628f85350bf641aa250c0330942179429087a9129114861f687390942178429080330e8e1e3c4038735102a197c44b808d1bad225e019800102f22f240b281c30c8e10241ce873300c201c44a04815811a42a2403c08d1dfd1e3e2f087470f1e1cd4403865f21ba06845da861d134e4a5c3888e00900f20646fe478f903236323a3c08d0e8e24f239cc4a10bce14840198f311bfe2f240eb81dd0bce34b404689252156068440744a18066128495d4521811a1ce401987a91bae04740bc85208e8f20646fd4739806612847f1436587fe00cc1b28fd120a6179433b82631dda41940e88cf9190d0d961ff808d00661ddc01983650cee1ea477f436580661ce43a383650eef1ea484b43658bc2179401980010f52333c85390a506ca42a23a3c7390bca00cc131909705ae1e5c6f64739806600047f18c8520020f9c36a90128e6b17842f2922f03c246021ffc03303064114046803303061ea484443fd87fa0ffa34fc1d115e514860b2816304ae1482221c44308620dea305c39d166210d45a244e58eee167403044c587060f3a034c56b0a8d00ce2628069006513160198383226d0bfe272809988820e72019c033016a060c34f85e505fe433c262896d09363a246f8808d2136261c885860b1e42190c04c897920ad182e2f284c512da023484d89872216179c2f084870a3e14cc88685fb220e02640e8922920ad0bfe01982ff08fe0ecc04685e70bc2179405a90bb1d5626a4702809905ae290c83b42ff8bce179401980b5030643ac73d8de909360234846860b1e260bfc21f809905ae290c824460b8bca060c2f390eb0bc24384046908d130e43b401e84870a3e14cc30590ee8d3f1a7c39a808d13323f8239ac67700661cd476e8e0b0bc605b239ac08d076600cc39a85e31fd6392416b83270a3e461239ac9111fce408436ac2d7144d1a7e01981831fe23fdc71e85e3064e3fec28f917686931a7c383429f862a1c1a019c29f0bc200cc04685e70e6a25741a4874712c628fc3c787f521423bf436a909d0cbe1ce23c7c08d053e178401985e70e6a25743a3834912c628fc31090a10f1e42740e88485238e47da3c7c08d0bce17843098a7d090e25948514747853e00cc04685e70e6a126c4b14739890a12b41cd881507391cd61a48677011a0a7c2f3803308fe000439a880707c11cd6309829f0692098c04685e70bc200cc000873509360f8239ac001216a337c1b290c08dab2d74226467780020be21f0c485090e12b428f839b07c20e7c1f2838486cb07448fb840906c918b60e991f68c43126c1f684ba869302340c18033053e179c31087f50936421c2f080330306422c000862d1df60d24847865f090e29f428f878f21290d26000843f069118b601981830bc2422c30980011cc6374c39a862d211e026433b81d1038d18b60c185e10bce184c243848514fa147c26090950bf6424a305c60b0c59198623f8224853f44f414f4643889a11142728776853f184c32185eb0bd200cc23f80b5000202343308fe1053e1b547f441c78cbe02d401e811d03d247dc0e3897e8dab31cc17c83651da6102444b4661811a00cc0c18fde8ca300e42a0853b0ca1190e0198643011a3f946d785df082627c47f541b5836a104a321c183011a3f7a310c08d212100ce89e80328c2f113422281e113fe470430b87470e71185e226844503c227fc8e0873900120e622fac10d017a0882290c1c30b8912ee24284ad184903ee204804a8067185c2f086d5093603ec01987a9097618844c385210cbe1214256839b073a0e7c20485f523ee190c36581cd0e5a1b0482e452192f24162019c0fb0c2e178436a849b00661984290498389822b3a330c67f0432184c4c382d714864174243851f0a6617ec82f4621830625e4821452192f241521d4c445229900ce2f08613245e1484531922f0002260c16b83a90f2e05dc0a68bc11ae200cc089848705da14cc8dc8df88a43060c26ac8191bc912ee82a90ff09670b5c89d40fb81f61b541d9c49b05a900e61f1803907c10e9e26a83b307350b564d08485095a315c1c242638bc2000421b83e713460e641b1837505aa19f40f2865681f7185c2f086d50936060c3d480fb05ae290c6548ca7208e412c32f89a1090a121c1108621096612ec290826304b60e1433081a5074e1f4207dc7a90c2e178436a849b01f526ae19b81e481f7060c07d89ab12f239424d5c9870cfe060c16b8a43209e1e6c24349878d9a1304500479b8a3e14cc305905081f7060c4bc90468133267c0bc8bc902ca0cdc04c81eb124a01c407d8a70813305e40d48207249a02640064671903235ba30bc6130daa19fc2f4849b0ce20b5c4c381831fe20ea430386168dab1e6c2f386d505ae290c82d82d70f2e37d236ac5e70bc2184c23f80b500021b543d489a913560be416b89b5833e44ec0e88ef4935725e483e49a9800210dc1f383e307be0e741cc83750b8e17545cf867d162213ba4d3c373249a095c4d2c2310439)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3415b897693330ce4097898781ae000a23dc1630529085623d82148eab0ce43aa497786260bb4105897692ff0834108815292fb0c248d84977841a003246ac13f027623544634975894a12524b2c2b912c922f609f813d117222f437788be8ee7006436b837b09961dca3f7c2b50fdd25be25e826724ee477a4b6c279047e08aa146c1df051925ae05580af0ae604620d5c1ab1719259e143816492cb144492f49638ace16541bd495d9e3a14d479a4951a3b214d4299900088a32d0c22845f98bf241ac29a90528bf314cc2fc4803812a12522dac5b51005252e1248102929308f413c8634928f1d9c271828b0206029c0724945847e18d24a0c4f109de14341cc493f80be2514031493d8aee04620b0c28702c1249607980e0842b0854042489b866e082417646e38a321b8a448c4412475200e285877a8f37159c285860b8b220dea2fac25715a9174e0e581d120c9135630589e68073006401c41f586de07d21f8c08f0ba5010e22d804286db146c1b643cb882e295a1d4c90d0f520fc410c83a912f20b5c26a83cb023a289c26290591006481c2f3905d0bea1e6c08648038bca0ea23cdc96520bd0f2e4bc84d500660f2c8a184c51dd513561e58489806648621e5c3cb12f2131472943cb87e20f2c01983a90006135400d89791c1a0b5c5138e5b0b0212b45668e610bce39744c384891cbd13564bc8e5687530ea44bc8dac87530f2c26a8033243213141d4473b80e2005c226844500c245342ce866887533f3c13284b30a5a05748038ed703860ea22edc01907cd13564bc8e3887970f2c2ed873b098a135239dc3cb0ce313147f845db879625e42629042879700cc1e58891126e006433843cb816a0864019847f0e7625e47288fcd05ae450c77485db09e20a6c82784c104d20f2c8cf8aa88bb700642f3904d0936121c28f879b0bb51cee01992670e423f348288a7d09361cd62f3904c8e430994296873a80d301a438346178e6a185a2ebc30705c516e63908704893b3f542f18fd889130be421b87431622196c10481e506be0cdc1988a730bae1aaa205c2d723150fc648683f1081612240da92bd093906d62ef81b4893b17846df41b58bba06d2244c48907e2200a205c5df07e2102c24e92bd0066226c24d87f5090a16e46fb489b92f2215e90c8e5e900717847fe449d87e24af44bc904e88170fc4244897921010fc61f8922307e217ac3fa840a87e30fc424e880310ae17742f085df07fe36ca42bc5e112f23f3a401c3f1093a17847f8449d9136127417c88571005127644d85e105f2249424e49378066000a492c437162217fc1cc4911821e08c4058449d92f212747eb489b8bc222660198891a43238f21f8c3f11122178480685df0bc23ffc21b8899073a0e6430385ff02ca1afc32948999136126c44c489b886e4b94242489992f2420a1f8c5e1112240ac44885e1201a177c2f08fff113227c41cd860307e1226616b888d144e3d2a44bc4b31df11f5e0df83b5030a1f5a448c2db0be922360199266907710e41ce42f980360be241ac4bd070102fe09d813f017d209e2f29076902b1d6c3ae86f8900f12f481745f58a6617d456644c58a62131424347d782c6015c00847b7904e069a3cbc211010d1e3e2cd87508f1b11e41e2478583963cba3aac2b7052d0d061a087568913130413484890192041c903474783a2277a39cc11d03a625da33bc267250d171608e85c48c3f0b6490341b383662d422fdc2d9231517e6298905e8b5f0b748c545598b361d52291c26504d241a2290c11d0191103e22291c10c2e103c306839889cb44442228f26896b126c51f44a18dba1b0221ec445037d00be564802e87e31b1436083f10739106e19a8756881f11140f0865684bb107434f40338116060c019825d081e3e3c2f28f52881f060c12e80331ea6060c019825d011a3de416b840f08fe00042f38f930fea3e2c6ce87971ece457c2d782211f2a3e5c12b913b096a3e42207c08b011e3e32205c9670bce178487243e189d2113212ec25d0066226420585e7087a1fd4046825d0066226420585e7126e00041f0883488172234048883a87673e842f38f5486cb3dec04a8f9886b31f5c2ee85e11eb50b5627486c484bb09749118033000225444a3841b04ba00cc2f2897505ae1e5c2ac8b6b044210240cf913b0732070c0ab840f073e187a12ec35906ca126c16a825d00660ecc2f2896e876700048b78f9c86cb00cc12e840a86b3097401989750bca2542131c2630bca0d92131d0210bce44b212ec0330c26097433b83590942179c13183b305ae22443d489b4894319dc30989110066226c24ec2d70f52067c89d81d11da10d6612e86770c2600cc1ac82d7093a098c513840e893b00cc4a8425d8066252c4b7878512fa0b5c24e825d0f2e022c6cf449d85ae126c1108485095a203c0cf839b02ae0e7c2fc86190709106e8b7808f1b41103e047800122de3eaa1acc08f01163b0a12ec08b1ed108967ec85df1fa5071e20e862c806700cc11281c7030625e404792ea838f08944bc8033038e023c95d41c7811e179c01981c7011a24fa0e3c225006617944a481c70f1a02d4000825d100e2dac204839d011a399c6eb807109c9097601985e5129208940e3878d07da072c08e804b008e0f3c204841b081e05042918399073a0e7c25683850192) (ReplayFast.packedGroup 6 0x1af43e941e78c720cdc3ce87a11062202c5ba891b0c9a248439f87410d4e13c427982990b22091448c8c4d0dde0c2c48f414b827604f448b813f04ae26ac483814b032f031c605414b8272105c0e58cad0032173430583e2808f008c015804681bb214c06e886081af12b41ce8023004e04f409d8097167e244c1c48047983e008c0a08027027604f44298005008e070c0e58163194d025e011802b867203440974023804e04fc09e813b11520ce4015812f004e00ac09e813f027622a419c8141107e035c00180231156083401087c4804704fc09e8027027622a40158141107e025c23c8023042a021445d8369040e22b40cb88af170246c42d185a1044622fc32c88b512fe18ec64a4023827a04fc0a08027107e025c004813b1152035c01580030672095c03e8023003204d445985970b4222e445a83c91846052c45681e5050e453c663414b8386072c0b18cac812f04fc09e8027027622a406b802b01ba22dc0018141107e22c40098211242222b40cb88af1702170c2cb85a1010a22e445a8397004600641c488b30792339a015c13d027e009c0a0883f027622a40268987004e04f409f813b1152050441f8053115a013401588ab032e22bc25c813d027e009c0a0883f027622a402988ad005622ac0cb88af067201dc09c809705da0c2c451813305d6168c3824097827a04fc0138141107e04ec4548053115a00ac4558197115e0d9c8d8813d027e009c01588ab028220fc09d88a900a622b40cb88af009a12e2015c13d027e0504013883f00e200ac1b381e6805704f409f8027027622a419c8141107e01dc09c82ed060e0c54099813d027e04ec4548141107e015445a8053115a165c2d1870d117e22f432d86411aad009e09f802b0672009c04b814b0002035c4d181330e6604bc2df85a30b4204641b3831306120c5c046808f013e1c2414a82f1044e238446d88df11ba238c24086f51a690bc6006815f00c5089e013802b02960ce406b81330b7e04641b3808d052a1684399839d0002268c2d18309062e1c241b485c3025e025c09f805308f6196c0c280090cf6089c0cb88ed11ce23a447788eb07121bcc67f42278e1204fc47288f511e623e447b88fb0c7e1bbc6ab414b80560ce4013814b061e04e415a82ed044e01dc09a85bf0231089e04b802b061e04fc0a08227067204e415a82ed0c8625dc1784227844625f20a5c027044e052c9268be48297025c013896b0f7215e4113809700560ce409f81410612052c42082f100b245ba420c34f00551ee61138097004e00ac19c813f02821ee41b4830913560bc43e2c0850b8604d23dcc097004e25aa321c205001915e604b802700560dbc15b8931001a0d3e026800285e321144218197108d089e04b802700560ce409c831312ee079e1b7831f036d025e015833901a2025c09781e700b2000a0f3c02b06720ae40688097004e04cc2df80a302320c240a5886b02f22f920a5c22d0529009e0158027012e034419c9143025d009e0158339027e04e40a0802700e2005c00682b71346000c42780d70e6604cc42685a30b42453410282f102be0bb41f78095053a079c18b86430eda052c6338cff097e34d2013c02b004e007c4cc402780560ce409f8139028226840068843056e48444228197108e0c2411383ef149604d400182130b2e1684013801910a21964427884b109218fc1e48d0c84730d3c38f418b866e1f1204ec32f053900ae0c592e310d2062c3dc813f028204ec42088c3005601dc1898b87023206dc46885730af20c7c00188cf11ae0fbc04e88c90472231a434c18b22ba062c3dc813f028204ec434807125c62102434c86903164b8a434c18b0f72050409d813f108201dc43488c9032e231419b805710e20d9c0d0800322de023414a924d136921c609d813f119a05044208139127a2e1c08c82ed11960f7446885730af20aec1e486a511aa3442434c309044e269a0c5c7b9027e04e40a0813b0002005c0c58869108201dc02788c5032e232418487ef134d21ae116847a90cf058c14e434f9052470c11d418b8f72005c09f81410276062c420886706260d3a0c5c7b9002e01dc43583130316486a435c13b027e230c434c7b9002e095c05f80f317bd1ee612b88c10f7221a4002887890d321ac0a0813b0f72219c460825701e6028c0528877242221a40cb886f06120464438857710e521de09f8153181e2cbc622486b828204ec460886b10e6009c971486b8276050443e886f065e0c24171822311821ee412b80f3014a21ac438c141027621dc005837d10e121f63dc81410276219c4608257032e21a4908887981e6028c435c153017e31123dcc8c10626234c1a7802525c516c665b81cb185d0d3e2d88353069e050409d8b870232028c05288790af221ac43b887d0d0e08e4437832f05d20b8c37682190f721c6a11cc6870b620d4c1a786f30e3620a48e182d70471230609f81410276210446088d3862600ac47e85cb023123060a0813b027e21042dd835706a60d1c2d58139118626a44648197118a484419b820703d60794460863902aa26dc176831711ae05bc3d0883710160b7439f875911b2193446949b784ea291c4dac2d718e126a609d813f028221041978309044e0b8c11189a7003e000a47ec02b11f9269e94280ae927b00b449e49a38672165c4c381329343)) (q (ReplayFast.packedGroup 6 0x461200ac0150b8e05240a285cf0286109c02480348287265c5f3401586d60d8c17284f1069e0b5c0a48145002a1dac6034015802a05240a28923034200ec0cf81c30a3e02a40a48143230a2f7400d805e869f13c42888bee81530d3c5f08029003205240a280a9007617642e784010bca311a1b8c033015902ce2ea81450b9e051c05984ab011e1b3a1a7c34f01220dc400a8143028e037c11186ce869f0dc41a7457984ae4a1a288c019005305240a286d7005200d21d5c01916350d1e1b583630a860d1a1b8c3710126050c0a281470a210dd6054803a86e305140a38033198202b435186ce82a3074452040a981520dc4000815086e302a41b583750bca436c0de40a986d60dd40db83ab015205240a28001006902a61ba836b037217742f185d506e205240a285d90b9e051c63f8bbb19323234007800d015a0e7c1dd8191095602a41ce8bc7092d02a625684df01523272288c0e1091602b2278c5c70b9e152c21344b986d60dd40148633037911ee0e58158884f00541b5836305d100a601483ab232e094e01985d5028a173c0a386cf015a094c255415182a21b3a1d5c36b06ea18cc0dc434f86d60d8c1a3c2e300290cf619a82e8862b145491e42f1827a059c19e82ec81cb145c0724227849218d210ac5950f4d08363d388030a16166427941ef851204f20f3c7250e5614e42b88802832f1ba43e981718a2a124a0a5c41f0c9104f60b2820502cd04e60ec81630426195a06ec725149225d439440d78caa11043a940d58eae0f042cd87a6819b144428b8492818f0ebc00840bf8a1e0b0204dc2110111025e7758ef3082a3ba2028c50b0ae20dea024c0190a95010e19c80e3026100ae1888726804f088c66a402380860ce401182b901a200ac0288295011a0504013813d069e450c14e86a7007a16ec1a385ab0006016402d801b0092215442e8133039a16fc2e185970b46218c432874110721f9421283c90806216a028c0230086034419c802b0572014404b800500a611ea04bc023008603440a0813d004e0ce404b80030136095c42f808f0e6604cc430859710c6120405f8c50812f01440aa80230086034419c802b007a0ae401385bb06ae0d1c2d5813d0282016402d804d10aa11ec42e87330266218400585a310b221941c48641084e07543d987e880a3009c011802b00860554068808d0006012619c803d0b760d5c1a385ab027a050402c805b009a2154399813310c221742cb85a30f4e219432081d50f621ebc3f38839084e1d0425e84c718a1010e0158027027a050409d88530086013c49b4043827a009c09d80230282214c0028903005601e403b8b3f0b7616dc1ab83530086246c02480c70d4e03540b180971226014400180cd01ad03561d587db157605ca063c13b027a009c015814110a6031c06e8912818f03543f18837004e04f409d8907004605044298005120600ac59f803d0b7616dc1ab8353068e16ac0b18139103a1b6448e80c70fb62aec0b881cd0e82109c49086bb012d031e1d580c707121af448b41398ede198c0b883ab018e07341c48741122e1afc49040d5827604f4013802300562cfc0a08853000a240c2dd85b706a647b43ea81391226058c06a80c712421a9c35d891d0be61b6209cc13d0276050442980dd80a224da06bc08d053501262f585f3009103563ea91ed004e04f409d8907004605044298005120600ac59f803d057216ec2db8353068e16ac0b18641018e1a9c3a088390fca109c1c48917041a1af436c891c818f025c1d585eb0be6247428e92c0812f0ae41c38389122e035428884f309e20a7414d8591065e200c0538c4c808704f409d89070282214c2dd85b706ae0d4c2f881730be21e943d087d910160eac021891300a2011e0c180028057008c013813d028204ec015809710a62cfc00282151206246c2f880471226015c48380c70f42202c5ba81d117b5031e1ab835302e5011e2f88141027604f442985bb0b6e0d5c1a9804712420cec063804316ea241c31c820703d5031e19d82b91022204c3ec8abb075605c41c48155122e028606a86bf0539011e2f8813b027a16ec2db835706a604fc12b863b0cce204440987d915760eac0b88389122e03540639287181500ae011804700560ce406885a1026d00ae0118027027a050409d8853167e001403f807d120600ac2f585f10be6246c024c91d240214744f0402b827a009c09d80230282214c002890300fa2cfc01584ad008e01240aa89ab120e072c0e68c2b0826307c1ab835301421e840b940a1986a30ac09e813b081216ec1a385ab106e202c050891b0c9619ac49085b10e82131c5b58c0b1846033490c4049827a04ec48185bb0b6e0d5c1a981710f3a1e943d087ad0fb2202c1d58387009212240f74049827a04ec481840906ae0d1c0a0863916ea246c327890700920752015c04700460ae401385bb0b6e0d5c1a9813d0272050409d80dd000a01fc03e802b167e240c48b820d01aa14442cc837b01ae05c43d287d907560e1c22584ed0a6e0fe43b440d7827a04ec09f825702aa26ac48381cb032d011e0118027027a050409d80d701ba00ac0038b3f0732035c023813d0276009c011814101ba00ac48989170a220354002890300fa01fc15c835706a60d1c2d58139041a052c0aa816302e20cdc0f581e7031508362f585f3123a) (q (ReplayFast.packedGroup 6 0x3aba014c309062e2c5404f8aed0ac20c3c54080f100522bdc23581a705de146c28c85130a1a23dc5898b0116120aac34180cf0475069e08b8346805303c41848317162a0c4c510809f15da186c2b086370eba0c3c540836705de115c01481a70472141438f8805160219fc58985130dd617846dc423988ae20ac416877d100216142c6858b0afe2c244d68b17161614342b68347149611e401e889303f201b20d3c30906d20504449847902260222078c309062e2c5404f8aed0ac20c4c31b875d0af6069c4168239161216642ce80f0834f17042bd8309062e2c541898a21013e2bb430d85610c6e1d741878a8106ce0bbc38f871d100a19fc58982b30dd6276c2f081f719220d3c57b84570ffa1eac0d3434f8b82170c2df834f080a2c5c3778b0a847315ec58a85610eba48e411c8b0b0b2e164c4d68af70276115c3fc4239962a1d742b0882d04722c5c4118831247217042bd8a210c36147c38486ef1a9a1fe422b8af70b4226b4196873d0d4e1abc3548aad16264b042f09024847317042bd85c30b7e0d3c2d180f195ee26b422b8832813f0c2418b8b150eba0c4c510830f15020bbc2bb8471047211842bd85c106ea2c2c2ab8509013e2c042db84fd0f06183c584848107ae1bbc58b834f0b462bdc4d6813b0dae1fe4351845d13b6224c1548771000e03c447b43d78aae0f5c38d460f8b6e14241848317162a11841ba8b0b0aae15ec11c85770eba0c4c510830f15020bbc2cc859d0b362bdc4d68b1702760cb436b86ef0d461c6c4ed86cf105d16de2848309062e2c5423083751616155c2e0857b04721d741898a21061e2a041b382ef0b6e13e4584859d0b3626b458b832d0dde1c6c411882f10621cf435386e90c1e276c367c2a903ee2d5a284c30916261b3c28085090de51b3e1848b1306121b645808317162a11841ba8b0b0aae08e417780a511ee1c9441486cf0e3d1c96184830f15020ab461046d986120c3c5408317162a11841ba8b0b04721b6441491c30f3d1b661848317162a155c1878a8105de1414367c71b0c261b6227ec5570b8215ec2bb875d2472141438d86130dde2c5c1a785a315ee26b436b840688c308e4238857706120c5c58a830f15020d1c27b851b0a32144c28688f716262c0458482ab0aba033c3cf43038a922c2a067c7bd23ba49a4067881701de127c260830286eb0c241ba8b0909f208e42bb8317162a1d741898a21061e2a04177857b0b8216542cb8593162e26b457b813b065a1184580855d0dae13f458986a313b60aa40fb91da8d4711c43e582b289fb13e41848317162a1d741898a21061e2a0417782ad0d521d8c40f882110022d5c22e81f71126276c004877088c31a8c2f186ce813f144c04f86970d45027e2bb83670a2611c41a386970956027c373423988e215dc1848317162a0c3c54083670cfe1a0c3438b131602145437386a3068e12ac04fc09f02e7136c24b402986120c3c54082ef062628845768317162a186c23088f70556158431b83670052224c23c800902a6276c0fb81730cfe08e20b9c2ab027e1d7481186830d0e2c4c58085150dd61b9c2b983470bd615ec0b984ab0f4a136c40084fd161100a630d81f900511bde8f381a688c3002c00389db112607dc230802889f30c2427c46d986121bbc58b83131442155c3ae857b0b36168c2cf8b09135a2bdc36c86d709f313e427e86f396021bc605288f68db3170c2bb84068daf04ec016889303f2010422e92548d9f15dc2388113080d1a8e2bb8471068e12ac089853d080519ee182833105d9199e19b801481334b141d8834709b20262331c46f0135194637e92bf033d190e13482651b9d18ee28984928c6710bc1a3460b88c21584036871d24721de2021c0430269109622b83c90849181616b82dd217d17ce16e82d71ce517c61f68e3e8bb70cec36045d9804200322eac00101e602ac012831312d5173e00d80191c2d17362cb859d0f4d171e32f86448b77022c492418182fa060417645658926159424b45b596d640422d8c3a5070916b6235847716211696165853b068d00be117822b23ae0c141764015802a00ba0c5c0150315014600a80508a23005444d44f1802a16d226ac0150ef5132e00a8962898700543cd41ab802a06aa25cc0150fdd114600a845085e3005417843fd802a0ff2221c0150885123600a86508907005426a4039802a00e222fc0150b49109e00a84ca881b005426143fb802a176a1f3c01507cd06b600a81ac87570054512437b802a29c21bac01508190dae00a848c86c7005422f434f802a48921a3c01506f50bb600a82ec85cb00542b3837b12c6164c36486c1072e0aec3018b4a84a700541ce8593166216b20a4c7110d121bc437b41478d2e145415886eb04fe038a0a2c29302ca1b1430282c50d2e14543754143895a2b3a059c52f079d02a6145822e80df279c2a1800107c5012625f929080531edc037401581520054014804907f62eca054c0a90052005402483fb02862f9c0598bee809300a400a84b90baa171c2ec85cf0ee6101a014c5cf0bb2005401491bb177500a62ec81490b9e005420181470052003c000839f07ca051424180ac802b0054024814317ce2ecc5f780a90167267c5f682650bce26940594049829205141ba40158292051400a876b0285005600a83470756094c5f340358a6a) (ReplayFast.packedGroup 6 0x280227bc937013217946bb85e11aea0fbc0009251095a125c28f91551ae2279c27a8d7e87df02642f383ef126e02642f080011af6380c00b80191b2637d42328deb09fa381c0d484f909c2377c95e8da687df0fbc49b8d7b003237d42628dfe87df179c04c41a9880a092424f822d045646ac197830907de1794211815302c606a49054099926e35a400c8db3013213146da4099813224dc6b48017003213dc6d88d831b66105c27f409989ee24dc6b480191b66005c6c18099073a102427fcb6b09fd026627083f1013236ec20e81d10cba13fe2ee8db889ef24dc6b480171b0600046db84f71b6213f46df84f9095a13846cc811d0192095c1348165027a36bc4a2819489f3000427c44fd89be13e61cd863b14a513de49b8d69003236cc00b84651b05133615886948993092434944b99bca169c6fb449f8492073a246d1431b0d11961d28aca88c7077c482833b02cd118620f91f688470a740ba82ec880b09d48db43d78ba247821c4c59722f10df608d84ad01cd07be4b68693051207bc117867b02cd0dd626f813e86b70e7459885930ace29e41a34357803212321a9c305097101b623c806c86a3006422f434f86ba0da40f243498066450a1a2c495092614dc2688346865b0ad414b835d04a9088e11192da865709f4147837a8107084404143298aee02b2181c0f306050c4e1cd85bb01c203dc1e2430f852604148bc80e680bf017c33180668607010c2dd430181e60ace009800d08f20eea155c7c705531dd4057427387da38ba129c657016e194a11cc4e30d8907fe1b4836f04a907ce20a838e828b138c0a28766834f138409f419b83363e8c27090d48337137c2718f8a82df4a3c056413f84a6125a09bc543092904b611183488247196c1ce872d254d03c610982b705d903be3a1865481d70b84386833b045d033e1ae836903d502e62c9844e816f0cfc3a9409f86c21d4a043c2130c1a2812042c2010bda464203cc5fd0c4a4802036c36706d2001c8d28089253a021a035c2971a3a0a7202bc13b08ba01042c6877e80ab15bc029c471068d00b628e82c70dcd00a635c850f01e1008e18b831306122c54510802915c601ac4498079160200b401186130c362bb42bb8475080d008e184830f15020c5c58a8313144200a4571806b112601e4580802d0aba13fc3ae82ef06d20d742828829105a20bc91c87a100da11d43b880850046014c57b8459100215ec2c689ad009a45bc099405380ae015452789ad065207c45ab80eb055223dc00289da804704ec09f835306ae008c4d688f7155a014c0028a4f13b6055c0b7406d960201b4571402d805a01b203cc11306120c4c51080ef03e2293c1a88357047201ac449802915c60c5c58a875d06d20d74052805711ee2bdc22c819b013e26b40298085010611d403c8aed24f61e8a04fc35d061201ac4498313144203bc0f88a4f00ae2bdc0cd80a511ee07dc1a8834506ae08e418b8b15061e2a041b480b91612142c04f8085009e479204fc36705de11d404f8aed105a1f0c2b0861b0e3e201433f8b130dce0abc3538aad016e056413940b986ba0c2403588930626288407781f1149e015c57b819b00522b8c22c80a511ee0d441a2835704720c5c58a875d061e2a041b382ef06d202e41c48463105a033c2e8847515da158430d87cf0e3e20143f9867f1626133435386e6819f02e4042803d025a1e2406740ef8ae60c24035889306d20d74077857b0226066c57b846f03e60d1c02a850b034d03be08982390ae60c24035889300522b8c1898a21062e2c541878a81014a23dc07789ad06060c02077c369061201ac449830f15020c5c58a8313144200a457185730472029447b80ef010a0aac09f875d05de0154026805315ee293c22c812324d249ec1ad87fb0646155c55689a31615048e184830f150208e4052812311ed03be155813f0eba0bbc1b4835d08aa11d404f82b315da20b41808561135a16f491980790106014c527832306562ab40ff8b1680f3170c03c80ef016a04da180c82d02761d7417782ab06b60cb41928329162e2ab4527805715ee116418081ff86ce0bbc2e185d108ea2bb42b0861b03fe1c7c589867f0d761b9a180c45902761d741778369010a0c0401e8b09019e02e41c4878124f61f843f987fb084613242b09136860704ec11c8573061201ac449802915c60c5c58a830f15020bbc934809f014a23dc15580cf06022c2204fc75d08aa11d404f88008603142c1a384c30b32166c5858af7162e155c22c830085671d7422a8475013e1f4211cc30900522b8c28386f083ff1d74400882d103e0bbc1ae82ad0d061d8c3e8871b0d4e1cc43768753162d066e2bd85850b1a15fc58489ad161648b40cd41a7961216244d640cf817203ba04fc56115d901ae035830900522b8c2328313144207e418b8b15061e2a041778117013e2c0405288f70a0e0aac924409f8ef21fac91c877d08ca05043ae84ff0aba1a1c24f87fd0e3611fc2bd86ed0a4e0c0a035c30900522b8c232831300d62882036c37d15d900a6189830914420c5c58a82ef06ba027c576861b005216cc06785c308d611e457b889303f21bdc3bc806d007a010409a89ac81e31fdc3e940cf861200a427c8b09013e13dc18b8b1506262884576861b0c6e069c2cc85910b362bdc5858b170e120f24377910d03fe)))) (q (q (ReplayFast.packedGroup 6 0x4c0419c805b02d20a5c1b78930840f1e84756892f00660e1c7558207027e09b40a147ab8f423ab41c3892f1d560e6c25687a51d2a4b0c10347a5925e44fc75547a1925e3aac6bb858b1d2a1e843fa8e888f4300cc00192670b9e1c043cf8e2f12f239aa2c5c03306e90b5601989fb05620b5216fc4ad24e1065e01984950bc6177c116858b032d081e71785611cf5013e009800d009e081c40641e792761db416f81e68f3f462c93792868d7b12f4566467d805e0a247528257057638b433e8e79098e1af44ad8e148d7b0ddc75081e1242919f601782891d4a095c15d8e2d006619f47508377095a13043cf467d805e0a24376879d04ea0a0415d80d706d21af41cc86530f4219f235ec6bd1d0e1e8e20480fe8f43184c3bc479d8d8e1e7206bc2ed027207640b180f101ad1e7e09f8e928f3b28bc1ce479b882e455a3cbc3eb06011e260798781806609240578a3504591af671687811cae0be470a80251c861af45e4878384ae070c2e2478185f238540198e4312f239a43bfc24901311df6019822d0ef70b240cf44d182e21d0c58884d10e9e19b41b147798eea3a7c2f28e428eeb17842ee8e448d7b05940bc81851c850aee143802e832f025424986350d4a0aec35e8196870b0fb41c245518462154411146f78dee08aa275c39909d50b0e161800523451dce15b82bd0c69063e15b818e8e7b0d8439e47718302058a3b7c03305720afc115476b8ed63fd42ee8ff68ed717942f090e08ec712a42f446b38d9a1aca017c13d006600bc564822a817f1d0c8cc80bf0d851d6e922822b04ea0bb213bc41514dd08fe2ab82ed047e09dc115475784ce4c423a0c18d05d91cfe16e9184887710ec1a3473d842224fa399c7330e7a28e43438a448e7b1a143418a3a8e67285c50a868114251cc64aa81310b420e72394c2c314a91c9e39390af0a6a425a393c5310a66428a347c68f090d1c9632d86d70d7e250207dc11d01f50ff61fe863686570cac0b2406985fe1d0c034893a8e3f0b24954471d8a6e0d1a387c6cd19162b3a380c4e90c2a16ec07985a100851bde293822e8c170ce497b41f983f2182a229c05b08a51bce2cc89b8831f08140af818e8de30e942d88b47072102fe34c80be84df0c6c13744ed8b8613b2211c2b708451bbe10592308b4b15042d241ab866206aa374c08d03dd009e19780268dc302344b646d9888a0e622abc08d0aad162e185858a80ab144c02a44798ad61f22054c09101510d062d18340881b0eb4206400988f200243cb4303a4ce0c0a137c21b04dd1b5e2cc859b0cb51b3e3708f408d77010409346958b32166c329461988da196a2bfc74313e9155613382691ee1111e223869489db174407983af09d910962bf8424824f18640934425884a155494146b99f5e099c7be46af86c6125a351c331069e0b8a34ac433068d106e2cd841a8d273e547d184171d99054620f81508d23137c1cb468b812a0a2c05484e300621b22157c68b05120aba19ec743067919a62c884f30b92152a331c531139d0906120824705d918ee0e9928a8c67150c1ed4625883a4b344e7461b80360f9a307c1d10d4118360e884608bfb029c007459385da0dec0c3815289773d3c25d85e51edd12ee7a78e230bce00cc8a18ebb0bfa3dac2c9860d1ed20fb456184bb1ecd183601992191c4517f60198e230bfa48647b445fd9c4600cc8a18ebb07da2b0c7b3813f09be3dd44b4807301963dda2dbc5c30b6d01c600b8071127d16f6297918280c7018433480628b6f10ec51545b38eb62dba163c51d058e1ba22cecfd3074a3f322c9ca0d1ed501e603c836906de1a4437585c90c4a1caa2c5c7011491162604982870b0b0abc1154171924e178c0b891988af70f6c261839c8ac3024c0d345598c6a0abe293914a82e31774157817113c10cd636286c3066a1562293c30523ae04f42934557848a491222fc01b08bd149e56482ec8a37107c1c945198e1e1d0c3b687070a3e0b245f184868a1310b41ef450781e6037a220c4410c6513fe2b7834689fb15cc25544f7849608aa104cb110cb608244d544b9a332249c18a88a68353092c04cc9d30459009604c81a909920094246c7a91ad90fbe2748580804b123404c802507de06a426487a91ba6488c6eb448d926e026400c81a9099212321f7c937003202640d484c907de12363d48dd487df131449b8019002e009404c85e1097106a60128937013217840d483ef002e006424684b99bf636342328dec891b0e1c26284b91bdd0fbe04c8025035217846ba8d730b4e35f20d4c937013200041f781a90f52374a1f7c7a9013224dc00083ef035235b21f7c025013224dc00080190352375c9118dd4804b24dc04c85e1000213e401287a91bb1009627f89370002026427c802502d213dc1f785e10f5212342328dd309fa3784980839f06fe47c2282c113235513fe04c85e5126e000404c84f700321ea427f8dd50d4e06a227cc4c90351009627b80990bca13e427f8025126d13fe49b84f7003202642f0800109fe132427e848d1baa376c97d8dd289ff06a46f044f989ee02642f289370032000435381a902c600940e1848d1baa376c4b4807313be378a012c00102ca058c12b8337043a08c40a9802523660dea27bc937013217846ba83ef000213dc6b784fd034e16a46be81a91ace294c3668d6d095a) (q (ReplayFast.packedGroup 6 0x28c419f83c103c200260048399068101b6199808501ee1a1c5818ac516fa01b444e40f786662b5c5ce8b19114a01b6150806c810b1a1434182ad113e2c145638b7f00db09bc0a0820106361f02020c08b015e057c045867f005a28c437f830300ae020c19f83c10c9a078431c85950dda081417682ef01ee03cc1c480e701a613ac1d5860700da06540a6873300821a044c58a9f110a1aec5464041930a036c4408a89008207e2041c33f078219340f087030dfe022c10282ed1462057c24984d3026e158417e836301be03cc1ff808508fa020c08980b0810b021400e8002810b044c8f7831880af0cfc1e081e10c9a0c3437f83330c721c0c045815f153a2a845528a8314f60a9c18d835b00ae0bf44c6813b0ac2081417682ef01e60ffc54385ed010a464444381fb01062adc50b43ff8c0e0efa02bc15f040a0cfc176808b0dfe0f040f08a7b06b61c0c541831b0a02165405a8a3101ee0e2407380d3131a13ac1d5806d151e221c2ad805686b70e2406f43418712034a016c6e7005a143c07140d381be034c073433b8162045c2a343338ec21d743af8b9c861b116c22c845d150a002444140e58a160392181c30315262a5c3408a9886070c341818b64861b1a143438b7286071a0c5b342fd8b460d040f09178825b04b48a542e785c2452c626833b025b04b48e242b38c06280a144cfe120020ea47aa4273806627a2120c5cd0665065e2548196840f1dcc3a041ab8846054a027c04f02c605f401782810ee22794040861302860a2415d80330bd209041169245059206ac7108e4b1c9a081c13983551c7909ce04086130f3a0be44828e0b144e391a103c0810be2032c71f404f8066013c11682c901b1013e019804f000507fe1398e2883e71454152404f805e057c040861302860a2413a8281057600cc02780a701fa092c122818b05da00440ec81d7073e0ffc17e802f05120aec04086130bd217ac0f981ff1c4e38d41a18e2a83ff392c08884b51ced07ce4a18e331d6a3ac470d8e7f0982146a0d5c67d1d4d050e0198bc9049249345c6822c810307fc3bc8723010239ac72282071cb20aec71786e9005e3ab412b81ab0286260c74a41ab81021de41038e591c8a07fc7358191806613e20a1c4051792092436981ab249902060ff85e51c76016472081430102064471e84bf097a3884725828b15aa35a20c8c5e50eea24bc0ff8e3b0ef2064471085cf1c961c8c02c8e411ad219b459241918bca07fc71d80591c8202042608e4b0dd238e40a1892f0eea00cc6b483a70dc21e7c3758e0b0d8a113412b93111c8d050e25680818e46179402c913f1c8101660ff85e51c761c8c3bc80591c720aec71080811c96050c2658033095a131c24b835b1c79050e0408e4b03fe38ec39187790066124c25684ca810307fc1578e3a80b307fc2f28e3b0eea00cc0408e2100b2392c3b384e3028e0c3202cc7790bca020471085611c7a00cc02c8257056a00cc0ff8e3b045608c4391924b0ef101663bc87230d6617943bc80811c42158471e83a51ad2494425681431c7e07cc72381ff1c761cb41c78409082e196c705914700b216ea0a1c033092e14f4181408182aa07fc2f28e3b0ef21dd401980b50102392c0a18d6906aa38f42d4813f05ea0acc019813f0b960ebc0c883988567136495a8346828709b439187790066050c24940818bca02042c58e3d0b1e1de2040c5e50b1638f40ff8e3b0eea00cc040822b05ce1b1425692510ef102062f280810af2382a040d2f302d217942c58d6902aa07fc71d87750066128c25382b3014e34ec3be8e470386111c2f2865b0cae1afc95680808e4724bc75585e51c9119b6118862381e60ac20c8c39509b2133c2b0834708de004400787730322029c1b0829d0c69100e23484028bb700cc09f45cf85160b52091c90b024513f63918adc8997314c017430d851608e2040c2a5094600cc24b84cb0b2a1b8404080a7045a1c0c0189279067a10ac3369267069e195a040c00f002602040c842b58932176a154c1690f2d0956255816e83ff1ea427e87790bca38e46b487a11c7a17742f185e51c72173c724803303fe04fc2c584ad159e392a0ffc5dd0bc6179410c80331c820ea471080f30f4a0ac40ff82b5065a0954188830d055213a40a386230d810ac601982b08f4b39244f88ad48f4335a41d2914f04ae099471092c715a9192e1e3801c8c470e741cd859f00aa18dc3258a048bb7160c24945cf84ae099c1328e4b05aa388227ec2d70442095c06c8779040e059c72c44b9843a08c48d7924c877303cc5e48179009d0ac605780ab14f213f214ac033019a0ee40094207925e3aac2f58d77040e39ec1d284b91d2a0a5475692512602131c0b487971c5d0a561038e7b24a212e474a82070bd635dc0aa84ad0b9e24bc2f48033092e147c24984a305621b1436082950e5a1b4c16487030dfa3aba158c2b10dd60b14159429580660a541b382b505722e1c0554295852a1bac2ed45cf8066124c0a3823904ae0a2c8a78e6a8973081c73d83a5125e35dc755849b0722188c25684bd1c5e3ab4019800301e62b5412b84b91d124a1c2e744b9806617ac1a581f31d5e3aa425c8927028e0b042e4816e840f1e847568d7702aa1eac1cf82071d2a1e9425684c11c5e0e744978eab1d5a17ac2f48033000603cc3c48ad50b76) (ReplayFast.packedGroup 6 0x137c0a0427f8462040a0f6c4e903da0b54493827f05650cee3658688867300cc268404d89c60132199c4e903da180c493432d897a4c3a187c41504f707340cf83d10dea1922073c27b0735037e06f8a0f01c501760b3808b0c2a13a4073800300ba1684187432982c605940e182571482471c1bb407d80fa0634006432589d227ec529851d0d890c6601984f6852f44fc3568200849b05e42f0879683fb2b542dd8339052e09342ea8914809b1e9c152868b0516251c8cc81fc803f16ec079916f15aa0ce4006832d052e0134055836f003e24c218bc5970b750c3612182ec84f709ec1cc4305812a069a15cc635189a0cbc14e82b70572004a181c4e10899016e27486150e02016c2dd42fd8a7225d2177c347088215f2160c743124e14540fd42bf8a4e08aa156c46909fd05fe176817f05390aae2708093092100fe01f82ab21fe105c87142ab883e107486642a784ce09947d142a18a5a428213dc4cf088509e62cf875084df17ec7d24251891605ba11dc4950a16125a070c04301c1086e24a84f1092d083e1d783468403126c34641fd8b9a49e20fdc6c1114e1b220cac19506be469a073c4e901cd07e61a2853d092905d61ed815f885610ea0a6c1d1039a3baa0a0c095027d04ee289850d054904a601985a8824f3e8c7cd86cd1f41045e00b919681ef1c4479840d385ae0b7484a4063803602141ee842700c500e62df85c30b8216442cc80390029022696b841b2549000600080d280c7018c0448d2b06c20e8a072c5392569034e26f841a813f006c2844057868e0d8c26e8496805b0b74016400987f60022016c5330df9002600480010b0212b45668e4d0bce44fc75b4001886e00041f1801900ae002430d802d1d3a384c2d78e54805b10dc00083e30732160428683db08e2006402b8009005a0f14720817902ca17943638a2a805b10dc02b81bf0bc236d2000c0d30bca034c2f380d30012015c2c085910a92172c21b802d00021784515809f14c50006069800907ce015c2c085910a92172c21b80190002186c1f783990a1a178451583c50d8e0392016c0d300120f9c02b85810b2215242e584370732143400c80010c36194c01686c707de17841e280e581ca0dcc7098e671c5614b472a40e581b60e64286894101ee1b1c072865281ef08bc115833d05821b0a072c2790a221c9206dc22f060a08aa069c05707ce006472040b78bf64062041c2c9235900b600484370cae194c01680b680af015c21b80830732170c004843708ee195c329839d09be02da041c08300021252042c53d0e39020e21b853d0a6e0d1c267839c80db0fdc1f9834680af10dc1cc858109b2122c02a83da808328ac05b87530cae0d8497a40098002002200ac347080e16441ed400180020f9a004c4370c36002402083db0a8214ec1cc85810a1a0d1c23b83ad0cae194c3a586ff002a18dc59384370082186c1ef839907b614ec2a085810a1a0d1c23b86530e96195c00483ad0c6616b42778a0f0e061bfc00a863700ae00640e1851f00da179c0418cf922ee399a041ce6f1cba45cc75a406d886e0f7c1cc83db0a7615042c0850d068e00641d78d6880af076413d918f05da093c12892af0555005600a80ec8083486402040539b0e072c6e1404180a6010400484370b02015c2a7832902dd014e0208009086e0e7426b805307f60eac2ba87050e161d2c18282e3049235a2020c009086e06fc1fd83990b020eac286847100ae04dc020834707ee15dc0fe80ad01e613ba020c5bf11221b5c2cd816f080e19bc3148709057e19ea004c43700820d741b4836700da02bc058836d06120c5c08b800907320eac23887090e920d1a029c399073a139c0294009886e0db430d83db0a820e642c0834708ee0ebc2d686570ca6468c4b281e500120592036c36906ba10dc30d912106ae0e642c080570af611dc1d78657004a0792020c041086e44841ab8581073225ac02b863307b615ec2b384ed0956179c6b440578732448423883ab00aa15bc26c859b080e16e42554041886e02bc058836d06ae04645c3857707b500b634a85808053482c0de820f0cad008e0ba817705d9002e2e885c307f900260168083067e0f040f08389010a00b4004833f0782193431c87030b2a1bfc0af808b04561bb405a820505da0bbc518815501be039c0698029070e0e641d586a50c0e002c3e380b1029a298419d811308aa0f1c011804100da015c54c406d80da1c6c38c855d01b501b6411882b0fc22b6407b8a110eb22a52020c98d131204a4040402386660bbc02082ad04761ed43dd91dd23861f843df8ad9105201b40728023024e09bc4ce8993132a156c38d4127936226b43ac897080470bbc07b812704de0c94011820123f9049e50c8ac10eb22af2072c0e501ee2224137888e81ef163421040e590de09bc436406d827605042d5842110e90106036887b02760102036cddf00da086c55f8a1b15722b6c0938ad080db26bc0118af915de1aec511404190fe222c44a89f9114100b619f83c103c216540458a3102be159c016838901be039c07280d3008213ac20685e70f8d002619f83c103c2022c0af867f001200b41c480418ace0394255402d89160bf4073400982be022c33f802d067e0f0432681e10e06165437f80b5040a0bb41778a3102aa020c020800900d902160af808b0b2a))) (q (ReplayFast.packedGroup 6 0x15ac24b92590a7e128c1a383af072e2644234837f132515ae13484ad019111be4aa8737092d007e00f8ed3011e014c08380e5027e158425684cf09b20d1c1d7839908de003c074855b9ea2030608e80c0803f1ea4029810709ce007c2ad8ed10abb45cc771455b8ab612ec33b8f608ab7156c4b986772051156e36a8fd680a7014c6c385611b2a4af46c04053804a15842ad8d9b1b86378401280532515156e2ae8577004a156a2aec0251b9e12ec3f892068ab7190c94341078b16041a00fc09309c213ac56a92710eaa007a083c5610aba041c75e8ecf1d9a15ac2ba81f50ab63aea2bac55d020e36022b5c55d1d72041e2b5855d0aea07d42c081071e1614d48aa85e51e05041e2f282650442176c30284ad22aa041c06441f58afa07d22c0cef91dee187c77345758aba00946c28d8704ca2ea46cb456b8aba3b4c772861f1dc515762ae856b0aea3e2429a91550bca3e022bac56b0aba15d42c0857d097619dc2fd8fc88b0315742ba856b03ea12ec2bdc5fb1c6d15d62b585750aef19dc6d445758ad615d41c484ba8ad715742b585770af615f42c085af251a43222c0c511208115ee2bb856b0aba07d4727928d1ce115de2bb856b251a37822bbc56b004a370a2b5c52d0aba15ac2ba85770af615f60bc8bc9126e059419b8299148e1ca42ec457ba57a42122bbc1f51cc115d60128dd08ad70b6c01a41f582f207d45e48ccd02c9159e0128d6a8abb15747a885670bf63d8a2b3cf4f07123d8a2aec55d0a223fba2aec11d05ae481c8f1902e8ab70b648af41ab849206ac115455185660d6a018c5e70bca178401845278bc20c42273c03309cd0d6e04a82490da615841ad442f812a0924369835b84560cbc14e836705d10c4601984df06b60b02172c03309be1c4c18882a5085e128c172427b837e102413d41d39eba074c7b1440d812a1e7a0e9c41d03a62902188c0330e26137c24985670819088e13a82810a4e0bb41888222894b190437e43e783220924369924d060e0ba2123c1430321035e2f1809506ea1bdc0a084cf258209d4140879d01ae0da41238a63189a0c2c35284a507cd035e1ba80d6861b48bc186454f812a000c1b0801c86830bb40ec877080630d0426f82a5012a1c4c25181fb006246b42f4434189be0a9404a834102e2179c3b14549845a1544117454785ba19421cdc39b0732133c220453b82ce058c12b81690e1d14c6134852089db09a4985444f8b82113a194c17906510b06160925889cf039427344c382d24c02212c1410ab212b412b852087cf1104329406d801201b2189c457084908263a18208828f2cc418940918066051a03ec09100f90cce04984ec856f17041f341ed866607b20bfc2b702fd0816102873c85cb130c172405b8116016a0a1c5e50285149e8e7875a80b3184c02c45078116141a15ec2bd0ddd11ae23586f2835302340d4431381160c4a289d1551de10e5604a858507620dd40a085df0a260e5228ec5350a2b0b7450441b78f3206b40db82030ee10e5628a83950a3a193c96a451d82c6180432a4515873217fc32945138dce4b2c8f9451185ba00d2245c48b20260c8476c81d30c4a44ea190c0330467450c720416b84ce08741108acf0d66056c11a82330642161c0b585b28917145476c81cb0a263f8c28892291eae122c2748579233114562898fe30a22113422284ad0a2a405c3a183e10cb61e1c7ab45158a263f8c1338acf07d2253480a4513806639048a1879f1db114467f983a5006639048a18acb1db1143e8a18e968a1b450c7314303a12e3dec8438303213914268a18e848a03450c73444f7a2863a1a02dc05b000510c629884f686cb24240488364850710f40df83b50505106e8a18e6680af039402b42838862039c26f836b0a7215c411fc70508361c2a0cdc44d03363e641f090f8808f005c023418d8aae1b84203807103b60bb203bc0f3050608fc0c68077001913fe8a18e6489f3126c347429f8e860a7c26544f7882a0f42206c40d0d210d0626f834089e31d0c30c80ee89df072c33b92291f4513b62718767028e249a275c4e10b75139e2d4813f09b20bba096c12d1899135e36e8b3489a318940cf44cb8e8624ec248c7070ad61caa19dc33b124d0df612b837c80fb03cc141807d047d123e9288e42891719dc80b4443911a110a23ed1731ec1110e244844288bb00648cc86ab0a1e16943b483f909a9110e22182d72316382a22dced500123b7a221c45b0886006c023445b8886116c17c8fde88b70ff422144599fea002480d4455849634ea221c489088510ee0e6843a888f177480844439c7610dc705443ba62249bc0cf4437811a1e7a213c07f068d10861658a5d0f21101e14282e10d350ffe8b98e9a87fb006c8c343fb883e18b21fbc59b25ad0fce8b78ecc87df3c242598f4687cf135c07cc0f901c101b64f3800109b2133c03643dd899e123a1e2c08f06a100e6047845e800304dc4f3854300721c4c04485710e16000438241618386058202bc09300ad0f062638ace875b02440f743ab84ae1bda1d1c1d725310176149805c87131a846928ba8857f0a1c15f918e86db01fc3ee4361812a091408986db05de46aa0cbc24b032d0d6e2498697124d0d5e3a1815b02b2095c0e191990832196a1a2c1cd082a19721a0c2c105490cd619a822e867b02cc1c1834a8567) (q (ReplayFast.packedGroup 6 0x4404185e5012a0b9c083812d880a0c32093c5611ef5020e3538011000e179c2b08083053640cc0d58f68810700442b086a70329014e35380110106014c1ad80b9800e00440a08559095a095c2f3813906ee1ad487f86cd221d014e2b08083000e02e402990591ed24154819905b09da417a029c6a70022001c0fa8053095a04b47cf8fa5024e1ac2029c053073904b6003812c8173020c00380b91ed240cc30f905e8173004400386a703ea02e4256812d1f3e3e943078f7a825b14c46ea40b9873a294c59880b907b9020e00386a7002215840d3802720b20534041819e804f004404a8243080a05042ac91cf0bca0bb4535842302c6080c0a980270259069e00381a71ed2043c3538007053640cc0d5c269000e415482d86cd0d4e004408e8dc70e62266c16386e30dca062400941a78d4e00440cac1f50049043e2f38010818f162c7934051a132031c84f401180220254028810f03174864705410f802210340088051001202541c38375243235a472580c302821bdc03687d7095a095c0cb8e4d06ee1164567902681d310a495c40d78f1e08543a840518022001c0288ed7012a03a408780d71f9e0c149468f5481af025415781410dee402c25684d904ae28b41ca80d720062b3c804410f860a3d54212810f1f9e0c147aa928d201505f604a8007055e050437b8f27095a095c363839501ae1f7a09cd105159e4452087c2e50621041e2738dc680a30044182805081db1e7c7e740518022025400390071dae0144074c375201501467aa84250c763f3a008c007002200240288fe0818f036429d40c584ca2ea2028c5610022014400480071d82001c004858b257a3c9a028c0110012001c02885611ea903060798db280a3001c0288010814f19dc80540518012176c2c584ad0a62402a008c011014e01440608f05218a16bc81d40c180a2029c00880c11e1618ac77340c180a200443a38fee80a3029c0288011070e030422d902b0bf63f5a060c0c11da217bc75c809306ea1572060c60f0181030e90c8e3881833f7404783750cee40ba053c011014e3fbc76987471fd1029e00880c1014e014436a8f5d09c2024c5989227000610d41ec82ab094e1142060c3891dc9029e0538011011e0dd41c492bd1e99029e00880a70c1e023c1ba861f2051029e36a902a80a3001c02840a5895a04fa028d0071fc20b5c5138ed68023023c008854308fe04dc4f3871300a101b62a1847f0b1600cc241813700a3136411f869d00a201b421483da8023023c001801d011e004203fc13d032a0592008c58b034e001c1e28ed700220a6c7e790071fc23d54153846f03d21ce2008c13f004a029c17a84a909b2133c1e280e5068e0ebc03f836d0732004405289f702fa00ec0608631047d03060dc919d06ba0c1c38b40a7800e0f14012813f095a0dac76b836d01d2156c0538167015b070c67c40a784ae3d5408e80c28147091c1ad401f812a090c12485e505ce08ac0d5831f0846482c4334007803e02541f78007003e0254051830507e2029c0608197015a0924369842f0bc208ac16482e10aae095c14e81ab0ede03b405780ab0946043c220865b0e5a03146ca8d930d66363a062d18b0976047408440c18566007a056c01f0146029c18280071b5a360c6cc928d1b7d029e003801f060a0fc404a83c702821bdc1cd84cf09b20a0413a846b06c204e417640a3803e028c05382490db60acc00f86d3012a0924115832f059217942b085e706b60a7406a92d70ede147c055810f0215029e0518007003e360c04a8375014e209428f89cf1b75029e6d68d991b7618ec6df40a3800e0092007c53509e9001e00f809506ea028c003835b0da60f9c19786f6800f007c0518a8b09d602540078007027e133c26c82ef256a129c2b680ad01d2029c25d8eb90b5e3d8a053c01f012a04fc2568375014e3b440628ee2814f025409f84ad0181001e007801f151613ac04a8375027e133c26c800710064ad40838346800f007c04a813f09b212b400780a3078e2a2c275837524f2152c2b4856d036202b41cc80e9000e00ec0d080a7018212ec0e98f60814f3b448b88ede801f007c54584eb012a0f1c0a086f7099e13641408275001e153c1a0400f803e025437b82750502050426c84cf0146065c54584eb06ea029c40192b5068e0ebc1db807f073217a400782ad036e029401d40a7803e025437b8281028213641e38a7524f215a42b686db036202b41228399000e1dc4333803a8147007c54584eb012a0dd42ab80e5018e062c26784d9068e0ebc15c8249003e2a2c275809506ea155c07280c7031613642678347075e0ae403f800f014e028c401418b812a0dd415284a30d5e041e1d7807f0bfa0ae2051c53f003e155c07280c709ce2a2c275809506ea0f1c09f84cf06c60ebc03f82b90732003c00880a313ee00ec10591bd0579031e04a81410dee473c26784d904ea1dc40c083470316031a029cb31089e294a00fc58b072e014c00f856103ea178408384e708d215ae75e8f091e0a18f4773446988d23e0c20e85e516d63e02234c46903964a2c85b90c3038e179485e446984ba40ea1f7c64b00050e5e029801f0ac207d414d810709ce0e5c1f78ecd22e612ea1f7c2d7240e0fbc77b4397811e11bc1cb840b09750e5e27382d7072e289c8c5907e872f0474072808f04d2) (ReplayFast.packedGroup 6 0x450c725401f8002001c04a9143003e028a009c001000e025400991430146000400380950026450c00f406d96d63f52009c013000e02540008063a28635a2009c013000e025400091431c4218f405c8e468027001c04a80012286004c71c80950002450c3eb40138002004c00380950063450c02c4013800e065c2f440078002004c01880a5000e10f46f04007814a00c4036801300c64284003903f1bc2430c13d90c880db00c4052801300da3782052c031014a031c06880130062031c13680e7000237741da815b025639b2073c63d018f00c400380130bc23f2a036c001082600cc141403180da00c40008033228638d2018c979006101b68b98031800e01b400392bd0975009e3c782790739004e000847f070e004c31c80090062009c1818f8701ce3e2423f863900020e1c0048303088a031a073c6391ea217940398f80804f00c4009800900021114003802701ce428406390c881cf001c0098001088a00240188027017240cc82080c785ba14d43284027800200cc063802701a3000405cc44504da048a013c001089a12b436c839f088a40dc01392b32079009e01982fd004e370a018c013006202e406880010012111423f838722e6066c7e482db0a6a1a8495f86fc81a325e405cc0b90002004c22684ad0db20e7c222800701a102e60038013006200242f180b9000211fc1c3897922e6066c7e4878b1f7d02e600084bb257a02e2018c013000e00c4073897922e6139c6d440e78002113425686d9073e1114068c0d11eea3db49598f7281a34af403640b99cbe1cec6e74031802600cc000844d09b2133c36c84450bce0bf41a384770cae070c018922908f900c6009800700660bf401385e3001218e416b80311eea3da40398f6e8063481c6e740138062004c052c00106923892009c0310172001c81d90c304da42cc14d8ddd01a2430436680a505d6431416e8aaf058e1b8c37282c500250296052909d1fd201cc2f290b881a3179c7f440b9806202e431e8001011e031e8a18e708173001c0188001011e450c7274031800e00c405c8f7122e63f0a05cc031000e02e42598f748173001c3ab84ba8063001c01880b912f241fa05cc555229d00c6003803105ae0884321808f01ca009a052c001003610e42a183e280634af401885ef210a417416d86a10a6a12941e8406d800200cc8a18e5e800f001c0da8024800f000430b87a9000e00047f48ddd02f215f45e48165063e077414c40638762000421c883b01d206fc26c8062804f04fc26c84cf0002083c07340078062001c01387a91ef63e1c28e8f8880a714d437e403185f20002013c001000e009c01887a92142432429a805313be0f440e1840917ae059c1ce839914d2133c3c640538afa39c2018c02700620ca40124031800e009c95e80250afa39ca013c08f004e1ea47f64027a57a0004008d1431c75001e000808f01ca450c09f80e7099e13641a383af091900060038001012a0024008806d06ea486405140018ac2162c0138031000e00242b580270062001c00480011de625e47644001804e00c400082db00a63b348af8eba80a70b6c90385ef1ded000601380310002225a018c0270b1600440fa87a91b0d009e00380090062009c000856100a63d947c1862b1f11014e2b080070012102c7bb87471ee100c60008027000e002401885611f061d1c7c440318002009c00380090ac20b5c51383891f89009e2c5808f0002009c01880070012014c861903f0c564322029c0070a5a215a018c08f023a014c0038001004e00c490c928d1c9d00c605a829b05d609a405280310be60b44098812f15522acc2e0835f0d5249c43738aae814b001c00c82d7131e04c439b843507c5014e05a800724320004013829b12aa0474018c2eb0be648144c74027802202d40fa80070fda02d401985db0252009c003921900624ad41a38429073211c41ed40318a6e0942013c7292345000608780070012004423f80330bca0002003c0110bc2001c013803100a6004405c80a51e4d02e61598052814b0d6c029802702fa02e2018c007004e004401885e11e3d00c600380270022014c0188f270ac23b040638eeb04da02542f38f25014a2b3a063c007004e004402980311e4e17840a085591e3e12b412b8acf032e3c92029c027000e031c013800700a615847604053800e009c95e8efc804f009c2f08010804f001c09380d1004e11fc02985611f4a072c350836506e9014e0688053004e05540088007222e072c350835b2141049e013815501a200442a88007004e014c2c582a081a3014c06881270022001c0188194824f001c02980270b16102c85040d1804e004406880950efd034605a8053004e004400380d10a4e13bc85040d1800e009c02980110bca4a1c12b82652142427484c81cb2136137c364872d0b8d020e068804280a7009c206800700a6049c33b802680a74a34013c00700a605340138011027200442c5800700a6020c0cac5611f45020e05a8082804f009c0298011000e149c2f2856120ba00cc231812d0105009e02980270022001c2c59111032a069e0e8819f05921b4a0cac0070b16445c30790a0804f014c0038027029b162c82e40278ac205341578026829b001c00885610bb6137c041c1f51bed014e00886a701060c14029842f002204e62ac810785020f9a029c00700a6))))) (q (q (q (ReplayFast.packedGroup 6 0x524803402d805a27aa0e9c51d1cf900b6944802c838f488c80641bf83022b3425f83891ea106e65748f5483032ea47ef40c7818e3f8a07fc0491fe502960528fe0801b060400640878a6a0b7439780ff033e102431f81c307322e540438162836f13045b141b1a01a066e3328f6283170b6c2818220819312fc064417d87d2405a0a6cf551ec219847ad407f850e01fc8ca414983de499c806900b12a214520a0c09302990036006872905d904fe25090028273147c0a4410592a22732074c5df2011039e149856302090126019804901ce3b7c0749007082e4ba480d8b6b0bba4082073c04925b1036e9748fe4809703fc7f740498096496c024404b8096036c7aa8e3f22863b5c20f869e81b7012493380db06a2279c70584ad0a35036e933818b03a2277c90c8e4c80fb200c50387a680970e1c0258db31c7e450c76b8a2705920b5c16e8fe1201a01f48c7812280970124933817d1516036c90c804b1c161d1c72640db9ad2360c1a887471b81012e073804b050e141a021c0f309c605342dd853d0085012e221854301d63b4406a92c9144d01260249013098a01240749006809304e402580491eae036c0a0813f1fa20c3c80c806919ea0fb422341419eae3f8c0a085ef1fa105067f180db082a4ba480782d71255036e80080a9a4323902024c04b009224340548f548093105492992e900920d62054d2191c41012e054804b01b6400420a8cf506fe0e3a06dc4431fa1012e054819b02720a1c1d690170096400428e9019045e036c8e782c903020502025c19b0152499c025419b81523f8c3d484b31fa102a621880a8832b0df408640a9827206540cd81b11f9e07340db877b015106de0d88fcf201612f489f8455201106c614383ad0da2402c0d5c5a72005066e09c819503360a2c054916f24ce047a0cdc195027248640cd84431c71066e90c82870da2392c2d38e42832b05f47f082d70f5244ec7e7417da43238ec90c92670daa382a09ccdbb027210545b592e9107904e60be8db31b6a499c6cc81391b0505f66d992671b6a06540be84431b5906566d786d51b0505f614383ad1b7e12f489f83191b79058616482ce829b138c24b414182c2067a09fc27703de405a09cc41f14ad046e4a883d08097404c76c841f03a20e4c0258af3095a046c2588f568247048c7f884431f9904be8a18e3c8257147c551412382463f84801812b20020e948ef900b24a2154c2568f5502060a2c11886c50d960804125900882573f3c04a8e3f22861e7c76b4123825e048c7e9812b0b3a154c7a791df07223f6c256810305161b14118824b0d9608047ec412380661e7c001801b024504c616e902e825704ac097c4431f9504ae09584431fa504ae2218fd10b3a02541c786f108120f941ef80191c7104a60428127894607e2091c0191c1504562d79018821f00cc21d40fb84ae0c62074d2191c8d039e04a84e30d16125a068d2e91fa5031e00087a91fa20004205897922e633e476c8f57202e07341f09012817309949438ba91e69029629791cc80bb17e48bb4051893a179c41340138172004c01980d10172004c02e9033014a3f840e5805100b6179c7bd909f227e12b407d839c80bb004c05c803309fe02e40098fe100a205e40b282571792070c02e8f7b0b8a3bf2028c0130172428402890330172004c0528033018e034627f8efc818f3f846638cc92316072c943926d02b207dc11b85e7052e427a028c0b9002602948508001036a42647f081790bce059484f82570936121c02886b30a3e1c7c39340b98026029405c80c701a20ea416b915f01ce03a42f0915f0c7219fc89f819f044212b40e58257073a0b5427240e980b6402a073ce290e76462c76040c7802602941d480c705ae457c89d805b2221034601980d10bce3a3416b918b22863c92068ce3f05ae462c8a18ed6818f12cc7cf40b980261ea47e780a50026179c82d803300060ea47b4913f095a016c0fe40a58002004c0529053212e00cc00082d72316142478e40a5802600043bb40698916403a009d22300660004034841b002501a6911801300d2206405280010066450c05c80c707c20b5c5218e2a818f0004019914307fd02e60008e54814b004c03480010066450c40c8e55000212cc2874069802600041904013a44601a400980011dfe17942f08001214a429c1f680a5074e02e481a81c721520bfc17785cb0396277c8578c0d0f2102e60008bc902f201740e181651efa095c2e240a58002429c1f685e1214a42b40529035038e01cc3939154814b178400090a5215a05e42f381652156095c1e691c7159d01a69118013014a031c2f283a701720bfc17785cb0bc200040688eed1e5a4554034895c81a3102c06840698002179c3c881ed00d210241648b6b044209947d440d1874e0bfc17780010066178483183ed1caa04541e7851f0bf21db449d8571061602c48d880be8173000405c8eed09663cba063c013014a00042f382d70442087c336801e8173000416b85d3033d029640c80128147000431140138026028c9118001215e3bfc39389cf21520f4420485468147004c3d4922300023f4476c9019018a3d5c33b805b202d007e29186b91ed5004e9118001002606fc2ee84090b69004e0008fe3201e122c3d48fd080031584000400787da3962000c58b003e004c00380950002) (ReplayFast.packedGroup 6 0x1fe01a80a901ae01fc22181ed014e3f8203fcfdb1faa0fa47e7818300fd035e01a80d70396034407ac9df1fdd039e5b58fe681af02a401a8fdd1f963f6c7ea82d925f6481c71c8fcf1e9e02d60499218815302a42ee80b5088600040f680a7024502d67e992e924a2102420b84ad00de3f3a054c5dd0152000409180b501a3072c33b86a1205d02d6000859d1f9e0e3c2048a5d1c7102a62ee841700020f44565859d03964b348c5407f86a238e201ac095006a177403f80ed0f3e030a03fc417009710340364035843200040918417081a034200ac01501f6005402580a9032e3b6200ac0a9009600d400a82bb01bd005602580a9002a039c03f80351fe6002408f901912a21cfa00ac03501ce000405a804b01ea3fe40e8811d03723fc406b8015032e17747fd82511fe9035e000804b15163fe47fe8fff01ae085207ac001016a03d47f8821b1ffe0b7408240f580020254288810d1ffd00d602480a90096086401a895901ea3d5c14682870242059c0e1819f059208a4564824505d903d62c492b1024a3d5201ac0e7009600d407a41258262009201ac035004a156412b8125026302540c2412592b6402a082c9df230a070c28f8246806b0254024811d004a156412b8a37029a40bc098803481eb039c0549017098e0e4429083a504ae36d4368900e81bf3d5c0008f528153012c37480a91dc603d475c80df08fe01fc77180f51d72130431c845b16c63b5a07dc16d1c1503d601982bf0095037e2608553227e3b6c2ef8ee0815311fc03f804b0152037c15d8f610796402c0d8802481bf3ff4004900b05763d840178257180a1482054c47f024a012c054890d05760bec7aa40db8f3606aa054c47f024a02a403f810512a2037c06d8f5281bf00cc025828d050e059c09e81c301be03d4176824501f5041609281050153012c03f8033029a0aec0548d98824b04940b0819b036a012c25e8acd1ec60a1c92886d1203d06d66b485f71b31066e486816180fe002444c4125809601fc08fc033021b053401240fb8ef608a206dd1cd1ea902a6019820e80ff012403f8ed51db204340cd407f8092036c03f8ff31ffa3fe4025808d000604947a98287023e463a03fc0db009601fc809808d02c23d5c054825d200101fe06d81b7205206d4025807f01f63d720dbc0db009605840db826d0496041404691cf0aae1bdc3c18770841f13041d58520836f036c0d8804a82c30234143820e824b12d451381611ff5036e025812501b6404c800825d05763d5a06dc04b0576049402580db1eba40a40db900681b700cc13683ab01b509b6331900a81b7036c12540fb898212d429080fb204d0496025808d02490946024808d1ffa067c16482dd0a923ffa125c6631ea9091e00087a70dae01f211bc04f1af1005604a80010a8604dc1a889e700fa083428585bf0b86005210dc589012a00042a1813706a2279c03e820d0a1616fc2e187490e9e005210ac2dd03a21cbc4c089b3019e4682107c5632329080e78b81fd893629f2086c04b06f2382a064c11d019101160cf8045021907d6019814da39e1bdc13a814c8373107457941b18066061690c804e81cf1ba4025407f809601fc8ca82870eca033c178850681b71304290404b83721ea476980e703623f8420b80251c76012c047841701ca036c2ee8185076e3f9c14a834707d21abc26d8fec81cf1ea40d88fe11fc600cc76981b9004a1e6c7f683cb01ce3d420d8c7a9036106fe3a181bf092907be16b810b1222087a0f6c08f256107a67c385a71efd071e047925a837f1db42b892d6825304a410d419585b614cc5668195044106e63d48fdf0362004c6d741b18066486471d419ba4463b5a0c0c0130049049690c8d6881ff009c04780fe814b0b7405240ff8f520042052c535014900b60169266804f0c8401382f901fe488c01340ff806601c68a18e3e804f01c407f8181024a009c2ee8b4913fe095c8e085e3050207840a4872d202e403c3599014830303fc0388125004e00cc9338b49200205f480840ff824a03fa0a6c5570681052632a84fd01e104960388027024a02341fe81ef1ffa3fc41f48ff70bc63fec15d9221227d0496024802700e227fc14082bb03c218245a491c1024a178c0a4814d0aae0d046df414d897e095c024855701e2195439686b682933d841a18f5e824b01240c1926713fe0a0415d8b49238207840a680490aae03c41e9865680e300cc03887a91fc5021e88f9253224501c60f481e100e21ea40138fdf0bc63fac1a18fed166603bc7a8866b129d01c63d49267004e01c47f081e11fce021c3a18b6d0cb5021e7f386611fd901c63d492671fc214348a184311cd9009e0198026805b07844ff843f14b626fc3054027805a499c0928071081e40640639013200207bc0138087202d01c601680ff03c227fc8e0881b04ae0524143828100e239020a4d01905ba08847f140a58f461942016c02d244600b420792670292071c1c480a4805b499c0c081ef036207844ff8287005901c600b8071040a0bb41228504805b25440cd81b9005a3fc20dcd14303720cb4725419ba01a066c7ff41b1830207bc0f6418183d227fc12b81b103023ffa0d8d26703d227fc12b81b103ea2ccc0df41f597521af47f641b1a01a06c45b18b33100d07b60248ffd1ff23ffc299851483d301243d48fde8293)) (q (ReplayFast.packedGroup 6 0x105474740ed9d0e3a8463d8ea481a3178401b80ed00660584068811502ba099c08dc2d71c3a289c75940ed8bc200dc092813125d20e9492886cf02ae12b40ae825704ca099c6ca8ad50d2500de08d803702de0d2473b80ed1cfd05be0b78349006d05be01b888d0bc2046c73a81219cf239ec0b78e7c823700dc2f0812106ae060c08f811b253a057412b80bf0d56466426680af062a14ac25541218692223404084b31d163a8475883ed0b62126c74b40378242178410c815502e2066c3a1818502da0064165838b084203bc01b92008337048420584b31e2906162058e1082e317840aa81710e8605341a784cb05920cc40f2836f14a227d20b8c1210bc2102c7888f131e1a3c540b7c3ed039a4a5a01bc8f1006d05b61a786a3099505363a184f10cb60f5c225859903f504862f0821902421d0c1ab81690236057412b80bf13ea054c1af85d7053d04862f08121006605340b0c01908160584974840907be0f8c1f2851f0b6212640f7416189663ce20a6c5e1024a04c492892e9074a12b4367815702ba095c364872d0b8e3c8c0a68f2e82af07340828f23029b3d1409ec49b070904c607f8f1e824b11ec94381cb231649b40b4825704ca0b240d08153238a1cb40a5812524a211942568f9f15aa37ca092c03f21fe2dac89241218bc2047c068811519f1047e3a1835702d2046c0ae8257017e27d40a9836f06ce06f208dc1690386055c07784f1043a24b4915411582ae4a1c9888e1881a33124068410d89221c32043c757010d04160e6878481ff3cdc1a28f3881f737741fd8dda81ef16fc2a0874525ad03d67958f31184e05aa073c6d709e5038e7c184bf211d036e07b8f2c81a311ec70c40c9a11a3c4c2fd90ee813b08ac04e822c818f42ac0079096803f086400f4077811601da061cb49043501f6000807c8183005476840bb8002083205bc08d12a502c60138fd0814f03fc00a407f878e004a025c5e10029009e0138014806b00d40258ed900023b5403f85df1db60b7c928407f806a03ea025c0350096005476884431dae178c89e8edc809700d477080151da2110c3fa8ed6806b00d4025807f1fe600547e880a70886031c80080690bba40442ab83ed0176404c1f49017080e1b8417687430ce64872053c03500fe406403f8035002a16bc7e8407f80fe00540538fcf0066030a053c07f002a012c9118fcc80ff012c03f843708163f7a03fd2230886072c21b80f4809700d400a804b00fe3f440828fd1016e06a47f1407f802a01fc02580a7082e2dac2f18fd4814f005403f804b1f9e19fc112855301ce3d3a03fc2fb0096110c0648443014e01fc221804b039601243a180b109ae400a058c07f0066110c024801525d2154c2048f550412030203fc04b070e005403f80d1012101fe0258387006a005403f80918bbe048a03fc0910092178c06d82cb0bbe01fc0588381095a15e436240b180661a5c34c86df0a9a02c2060d251095a030407140c983523f82025c035002a012c0648fd1020b110c80084170b6a110c80080df8bba01a2064c04b002a037c06487f51fb103267ec849b00923f3c18e8e391fb6039c22e8f4f04ae0322076c49b0151039e2fb8e3881bf0bec221803301be1e7c7f040df8096110c804849b01be0c7480540df8886402424d80490153121428c84ad0675012e01a8015009602a400a80df1fba3f6424d8e3909120d2c7e740df809600d4048804b0912036e2fd8e4c815302dc7e840918bf6403420b811a80ff1d342db404b870e00d400a804b0d4e01fc04883c7024602a47e58c7518e23fac7f781cb02b2067c93682cd05a607dc1a69287054609c2054c5dd030602a43cf8fdd1faa0d343888f4f04fe4bfa054c79f1fb102460488fef1fc214bc8bb8fea81230bec01980ec80ff04547e8404b806a005403f804b012202a425e913f0d7a40b2048c387078e048c2f580490c723f4464190152032405c8088e410e224a1c93680190122097c13581a3034a1024208919107be0f9430e404b802a0e1c03f83c7009502a601992191c9502465378959243101fe01a80a900fe02441a180de8123036c80084170bba4ba404840dfa0024bec80840db8bba036a054d017201616f4817407f80fe4022048c79b201d01fe3cd901480db128c0b7404b8bba048a01ac001002a00d40248ff91f9a074402480011ff2000422184d11fe100d6000847f002a01fc01a8fcd0066012c7ef8db112f24a1c06f825709c603cc071404b800200d400a80911fee3f3403684431fe20fb403f8033032e012c1e7406d800200d47ff8001006a00547e681cb0d423f7c04a80a8806b0054048807f006a060c06b806d01ce072c0f680f599f23f82073d2b11f9d035e2a18137037e1a743b6406d802a00d4206807f01220864000806d1f9e048c2a185df03cd01b604892fb1fa9012e28f81be806b005401a804b039633e407a404b80963f3c0c180c2806b005401a404b8122105c025806d0396035c3508b6b2049035e20b80e68097105c025809180fe000423f803301223f340548fff02e20ce4271840901be072c57940a983961a843cf8fde812301fc019809102e2106419c409180fe177401980010152072c0f681230d4214b40ae8f6304ae138c3b38091047102a67e992e9256238e42048a5d1f9d01fe000807f1f9a3ff433b840d1fbd) (q (ReplayFast.packedGroup 6 0x3c1a01fc033000a499c00183a9007e486402dc57b1c1100fe0198005007e499c00185f701e6016c89f84ad01c216fc2e0825480b700cc02d81951e95016e2fd8eb6807f001401f8033243235b201fc00500664864001803324ce35fc2fd8d6480770da41b3824f035e24a2002c5e70006055401f80330bc2016c124822b045a0cbc174836906ce06bc08989fd02a602dc28b8193095600142b7803a80b7000c01f85e500b6022c01980a10166031c85340b385b22ea4350826104b2071429a810b11fe1bea050d0af05ae462c8a18f348117425c87d82d9044217ec1328f1d253a3e6202dc08b0bca000c02d852f13d645542048605033e44ec37e9177038647fc131405b8fea016a045c003007e022c88a909f0bf62ea47928265253a0eca045c003007e00cc24d8a7d2146450c2058f2880b744f4898403f8006178401f80830102016c0658e9c80b702cc75b8ea709360e141d286211d0500fe0018e851d1a07f4748400382aa000c047803f0a860d444f3808b00b5022696b859b0111022e27d80e5011e092407587810bca4b5c31a876f0141016e001808f007e279c256854309f6117c1a880e5000217842f2805b1c22072c936918b02b2068416481690e164b4c0a9405ba4a239a42058e14807f000c01f801f849218d412b801f0da500fe02d85e10bce179400180e5011e00040aa803f2122421c845908d22aa2dac28f849725ae12b4396850d15fa28cc0869092807f000c02d808f01c6450c001808f00b6038c2f080010bca03dc01f85e702aa102c789808b22e63c540868f18807f00042f285e10bce1dac1f68b6b079e147c8a18f11007e19dc0df90e681ef023c000840b22863c32071c5e50bc2179c05f80e3010600043768bf1024239fc1e786390a3e05ac0df8e8081c7000473c40bf800239d202dc5e10bca000c047805b017e4ac406880e30de20fb48a18f0281a3020c3788e68817f016c2f085e70bca000c05f80d1011e4ac437892e924a20fb425680f70582450c8b98f4281ef450c36740d183da023c07b914300020554086917301a103de047914301fd02fe02d85e10006023c04180bf0de217942f086390bce047c04080731d4902fe04786f124b63a8202dc5e10bce000c047800100b6427c84c92e924a212b47329143146602fc16090a080b717842f385e50006023c00080f701f6102c02d91430c721bb40aa8f25184604340b58f26821b05b40a640fb8bc23a1c31c85e70bca1bb408f8bf51d1a05ac74740f7811e03dc20584b322863c8a07bc4b31d1503d628f814081db1d2c08640e38a023c0205fd09906aa3dec1d280011baa01fe261879680b713dc78f403787da1bc200fc2c9003d000e02d8003006e00cc03f92191ccd022e32f81cd22e244ec624864503420b240b4872d238a054a03fc0370006425c01985e5214e375c009908925f6399c8a18efe806f016c01b80030bca01fa043c0131ba901fe019807f24ce004c6ea913d1bb501fe019807f039649b48c585e702b20684164816902a608c427c8e6f010e377a03fcd87010e383a01bc03700b746b41648033049208ac12b801e808f4bb40a94037898a17940198003006e178493390872132154c7bd929d1cc900de00185e70bc2011c02d8efb126a00da02dc1cb24da4a1c8c5815903420bcc0fb825706360b240b482a302a608c48e2805b017e01fc0459091164a424a045d251126a169c0f484ad15aa378203fccd719a642d43e683c30401016e39681cb1496016c03f908d0b8e423a03fd251029603ec25685bb01c5016e845814b2165011e8438efd2132494449a9287095a3dec2fa8dd4806f3af42fb8e0e803f06740d081988007086401b801f00fe000c01980472286102c6c64047806e000c00f821900fe35ca00fc0370432016c0198087006e000c02d80470066450c0aa8ded001200648b7801f020a0572023c05b006e08640198047010f48640094047806e000c02d8033228617846f680471b1a14b46d0405b8006016c019808724ce45cc87c40879c2619dc74d405b800600cc02d92671d09016e01b80031ae63a14709805b250e0024132808681070fb40404003806e488c01b8083000600cc90c83a90012021e2598e30810700dc001821900260ea46cf4003806e086404580030106006400985e1010e45cc6fb4087811618542748325028e0a4422940838bc200dc04580ed24ce0024041805b056e021c11892fd0235020e0459267008e020a076c219002635c2043c0f3011602bc055857312f5020e6be86771ac9011e2f2808b24ce13a42f380f7064a020c0a340378bca00da01ed2110afd00de2f3803d006e011c8b990de808f45cc0198e8121da44f490c90d4807b03b444680ed007a178401b80870c7203d48b980471d3503d641a80f525d20e9492884af022a0494897917709360f242d84125870a12048aa41159a2a345c889849b22ee0c4c2d840f5a24e44ac4af910281db00dc07680f522e605547999287003e17dc74d40f5921a20d407a801908160fca07ac40b1c3903b62f08037010e18e437680ed022a19dc07a41159e6643e497d911e81db243441a80d125d20e949288693095a03b45658f43027a3d22076cf271bee17d494340d19e7a449c97d9102810f178401b80d1111a03b48b990f9010e448a076c033228603b4974896f1d66) (ReplayFast.packedGroup 6 0x542f08097001a00f400281c71e71001600a80010bd64ba49288415004a00140bc8796807b008c04b801500023c9c0258d8b1e3e05e43cb83a502223b02010c243080a473c12481910b26050a006c00d012e00542f080231e3e179479b86390002385401e80731e79003604b8183002a179401186f1004a05e449b922f012a059400e812d04ae0e3410e8231249a06bc010800c8047025c00080a50046030c019835113ce12b470892510f523c02011c023000200cc1a88e108047150c04b80150046023c09b89e7047e15c42f385e50111031601985e70bca01ea011c543002a179415785e70306279c3ff80e502ce059496b80cf067e008a04bc08f016e025c77583511c1902e62ee8ef0812f02dc04b80c51ddd025e1e380b70172000477480c725d202dc00084090672025a063c0b700023ba401b8ef0817302e4062c0b70bc2030205cc001016e3ba477b8eef01723bd403bc3a5260201dc1548d84817302dc2f380c0816f000c01a402d805a0052059c0a70b12009a057d05520ba169c82140a58072012a04ac1df17ae118a01ec0150bc2179c0a681d9012a00540bb803c812b178440485e70a8a1d0c2bf837b02a60d4c8e240938126134c07c40918006110a046c5e7037d01ee2a18001092e04dc28584f30b7e0fda03bcef702223aea038c489002501a604781f9024e129c1a3808502e5004600180690066004401a406980e2000c0344071800600d403880332286000c0878e4680e301c40018035006200cc8a180031c7e000c01a9241089901c60188001000600d404682328063000c0188fdf00e23fcc03480030ce101c600180311fbe0254036c12f006900c60018443000600c401a8fe100da005c26291971fc501b60018e3b0063000c018806987fa00d2018c0690bc601a4001803502aa00c403b8069006201b4262800301bd01b601880030092131405290188063000c04a8031006901a6001815500d2065c048800300e2000c01a85251b6a0c6412b807b1c8101a6001803502aa01b40348077a002048c804834d1eaa02bc03b8db2815f000c804849b14fa4032034c00300d201c6262901080d3000c02480350a4a36d4038806900ee39040c6817c80e325448aa406d8006012401a809500e2025401a806d22863912036c095006a0fb4065808b228601b2045c03522863932036c557003e00d46b481bb00860fa472581e70dc217a41b182ed040e01b2035c01900d501ee0ad816902ba49940e1839f12c101b60ed867500f6085a01fc23d063e08aa01dc2e1050a08ba00fc2e101d9001676484c71e8d000e002801f007e00140478001000600ec03691431df6000405c406d807e00140008e63007717842f285e7007e00ec002808f000601b48a1808b015e4ac42d790a2815f3bf478180371e01022e04791430bee022c0578f0b183630647818f011d7a0b7431592e924a21bc455184b7062502be00c85f724da068403a805b0b5e43249468f8880eb00641fa879480db00fc2f08005011e03440598e64808703f4036403f8076001404780010006010c2f285e1015e450c03a80c9007e0fb41e7851f256a125c24a849909460e141cf80b70e423e5c2fd8ebe816f1374213924280eb023c8a18075016e07b44bc8ec5006e3b1a05bc0b704ca2ea49438f28816f09bc7604075811e450c00080990f2e05a423d80751e863c9c3c58f4c815f000c0218005000202bc05f808301963a0a057c0030086179405785f3148638a471b81ff019502be00180430bc200ec002808f000203cc04c879702d2053c0ad80af04ce12640408e8f1d4a0fb42d8406d811e1724036409982821d9c271831724f1010e002808f24ce010c2fb897900320b5c8af918b22763b34764806b8596016e04781288087000c00282eb0076023c93381550086026402d40438bc2023c933800101e61e5c021814f031225ac1ae806b15aa141c26e8134813317cc521403b800a02dc2f380010076023c00185e50bc2374c6ed8ddf1bc6366c6ec835524a21bc46f084ad070604e424b403b8132001404780010076450c6b7403b800a023c2f285e1016e000c2f38001077e0554062803b01ba0bac4bc8dab1b46369c6d282d7074a0f52062cd67018a35fa05bc099243e4a740018d711afe1e2c0404099800602646c385af1bc50266002808f0006031c05b8001013202e2063c00305d6001400085e1077e17942f3808f02aa359401d80dd000236243178d971b26364416b83d4816f00140478003243202da05cc0d3231502de2d78d7e81334ac42fd8df8807f435c2fd8f0c800b001401f808d016e499c00480990492000c05c81692282054c11683070c4d02e60828158816f00fc04685e70132178400292670492000c11691410bca0b2412b918b1e563c3c79a83a52622057406d838f1e5e070c94486f88133001401f808d016e499c00482490006026490c8e190c56387a05bc03f000a0ff401f8005016e178405080b9011a179c12480030132080c78d40b9811a092400185e701320e8424d834d14fa3b3a05bc03f011a001490c808d049202646b240a18bee1e2201fc005111a00fc0508003215e16bc77f40a1800a223401f8003014202e476185fb1f61028601f8005000617dc0508e12807f179c0198005007e486401980b3a4ce383c00180a18be6462a045d0c70b5e)))) (q (q (ReplayFast.packedGroup 6 0x2961a480a4821305e45e48165063e3332081c2191032029a07bc5e1014d03162f280a6817b1ea4003408d83ae07741764007826e25e4003808d0153223401a408d811a02a400380bd05b2396c513888d004502f61e3813d00461b5472d408d8bca001c0548137011a031408082d901ee179c2f080450442395c233925125d2047c11a84ad096e02f422b881503162e4c08440f7815204dc5d482691cbd02a62448006811b001c2448134800f001c07b8135000e000407b8fcd0bca001c07b800120923f3401d8137043202a482880e507da0d24011811b0daa047482583cf0a3e4a84081808d209e0a6c27982690b8610044c940f781ee04da036c3490069001e09b8979000d014e0928034800f052c31c806d026e001c022803b03da0b5c407819f0442087c6368c6b03e20c8c0ea825b1265001e0a5806d007604dc2f285e103da008c003834905ae203c110821f240e068412b82311cbe054c0c489f50afe1cb40298100800f372c003811e829700ec0e381ed00460d2472d414787da047a062c0d7018904f601d8039020104de09e81371032009209ec0fb026f00d41a48e20826b0004728406d8bce01b401a405180020142036c00100da49c42ef84ad0692123a099c0010cd202ea098c5cd026504be1a48076825b000403b8efa8253000415841278492030c0c84125869238e204ec7f50075001e1a48006810b0fac04284d5254100ce019809c824700cc0df408d80660232036c03300d901ee019807a811700cc045403f806600fa090c0330329035e01980d6823f00cc37840638066018a08dc03308dd04560198222822700cc19a40eb806603aa087c0330ac9043601989fc819b00cc066410b806615a2083c0330485041601991ce815700cc0554103806608ea080ce6101ff3f7402e800120a203fc01d83490046105c5b585e520f50176835805d1fb903fe01992191cc1017602e80fd8bce011202ec0331cc2486423f805c81271704049401f86ba007a07dc003097503e68b9801081ef25e400840f3800600ea076c0331645012e01991430095038e2f38197004d037e000879681bb009c7e640b582be0f8a058c5e1004d01be92892e9095a102420a806f007502be00180488153003c39a40a38bca3f32047ca670202200a03fc0b100c300047e6405ba1a6433486a8b25219501460089030809b28740304045809a419c2628044809b01347b98051006600048268e5d016a450c01d92fb00450136000904d1fb2178483883a500a200cc026907d1cba450c01192fb00760b2c00c805b02224202026cfd9009a011601d8033008901366e6804d011e01fc1f281b31cb901fe03f8cf52099023e03f904d24a641da03fc00120ce179489e9076809b008c0e8841d0bc241c42f291f720ed011690c8e5c8077394c01d90530002410c02290331f9e179c82d8dc70bc241540268f6904921b4c2f2863520ae095c19780dd20be155c070894907824172022c03b20a6000482180df20aa023c97492511ca612b48a184970046147c16b80448077037c01d849b01c6416a01dcfcf1b8e01fc82180130bce00ea03fd0550066154c7b48e5301c6450c82d80a9004500ee82d847f09363f3c03f8f691b8e00ec729407f8bc2013602685e720b5013682a80a320a60004026904320ba0e9403f8dc6814719fc1248103015e028c6e340e38bce3f3a054c47f106a41747e7894b20660b5c513905922ee02a42fc403ba0a628fc82e803b0bf2121a01dc0130aae00cc370803b1f9e0386124859281bb037406fc5e11f9d037604780012086415415a80012086415404787110cfe1a24366925120ba12b424984970946147c29481fa81b7414c1f6906281a305e4195924c8193002400940c78492030e0bc840502ca49340a1828106f503060bc896681730054017828101720304202814306f64932060c191002902e61248014814b179400a4097850a06b2011c0230bca0302011cef1012e3bac011913d1dd9025e2448e0c806f3bbc0118eed0066179c01b849b0b624ba48bb8e0d079248647754095806a000c01187a9012a01dc77e89370032383a04ac00500ee02543c58f0a812b025429a82db006a179c5518036812b00d4970808f000a178424b85831e7d022694081f30dcd01de03a8023002a089c03a8023000a041c00a40758432004201ec5e7002900de70d80371e2e000479880332432488c7924037806e3cc401e80751dea364c00a81790bc21e4c1d0407580063b8201ec03d016e3bd201ec015006e3cc47a485e10b4e3cea01bc035000a3d2c0018ef5006e0e247834037807a3b2c2f08f3b074a04447a48003006e3bd201ec387006a000c77a824d1b2500de26480148047000477480231dee00dc01a8e0d016a3aec26392510bc23bba01bc0371dce065c0028ef91dd614d477a803d22aa02e201ec0011dd2008c77b80771ddd00de77580051df200f401b8ef4807b0b6c29a8aa300423bc201bc0051df214d42f185128047023c6c280371dde000477480211de2383401181a10de20fb4775807500d100de2f08034804700144918ef88043179401a400d811e04da002c001000a025c00a808f00421ea477d4005806e00cc92d8097000a00542f0800d0046000478f92e9055e1ea45194037812e00542f2800d00463c8c7a080330bc200dc79c4005812e) (q (ReplayFast.packedGroup 6 0x34412783408057006c0058005028a0054010827d051e028c086922f05d9008600a801d86e60092005c005003a0784005802b0036051405e8d6c803b0014010801b000e035c00e89368043006c0a280bd000e002c7358021002a179c00d8145017a002c7378e73005a1784018402d8036494408f84ad070604e495040218036051405e800b006d006e00580a70bc2009400d800b014e05e406f81088037009400580a7069200040bc857d01260c0200bc005000e05d40af804108e6094a005c559050200142c482af000e04c4093802d002a47040f0801b014a0194108800b002e279490086590d8e1d4c2ca92a080370014093801523821564140858904ea0abc00381f5069203942ab80a302fe04643b183708017172c2e1854b00f900160058049003600842ac8021000a05ec053401b800a008400d82af028a02f42f080011fbd006e010800501ee0014010801b0096013a00dc02101c6008413a80890502001400580150746162408a8039005e172c2e1807d069204c42a5801b085a013404f402f800a001c0008679005e184201cc0050042002c00a83a30b120a0408a818f0072000401080150b1204c400b8273017611241ec834900bd005e0328067002e026a01cc5cb0b8601f42a58131085a296a017c13b0779008601780210006004404580bc805f04d40018098804311fc03f800b8bc200160058001000a00bc010908b0002423c003908d0cbe0d2409681d100720f14519864680730d24096800101a6289a010c0210172255c01740378002398a017c0050016000473180210016000471e80c71add00860028011001600047288349000200448258051025a069c0304005801600840028001043202f405383491ade010c0bc83008043001405e800b0002008494e8e50804302f400580010006022c71e4005804202dc01786d5000900be05e800b000e0004874904b028a43c403990d1078a39f2010c00b000200848798f15071216bc82540218016008416c800108ce183c118913b033a008c01a81a1249a3622010c0bd000e00048778f1b12d2435c2fb8e82801700dc3d48049006e0084017800b00060d2483780230c1e107c07f83c516d600ea01bc021005e002c008803720de1224929803a806f0124010802f0016049c85983491e0212244b49098804300840178031017a051472b80031c8500c60088e69055e395a010c02f1d423a9401080311cd200dc3ab8e56806f179c0534031805e35d403a804f1cad00860178ea100163a8c01880211d4e1cbc38882dd0df1008601780111cae39a4750800b24a63a1c010804880630b5c0178d7522be08840248e5704ae0dca017c031001600e401b802f0022393a017c02f015e396a017c60d015e00ba01bc0390062002c01b8e6d0c1a494c707888d1cc900de01c80a7006e02f201cc00b006200e40a380751ca60abc74783a5022238a46b880c11c7d00e60058031111a01d403b860d046e396a010c2af093e0082018c049001600e408b83a5007a122402c8095120200c46f94059a5f6025201ec00b022e02f401e92fb24a601dc782403d801600e408b8025017a05e4244809502c605940e18337019e07ac230836f01c2427201cc1170006008c97d848901e5002e005803900b200f403b40599562001c75481ed0912441a01cc00b0092000c00391251d3e41b41a482af00ee449c0a881ed22520f1487e400b8092000c003800b21621ea4836400b8092002c00380391cd642e41a48ab11e0500f61a48080807302f40248037804a00c60bc80de8017000c00390391cb241d4005806f01fd00be041802280572f240534021800e00e401e807a8017000c003811b20ea020c3078036800f001c0cb8030800f00c401782af00ea008401d8059064e14dc0158007011e29742ee806900d6174423686eb0016025c0894021806201640468020814b04cc08740a3819a468a047c35f06ce0ba4076402f80b200840178031074a01d4052808f011a00ea047c55f004100be2ee802f011e00c403a802120e6395c52e84090bee29bc7b6408f811e00c403a803b014a3a1a047c03100ea00840178e57011b07b4097402f814a0162010c03100ea0082015c031000e00ac23c8c4c804317940518021022e0052010c03101460abc003800100420f1c0178c4d0c6a073c120828105d20da418485e5002a02342ee91c103c2243c02180ab01ce0b0c0878064811b00040038e8303a63a02017c031048a028c01880e3005e47242f280b2805f00841e385e5002a001c018808f0b1200bc56480b30502023407882ed026218dc10880650216100a059c01502c62b240464021817e223401040a38002028a04cc0011c79022e94e8034806303140188007016617940298063817a00d4031808b253a026416c915f1c9502ce08e80208063000401880c50bca3f2a003c5e5000d015e2158056800f02cc01a80d5000e004409240d5806a4a7402c40b381660abc05340b3802a029c082813701aa07d40594137814e0054017813703ae078408a4137814e00bc15d8105002a058c0a48115040a005c02c40b3820a47040f089ff029217942ee87490e8604dc05380b3005a005403e918d2382078429c86ff002e243c38a820b0426100c31b41379b5a018c05b4083869202bc08e803b1cb6020c67a411da43e02f208dc5e10091) (ReplayFast.packedGroup 5 0x131403a8289227603e480383e12015001e005800d000e0052005ce3d000f00040058de70002002c00390891032006a003c01b000e005a005c00f227a002c00d85e5000e37a2005d13d0036002c2f281031bd1006e00080030036411404e80fc80370f1c007c00f002f000c0128dc4802b000406e400f801e024400780031fe1003e000800f002a00ec01385e70206421c26480c30462016a00ac001002a009c24481430002009c2448bc906e6070c12b8e63000212e4013401589123942007c00f002a1784029400f801e02da00ac0010161003e1a4888d1ce90036001806c8017179484640078002031c013400580020ee40134001803600d4001800b000a003c006803b000e006c011863900020fb40f6904f019601cc080400d8006007c00680bd09120052006c00b00060034080801f002e08c4014802108ce0052010c0190ed20fe401040298016000c16e85e7008a04ac0034017800a005c00c82cb0db60212010c00505ee02d200bc00b0006003408085e7008a003c00f8007002a0b5c55185e10a3e4ad495084d309ba005a006c003000a0f142a1800d039203941f5817509ba0d1c02a84752486159a00fc00f0016092431a86d30bc20cbc1648005033e06740e181a102a61dcc01980a107d6064c1b4821305d2015c32b4007801e002c00180070036008c000904920f207b401d801f2072092431a802b04ae17dc4ad80fa803f002c0018007017a17dc72c400f8016000c0078005003e00ec035802a803f002c00d80030046001c00081ed2091003e00280030016179c022801b0002007c36991410bc20b2419780210076003c08080d90299003e001800b0bce003c022402185920014005801b000e035c034810105d210ac1b4834f1546195c28f92f507b5007e002800b0006001c00f80bd09c6050428f80210076035c0c58100804302f49708140803f000c00580050036008c0008015206201ac97d803a8037006c008801f0dda000c4468062803f008400d8011017a007c0018117000a393404885df1c7e0fa41998e4a8043008400d801f0006045c00280071c9a024471f915507d2392c28f81228043006c0018011017a007c08b82d922be392472580f51545007e00d80070006045c722401b8016049408b800b000e396400d80bd0016045c0028639243e00ec1f6878b079e040428f80730282397a00dc01b022e092400a401b8016001400d888d0bce00ec08b8007000217840158015004200fc00f810705da061c0e08153027600a421983ba8057002c0038e588043002c3c581008037045c0058d6a802b393c005c00b0692006c010827d051e005400580050056))) (q (ReplayFast.packedGroup 4 0x1784000800d0bce44f43fa90ba801b426485085a7010e001a000c00d000e003c0128013111a03245e48373019e482c12b924d0462000410e8e66801f0034003807100490036006800106921ea4733400d8002009400687a9214d0036000800d0912003c0818efe801f000497d8776801b00040818e668007002c0068015000603cc00780170022121425682d70752088412b801b003245bc25d401b9ad62b54711401781e60004001805d001e179c02291770a3e005c08380eb091200fc1768d6b030e46b412482c9008d005e00184891c9d0056005800d001e000c2f387f50089003e000800300ba005400080031b9200ec00780130bce041c72a91ad04920b84094876f0b25003e00080031caa000400380030692008c97d85e520c50036005800f001a03cc00ac0010006122472a400f801e002a008c003093603f2007c0030bce07f4022400d80020cf41e380030196179406d400b8002009c029800b000201b4720400b898a00440058007009220d4054900b001a1d0c007851f002a1024056865a802b45dc804839325d212b409f400f8016001c41a84c50152402c00680490e8601d401a893b0eda0c2c17191b103c6466436184f101de12b403c913f01d1003600084c500ea0044054828902424032005c035111a000400882d7006a) (q (ReplayFast.packedGroup 2 0x1ea40008005001200342f38e25001e0604003400f897e003a006c34900120014000802500e2001c4868f811d7a4bec7bd4009891239ac44685e1000200340048e691c1e39b40e891f708120e742f384ad001f44fc737400d800e001400085e112723892002c00d091245bc0028024801b0034149801c801b) (ReplayFast.packedGroup 0 0xc00585e5024e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39207 : (runProg 6 (evenMask 217) (s39207,get4 s39207 0) p39207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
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
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h34 h50 h51 h53 h57 h66 h67 h74 h77 h85 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have good : Claims4 f s39207 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7539 u18 18),(R u65 Z28 65)⟩,⟨(R u32 Z1221 32),Z5411,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1971 u98 98),(R Z6088 u6 6),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u114 Z2667 114),(R Z6868 u4 4),(R u114 Z2667 114),(R u114 Z2667 114)⟩⟩,⟨⟨Z398,Z4831,Z7630,Z398⟩,⟨Z1397,Z5604,Z1397,Z1397⟩,⟨Z2084,(R Z6372 u18 18),Z2084,Z2084⟩,⟨Z2958,(R Z7007 u6 6),Z2958,Z2958⟩⟩,⟨⟨(R u13 Z621 13),Z5056,Z7805,(R u13 Z621 13)⟩,⟨(R u32 Z1534 32),Z5734,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6600,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3141,Z7122,Z3141,Z3141⟩⟩,⟨⟨Z1023,Z5234,Z1023,Z1023⟩,⟨(R u34 (R u2 Z1727 2) 34),Z5849,(R u34 (R u2 Z1727 2) 34),(R u34 (R u2 Z1727 2) 34)⟩,⟨(R u48 Z2404 48),(R Z6732 u4 4),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3432,Z7348,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z276,Z3864,(R Z7557 u18 18),Z276⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5460,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1998,Z6136,Z1998,Z1998⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z6918 u6 6) u18 18),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 Z495 74),Z4898,Z7710,(R u74 Z495 74)⟩,⟨(R u32 Z1414 32),Z5648,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2165,(R Z6398 u18 18),Z2165,Z2165⟩,⟨Z2991,(R Z7023 u6 6),Z2991,Z2991⟩⟩,⟨⟨(R u13 Z737 13),Z5072,Z7827,(R u13 Z737 13)⟩,⟨(R u32 Z1576 32),Z5759,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u13 Z2302 13),Z6632,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨Z3189,Z7147,Z3189,Z3189⟩⟩,⟨⟨Z1095,Z5258,Z1095,Z1095⟩,⟨(R u34 Z1819 34),Z5871,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2436 112),(R Z6772 u4 4),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3510,Z7374,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z309,Z4734,Z7587,Z309⟩,⟨Z1337,Z5502,Z1337,Z1337⟩,⟨Z2020,Z6166,Z2020,Z2020⟩,⟨Z2807,(R (R Z6952 u6 6) u18 18),Z2807,Z2807⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4921,Z7727,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1452 96),Z5685,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2205,Z6444,Z2205,Z2205⟩,⟨(R (R Z3046 u115 115) u121 121),Z7060,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5139,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),Z5785,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2335,Z6668,Z2335,Z2335⟩,⟨Z3236,Z7163,Z3236,Z3236⟩⟩,⟨⟨Z1147,Z5293,Z1147,Z1147⟩,⟨(R Z1868 u98 98),(R Z5998 u4 4),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u112 Z2473 112),(R (R Z6805 u4 4) u18 18),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3575,Z7392,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4762,Z7612,(R Z348 u67 67)⟩,⟨Z1371,Z5557,Z1371,Z1371⟩,⟨(R u48 Z2045 48),Z6282,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2853,(R Z6970 u6 6),Z2853,Z2853⟩⟩,⟨⟨(R Z560 u67 67),Z4961,Z7782,(R Z560 u67 67)⟩,⟨Z1505,Z5712,Z1505,Z1505⟩,⟨Z2230,Z6524,Z2230,Z2230⟩,⟨Z3086,(R Z7092 u18 18),Z3086,Z3086⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5184,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1645 96),Z5815,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6710,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7318 u18 18),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1193,Z5374,Z1193,Z1193⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6038 u6 6),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u114 (R u113 Z2552 113) 114),(R Z6837 u4 4),(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,⟨Z3680,(R Z7514 u18 18),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨Z186,Z3827,(R Z7543 u18 18),Z186⟩,⟨(R u96 Z1236 96),Z5417,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,(R Z6100 u6 6),Z1977,Z1977⟩,⟨Z2671,(R Z6885 u6 6),Z2671,Z2671⟩⟩,⟨⟨Z405,Z4841,Z7698,Z405⟩,⟨Z1401,Z5618,Z1401,Z1401⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6376 u18 18),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7011 u6 6),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141),Z5060,Z7809,(R (R u13 (R (R Z639 u5 5) u9 9) 13) u141 141)⟩,⟨(R u96 Z1548 96),Z5739,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z6608,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3155 u117 117),Z7126,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1029,Z5243,Z1029,Z1029⟩,⟨Z1770,Z5857,Z1770,Z1770⟩,⟨(R u48 Z2408 48),(R Z6739 u4 4),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7352,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z283,Z3876,(R Z7562 u18 18),Z283⟩,⟨(R Z1301 u81 81),Z5464,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2004,Z6144,Z2004,Z2004⟩,⟨Z2774,(R Z6924 u6 6),Z2774,Z2774⟩⟩,⟨⟨(R u74 Z504 74),Z4904,Z7714,(R u74 Z504 74)⟩,⟨(R u32 Z1424 32),Z5657,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2172 74),Z6415,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3005,(R Z7027 u6 6),Z3005,Z3005⟩⟩,⟨⟨Z741,Z5091,Z7836,Z741⟩,⟨(R u32 Z1580 32),Z5767,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u13 Z2308 13),Z6640,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3208,Z7151,Z3208,Z3208⟩⟩,⟨⟨Z1133,Z5262,Z1133,Z1133⟩,⟨(R u34 Z1832 34),Z5930,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u48 Z2458 48),(R Z6777 u4 4),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3528,Z7378,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4742,Z7600,(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R u74 Z1341 74),Z5521,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2024,(R Z6240 u18 18),Z2024,Z2024⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z6956 u6 6) u18 18),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4926,Z7732,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1466,Z5692,Z1466,Z1466⟩,⟨Z2211,Z6503,Z2211,Z2211⟩,⟨(R (R Z3051 u115 115) u121 121),Z7064,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5143,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),Z5792,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2344 u77 77),Z6680,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3251,Z7170,Z3251,Z3251⟩⟩,⟨⟨(R u21 Z1159 21),Z5305,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1873,(R Z6008 u4 4),Z1873,Z1873⟩,⟨(R u112 Z2477 112),(R Z6811 u4 4),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3615,Z7397,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u6 6),Z4770,Z7616,(R (R Z375 u4 4) u6 6)⟩,⟨Z1376,Z5565,Z1376,Z1376⟩,⟨(R u112 Z2058 112),Z6290,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2866,(R Z6986 u6 6),Z2866,Z2866⟩⟩,⟨⟨Z565,Z4971,Z7787,Z565⟩,⟨(R (R Z1516 u77 77) u85 85),Z5716,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2235,Z6572,Z2235,Z2235⟩,⟨Z3103,Z7098,Z3103,Z3103⟩⟩,⟨⟨Z989,Z5191,Z989,Z989⟩,⟨(R u96 Z1649 96),Z5828,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z6717 u4 4) u6 6) u18 18),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7324,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z1197 u85 85),Z5386,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1927,(R (R Z6047 u6 6) u18 18),Z1927,Z1927⟩,⟨(R u114 (R Z2574 u98 98) 114),(R Z6851 u4 4),(R u114 (R Z2574 u98 98) 114),(R u114 (R Z2574 u98 98) 114)⟩,⟨Z3688,(R Z7518 u18 18),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3831,(R Z7547 u18 18),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z5435,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1984,(R Z6114 u18 18),Z1984,Z1984⟩,⟨(R Z2679 u115 115),(R Z6892 u6 6),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u65 Z446 65),Z4854,Z7702,(R u65 Z446 65)⟩,⟨Z1405,Z5624,Z1405,Z1405⟩,⟨(R Z2131 u97 97),(R Z6381 u18 18),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u114 Z2983 114),(R Z7015 u6 6),(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z5064,Z7813,(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1558 96),Z5746,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6617,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3163,Z7139,Z3163,Z3163⟩⟩,⟨⟨Z1037,Z5248,Z1037,Z1037⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5863,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2428 112),(R Z6743 u4 4),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,Z7366,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z293,Z3880,Z7579,Z293⟩,⟨Z1307,Z5478,Z1307,Z1307⟩,⟨Z2010,Z6150,Z2010,Z2010⟩,⟨(R u114 Z2778 114),(R Z6928 u6 6),(R u114 Z2778 114),(R u114 Z2778 114)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4911,Z7718,(R u74 (R Z510 u66 66) 74)⟩,⟨(R u32 Z1431 32),Z5661,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2192,Z6423,Z2192,Z2192⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7031 u6 6),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z772 u77 77),Z5104,Z7847,(R Z772 u77 77)⟩,⟨(R u96 Z1600 96),Z5772,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u13 Z2313 13),Z6644,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3224,Z7155,Z3224,Z3224⟩⟩,⟨⟨Z1139,Z5266,Z1139,Z1139⟩,⟨Z1852,Z5951,Z1852,Z1852⟩,⟨(R u48 Z2464 48),(R (R Z6797 u4 4) u18 18),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3542,Z7382,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z330,Z4747,Z7604,Z330⟩,⟨(R u74 Z1352 74),Z5539,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2028,Z6265,Z2028,Z2028⟩,⟨Z2833,(R Z6962 u6 6),Z2833,Z2833⟩⟩,⟨⟨Z544,Z4932,Z7772,Z544⟩,⟨(R u21 (R u13 Z1480 13) 21),Z5702,(R u21 (R u13 Z1480 13) 21),(R u21 (R u13 Z1480 13) 21)⟩,⟨Z2218,Z6508,Z2218,Z2218⟩,⟨Z3056,(R Z7082 u18 18),Z3056,Z3056⟩⟩,⟨⟨(R u114 Z927 114),Z5147,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u32 Z1636 32),Z5801,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,Z6688,Z2348,Z2348⟩,⟨Z3258,(R Z7309 u18 18),Z3258,Z3258⟩⟩,⟨⟨(R u21 Z1164 21),Z5330,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6018 u4 4),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2481 112),(R Z6817 u4 4),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,(R Z7494 u18 18),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z380,Z4774,Z7620,Z380⟩,⟨Z1383,Z5581,Z1383,Z1383⟩,⟨(R u112 Z2067 112),(R Z6357 u18 18),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2872,(R Z6990 u6 6),Z2872,Z2872⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z5001,Z7792,(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1520 32),Z5723,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2239,Z6584,Z2239,Z2239⟩,⟨Z3109,Z7102,Z3109,Z3109⟩⟩,⟨⟨(R Z1014 u4 4),Z5211,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u96 Z1653 96),Z5833,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R (R Z6723 u4 4) u6 6),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,Z7328,Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1203 32),Z5393,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1948 u6 6),(R Z6065 u6 6),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2647,(R Z6858 u4 4),Z2647,Z2647⟩,⟨Z3715,(R Z7531 u18 18),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z3860,(R Z7551 u18 18),(R u65 Z227 65)⟩,⟨Z1254,Z5446,Z1254,Z1254⟩,⟨Z1991,Z6125,Z1991,Z1991⟩,⟨Z2750,(R Z6897 u6 6),Z2750,Z2750⟩⟩,⟨⟨(R u74 Z488 74),Z4858,Z7706,(R u74 Z488 74)⟩,⟨Z1409,Z5630,Z1409,Z1409⟩,⟨Z2136,(R Z6390 u18 18),Z2136,Z2136⟩,⟨(R u114 Z2987 114),(R Z7019 u6 6),(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨(R Z721 u77 77),Z5068,Z7819,(R Z721 u77 77)⟩,⟨Z1570,Z5750,Z1570,Z1570⟩,⟨(R u112 Z2285 112),Z6624,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3180,Z7143,Z3180,Z3180⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5253,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5867,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2432 112),(R (R Z6765 u4 4) u18 18),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3462,Z7370,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3884,Z7583,(R Z298 u66 66)⟩,⟨(R Z1330 u10 10),Z5491,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2016,Z6158,Z2016,Z2016⟩,⟨Z2787,(R (R Z6946 u6 6) u18 18),Z2787,Z2787⟩⟩,⟨⟨Z519,Z4916,Z7723,Z519⟩,⟨(R u96 Z1445 96),Z5677,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2201,Z6431,Z2201,Z2201⟩,⟨Z3031,(R Z7054 u18 18),Z3031,Z3031⟩⟩,⟨⟨Z777,Z5127,Z777,Z777⟩,⟨(R u96 Z1604 96),Z5780,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,Z6656,Z2327,Z2327⟩,⟨Z3229,Z7159,Z3229,Z3229⟩⟩,⟨⟨(R Z1143 u85 85),Z5284,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1864,(R Z5968 u4 4),Z1864,Z1864⟩,⟨(R u48 Z2468 48),(R (R Z6801 u4 4) u18 18),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3566,Z7386,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z340,Z4758,Z7608,Z340⟩,⟨Z1362,Z5547,Z1362,Z1362⟩,⟨(R u48 Z2035 48),Z6274,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2838 u115 115),(R Z6966 u6 6),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z551,Z4936,Z7776,Z551⟩,⟨(R u21 Z1484 21),Z5706,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2226,Z6512,Z2226,Z2226⟩,⟨Z3077,(R Z7088 u18 18),Z3077,Z3077⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5167,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1640 32),Z5811,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),Z6698,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z7314 u18 18),Z3264,Z3264⟩⟩,⟨⟨Z1181,Z5368,Z1181,Z1181⟩,⟨Z1912,(R Z6026 u4 4),Z1912,Z1912⟩,⟨(R u112 Z2485 112),(R Z6833 u4 4),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3658,(R Z7498 u18 18),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z386,Z4779,Z7625,Z386⟩,⟨Z1390,Z5586,Z1390,Z1390⟩,⟨(R u112 Z2074 112),(R Z6365 u18 18),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2890,(R Z7003 u6 6),Z2890,Z2890⟩⟩,⟨⟨Z600,Z5010,Z7801,Z600⟩,⟨(R u32 Z1530 32),Z5729,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2243 48),Z6589,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7106,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1018,Z5224,Z1018,Z1018⟩,⟨(R u96 Z1657 96),Z5841,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R (R Z6727 u4 4) u6 6),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,Z7344,Z3393,Z3393⟩⟩,⟨⟨(R u32 Z1215 32),Z5404,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1959,(R Z6074 u6 6),Z1959,Z1959⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z6862 u4 4),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3758,(R Z7535 u18 18),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3763,(R Z7540 u18 18),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1229 96),Z5413,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1972 u98 98),(R Z6090 u6 6),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u114 Z2668 114),(R Z6871 u4 4),(R u114 Z2668 114),(R u114 Z2668 114)⟩⟩,⟨⟨Z400,Z4834,Z7631,Z400⟩,⟨Z1398,Z5606,Z1398,Z1398⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6373 u18 18),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z2959,(R Z7008 u6 6),Z2959,Z2959⟩⟩,⟨⟨(R u13 Z622 13),Z5057,Z7806,(R u13 Z622 13)⟩,⟨(R u32 Z1535 32),Z5735,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6602,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3147,Z7123,Z3147,Z3147⟩⟩,⟨⟨Z1024,Z5236,Z1024,Z1024⟩,⟨(R u34 (R u2 Z1730 2) 34),Z5850,(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,⟨(R u48 Z2405 48),(R (R Z6734 u4 4) u18 18),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3433,Z7349,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z277,Z3873,(R Z7558 u18 18),Z277⟩,⟨Z1281,Z5461,Z1281,Z1281⟩,⟨Z1999,Z6137,Z1999,Z1999⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z6919 u6 6),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 Z497 74),Z4900,Z7711,(R u74 Z497 74)⟩,⟨(R u32 Z1418 32),Z5649,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2166 74),(R Z6400 u18 18),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u114 Z2992 114),(R Z7024 u6 6),(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R u13 Z738 13),Z5077,Z7828,(R u13 Z738 13)⟩,⟨(R u32 Z1577 32),Z5760,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u13 Z2304 13),Z6636,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3193,Z7148,Z3193,Z3193⟩⟩,⟨⟨(R u21 Z1099 21),Z5259,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u34 Z1820 34),Z5872,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2437 112),(R Z6773 u4 4),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3512,Z7375,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z310,Z4736,Z7597,Z310⟩,⟨Z1338,Z5505,Z1338,Z1338⟩,⟨Z2021,Z6168,Z2021,Z2021⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z6953 u6 6) u18 18),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z4922,Z7728,(R (R Z535 u9 9) u139 139)⟩,⟨(R u96 Z1456 96),Z5686,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2206,Z6448,Z2206,Z2206⟩,⟨(R (R Z3047 u115 115) u121 121),Z7061,(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5140,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5786,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2338,Z6670,Z2338,Z2338⟩,⟨Z3248,Z7165,Z3248,Z3248⟩⟩,⟨⟨Z1148,Z5298,Z1148,Z1148⟩,⟨Z1869,(R Z6000 u4 4),Z1869,Z1869⟩,⟨(R u112 Z2474 112),(R Z6807 u4 4),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3578,Z7393,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4763,Z7613,(R Z349 u67 67)⟩,⟨Z1372,Z5561,Z1372,Z1372⟩,⟨(R u48 Z2047 48),Z6284,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2862,(R Z6983 u6 6),Z2862,Z2862⟩⟩,⟨⟨(R Z562 u67 67),Z4965,Z7783,(R Z562 u67 67)⟩,⟨(R (R Z1513 u77 77) u85 85),Z5713,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2231,Z6528,Z2231,Z2231⟩,⟨Z3099,(R Z7093 u18 18),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5185,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1646 96),Z5816,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6712,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7319 u18 18),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1194,Z5375,Z1194,Z1194⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6040 u6 6),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u114 (R u113 Z2553 113) 114),(R Z6838 u4 4),(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,⟨Z3683,(R Z7515 u18 18),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨Z187,Z3828,(R Z7544 u18 18),Z187⟩,⟨(R u96 Z1238 96),Z5427,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1978,Z6105,Z1978,Z1978⟩,⟨Z2672,(R (R Z6887 u6 6) u18 18),Z2672,Z2672⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4846,Z7699,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1402,Z5621,Z1402,Z1402⟩,⟨Z2110,(R Z6377 u18 18),Z2110,Z2110⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7012 u6 6),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141),Z5061,Z7810,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u141 141)⟩,⟨(R u96 Z1549 96),Z5743,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6612,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7127,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z1031,Z5244,Z1031,Z1031⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5858,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2409 48),(R Z6740 u4 4),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7362,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z287,Z3877,(R Z7563 u18 18),Z287⟩,⟨(R (R Z1304 u81 81) u121 121),Z5467,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2006,Z6145,Z2006,Z2006⟩,⟨Z2775,(R Z6925 u6 6),Z2775,Z2775⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4906,Z7715,(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1425 32),Z5658,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2183 u98 98),Z6416,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3006,(R Z7028 u6 6),Z3006,Z3006⟩⟩,⟨⟨Z743,Z5097,Z7840,Z743⟩,⟨(R u32 Z1581 32),Z5768,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u13 Z2310 13),Z6641,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨Z3210,Z7152,Z3210,Z3210⟩⟩,⟨⟨Z1134,Z5263,Z1134,Z1134⟩,⟨(R Z1843 u4 4),Z5934,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2460 48),(R Z6778 u4 4),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3531,Z7379,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4743,Z7601,(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u74 Z1343 74),Z5534,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2025,Z6244,Z2025,Z2025⟩,⟨Z2821,(R (R Z6957 u6 6) u18 18),Z2821,Z2821⟩⟩,⟨⟨Z539,Z4928,Z7769,Z539⟩,⟨(R u21 Z1471 21),Z5694,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2212,Z6504,Z2212,Z2212⟩,⟨Z3052,Z7065,Z3052,Z3052⟩⟩,⟨⟨Z920,Z5144,Z920,Z920⟩,⟨(R u32 Z1632 32),Z5794,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2345 u77 77),Z6684,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3252,Z7171,Z3252,Z3252⟩⟩,⟨⟨(R u21 Z1160 21),Z5306,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6012 u4 4),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2478 112),(R Z6812 u4 4),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3616,(R Z7490 u18 18),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4771,Z7617,(R Z377 u6 6)⟩,⟨Z1378,Z5569,Z1378,Z1378⟩,⟨(R u112 Z2061 112),(R Z6349 u18 18),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2867,(R Z6987 u6 6),Z2867,Z2867⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4973,Z7788,(R (R Z586 u4 4) u10 10)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5720,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨Z2236,Z6576,Z2236,Z2236⟩,⟨Z3104,Z7099,Z3104,Z3104⟩⟩,⟨⟨Z996,Z5192,Z996,Z996⟩,⟨(R u96 Z1650 96),Z5830,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R (R Z6718 u4 4) u6 6),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,Z7325,Z3331,Z3331⟩⟩,⟨⟨(R Z1198 u85 85),Z5387,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u34 Z1929 34),(R (R Z6048 u6 6) u18 18),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2628,(R Z6853 u4 4),Z2628,Z2628⟩,⟨Z3708,(R Z7519 u18 18),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3832,(R Z7548 u18 18),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5436,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1988,(R Z6115 u18 18),Z1988,Z1988⟩,⟨Z2734,(R Z6894 u6 6),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),Z4855,Z7703,(R u65 Z447 65)⟩,⟨Z1406,Z5625,Z1406,Z1406⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6384 u18 18),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z2984,(R Z7016 u6 6),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z714 74),Z5065,Z7815,(R u74 Z714 74)⟩,⟨(R u96 Z1559 96),Z5747,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z6620,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,Z7140,Z3165,Z3165⟩⟩,⟨⟨Z1040,Z5249,Z1040,Z1040⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5864,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2429 112),(R Z6745 u4 4),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3455,Z7367,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3881,Z7580,(R Z294 u66 66)⟩,⟨Z1311,Z5480,Z1311,Z1311⟩,⟨Z2013,Z6152,Z2013,Z2013⟩,⟨(R u114 Z2779 114),(R Z6929 u6 6),(R u114 Z2779 114),(R u114 Z2779 114)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4912,Z7719,(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1432 32),Z5662,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2193,Z6424,Z2193,Z2193⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7032 u6 6),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z773 u77 77),Z5110,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1601 96),Z5775,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u13 Z2314 13),Z6648,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3225,Z7156,Z3225,Z3225⟩⟩,⟨⟨Z1140,Z5267,Z1140,Z1140⟩,⟨Z1853,(R (R Z5954 u4 4) u6 6),Z1853,Z1853⟩,⟨(R u48 Z2465 48),(R (R Z6798 u4 4) u18 18),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3543,Z7383,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z334,Z4751,Z7605,Z334⟩,⟨(R u74 Z1353 74),Z5540,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2029,Z6268,Z2029,Z2029⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6963 u6 6),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z545,Z4933,Z7773,Z545⟩,⟨(R u21 Z1481 21),Z5703,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2219,Z6509,Z2219,Z2219⟩,⟨Z3060,(R Z7084 u18 18),Z3060,Z3060⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5156,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1637 32),Z5803,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2349 48),Z6692,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,(R Z7311 u18 18),Z3260,Z3260⟩⟩,⟨⟨Z1167,Z5336,Z1167,Z1167⟩,⟨Z1899,(R Z6020 u4 4),Z1899,Z1899⟩,⟨(R u112 Z2482 112),(R Z6830 u4 4),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,(R Z7495 u18 18),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z382,Z4775,Z7621,Z382⟩,⟨Z1385,Z5582,Z1385,Z1385⟩,⟨(R u112 Z2070 112),(R Z6358 u18 18),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2873,(R Z6991 u6 6),Z2873,Z2873⟩⟩,⟨⟨(R u74 Z593 74),Z5004,Z7793,(R u74 Z593 74)⟩,⟨(R u32 Z1521 32),Z5724,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2240,Z6585,Z2240,Z2240⟩,⟨Z3115,Z7103,Z3115,Z3115⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5217,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u96 Z1654 96),Z5835,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R (R Z6724 u4 4) u6 6),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,Z7329,Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1209 32),Z5394,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1953,(R Z6068 u6 6),Z1953,Z1953⟩,⟨Z2648,(R Z6859 u4 4),Z2648,Z2648⟩,⟨Z3716,(R Z7532 u18 18),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z233 65),Z3861,(R Z7553 u18 18),(R u65 Z233 65)⟩,⟨Z1255,Z5451,Z1255,Z1255⟩,⟨Z1992,Z6127,Z1992,Z1992⟩,⟨Z2754,(R Z6898 u6 6),Z2754,Z2754⟩⟩,⟨⟨(R u74 Z489 74),Z4875,Z7707,(R u74 Z489 74)⟩,⟨Z1410,Z5634,Z1410,Z1410⟩,⟨(R u34 Z2144 34),(R Z6392 u18 18),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2988,(R Z7020 u6 6),Z2988,Z2988⟩⟩,⟨⟨Z724,Z5069,Z7820,Z724⟩,⟨(R u32 Z1573 32),Z5751,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z6628,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3181,Z7144,Z3181,Z3181⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z5255,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5868,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2433 112),(R Z6768 u4 4),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3465,Z7371,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3885,Z7584,(R Z299 u66 66)⟩,⟨(R (R Z1333 u10 10) u18 18),Z5492,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2017,Z6160,Z2017,Z2017⟩,⟨Z2795,(R (R Z6948 u6 6) u18 18),Z2795,Z2795⟩⟩,⟨⟨Z522,Z4917,Z7724,Z522⟩,⟨(R u96 Z1446 96),Z5679,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2202,Z6432,Z2202,Z2202⟩,⟨Z3032,Z7055,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5133,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),Z5781,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2329,Z6658,Z2329,Z2329⟩,⟨Z3233,Z7160,Z3233,Z3233⟩⟩,⟨⟨(R Z1144 u85 85),Z5287,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z1865 u98 98),(R (R Z5974 u4 4) u18 18),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u48 Z2469 48),(R (R Z6802 u4 4) u18 18),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3568,Z7387,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z341,Z4759,Z7609,Z341⟩,⟨Z1363,Z5548,Z1363,Z1363⟩,⟨(R u48 Z2038 48),Z6276,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6967 u6 6),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z554,Z4955,Z7778,Z554⟩,⟨(R u13 Z1485 13),Z5707,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2227,Z6516,Z2227,Z2227⟩,⟨Z3078,(R Z7089 u18 18),Z3078,Z3078⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5173,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1642 32),Z5812,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6700,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7315 u18 18),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1184,Z5369,Z1184,Z1184⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6029 u6 6),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2487 112),(R Z6834 u4 4),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3660,(R Z7499 u18 18),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z389,Z4781,Z7626,Z389⟩,⟨Z1394,Z5596,Z1394,Z1394⟩,⟨(R u112 Z2076 112),(R Z6367 u18 18),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,(R Z7004 u6 6),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z605 74),Z5011,Z7802,(R u74 Z605 74)⟩,⟨(R u32 Z1531 32),Z5730,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),Z6592,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7119,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1019,Z5227,Z1019,Z1019⟩,⟨(R u96 Z1658 96),Z5845,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R (R Z6728 u4 4) u6 6),Z2401,Z2401⟩,⟨Z3394,Z7345,Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1216 32),Z5405,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1960,(R Z6076 u6 6),Z1960,Z1960⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z6863 u4 4),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3759,(R Z7536 u18 18),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z184,Z3764,(R Z7541 u18 18),Z184⟩,⟨(R u96 Z1232 96),Z5414,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1974,(R Z6092 u6 6),Z1974,Z1974⟩,⟨(R u114 Z2669 114),(R Z6875 u4 4),(R u114 Z2669 114),(R u114 Z2669 114)⟩⟩,⟨⟨Z403,Z4835,Z7632,Z403⟩,⟨Z1399,Z5613,Z1399,Z1399⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6374 u18 18),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2962,(R Z7009 u6 6),Z2962,Z2962⟩⟩,⟨⟨(R u13 Z628 13),Z5058,Z7807,(R u13 Z628 13)⟩,⟨(R u96 Z1546 96),Z5736,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6604,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7124,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z1025,Z5240,Z1025,Z1025⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),Z5851,(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162),(R (R (R u34 (R Z1733 u33 33) 34) u50 50) u162 162)⟩,⟨(R u48 Z2406 48),(R Z6735 u4 4),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,Z7350,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z281,Z3874,(R Z7560 u18 18),Z281⟩,⟨Z1283,Z5462,Z1283,Z1283⟩,⟨Z2001,Z6140,Z2001,Z2001⟩,⟨(R u114 Z2771 114),(R Z6921 u6 6),(R u114 Z2771 114),(R u114 Z2771 114)⟩⟩,⟨⟨(R u74 Z498 74),Z4901,Z7712,(R u74 Z498 74)⟩,⟨(R u32 Z1419 32),Z5650,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2168,Z6408,Z2168,Z2168⟩,⟨(R Z2995 u121 121),(R Z7025 u6 6),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u13 Z739 13),Z5083,Z7833,(R u13 Z739 13)⟩,⟨(R u32 Z1578 32),Z5764,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u13 Z2305 13),Z6637,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3206,Z7149,Z3206,Z3206⟩⟩,⟨⟨(R u21 Z1104 21),Z5260,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u34 Z1821 34),(R Z5879 u6 6),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u48 Z2456 48),(R Z6774 u4 4),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3514,Z7376,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z320,Z4737,Z7598,Z320⟩,⟨(R u74 Z1339 74),Z5506,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2022,(R Z6237 u18 18),Z2022,Z2022⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z6954 u6 6) u18 18),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4923,Z7729,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),Z5690,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2207,Z6500,Z2207,Z2207⟩,⟨(R (R Z3049 u115 115) u121 121),Z7062,(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5141,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5787,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨Z3249,Z7167,Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1149 21),Z5303,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z1870 u98 98),(R Z6003 u4 4),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u112 Z2475 112),(R Z6809 u4 4),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3579,Z7394,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4767,Z7614,(R Z351 u67 67)⟩,⟨Z1374,Z5563,Z1374,Z1374⟩,⟨(R u48 Z2048 48),Z6288,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2864,(R Z6984 u6 6),Z2864,Z2864⟩⟩,⟨⟨(R Z563 u67 67),Z4968,Z7784,(R Z563 u67 67)⟩,⟨(R Z1514 u85 85),Z5714,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2232,Z6532,Z2232,Z2232⟩,⟨Z3100,(R Z7094 u18 18),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5186,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1647 96),Z5820,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R (R Z6713 u4 4) u6 6),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7321,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1195 u85 85),Z5376,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1924,(R (R Z6045 u6 6) u18 18),Z1924,Z1924⟩,⟨(R u114 (R u113 Z2555 113) 114),(R Z6848 u4 4),(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,⟨Z3684,(R Z7516 u18 18),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3829,(R Z7545 u18 18),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5429,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1980,Z6108,Z1980,Z1980⟩,⟨Z2673,(R Z6888 u6 6),Z2673,Z2673⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4848,Z7700,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1403,Z5622,Z1403,Z1403⟩,⟨Z2122,(R Z6378 u18 18),Z2122,Z2122⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7013 u6 6),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141),Z5062,Z7811,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u141 141)⟩,⟨(R u96 Z1556 96),Z5744,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6613,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7137,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z1034,Z5245,Z1034,Z1034⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z5859,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u48 Z2410 48),(R Z6741 u4 4),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,Z7363,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z288,Z3878,(R Z7565 u18 18),Z288⟩,⟨(R (R Z1305 u81 81) u121 121),Z5473,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2007,Z6148,Z2007,Z2007⟩,⟨Z2776,(R Z6926 u6 6),Z2776,Z2776⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4907,Z7716,(R u74 (R Z507 u66 66) 74)⟩,⟨(R u32 Z1426 32),Z5659,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6417,Z2189,Z2189⟩,⟨Z3009,(R Z7029 u6 6),Z3009,Z3009⟩⟩,⟨⟨Z749,Z5100,Z7843,Z749⟩,⟨(R u32 Z1582 32),Z5770,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u13 Z2311 13),Z6642,(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3211,Z7153,Z3211,Z3211⟩⟩,⟨⟨Z1137,Z5264,Z1137,Z1137⟩,⟨Z1850,Z5942,Z1850,Z1850⟩,⟨(R u48 Z2461 48),(R (R Z6793 u4 4) u18 18),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3536,Z7380,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z328,Z4745,Z7602,Z328⟩,⟨(R u74 Z1347 74),Z5537,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2026,Z6252,Z2026,Z2026⟩,⟨Z2822,(R (R Z6958 u6 6) u18 18),Z2822,Z2822⟩⟩,⟨⟨Z541,Z4929,Z7770,Z541⟩,⟨(R u21 Z1475 21),Z5697,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2214,Z6505,Z2214,Z2214⟩,⟨Z3054,Z7066,Z3054,Z3054⟩⟩,⟨⟨(R u114 Z922 114),Z5145,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u32 Z1633 32),Z5798,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2346 u77 77),Z6685,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3254,Z7172,Z3254,Z3254⟩⟩,⟨⟨(R u21 Z1161 21),Z5309,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z6014 u4 4),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2479 112),(R Z6815 u4 4),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3617,(R Z7492 u18 18),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4772,Z7618,(R Z378 u4 4)⟩,⟨Z1380,Z5579,Z1380,Z1380⟩,⟨(R u112 Z2064 112),(R Z6351 u18 18),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2869,(R Z6988 u6 6),Z2869,Z2869⟩⟩,⟨⟨(R Z588 u10 10),Z4974,Z7789,(R Z588 u10 10)⟩,⟨(R (R Z1518 u77 77) u85 85),Z5721,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨Z2237,Z6580,Z2237,Z2237⟩,⟨Z3105,Z7100,Z3105,Z3105⟩⟩,⟨⟨Z998,Z5197,Z998,Z998⟩,⟨(R u96 Z1651 96),Z5831,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R (R Z6720 u4 4) u6 6),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,Z7326,Z3333,Z3333⟩⟩,⟨⟨Z1199,Z5388,Z1199,Z1199⟩,⟨(R u34 Z1930 34),(R Z6050 u6 6),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2645,(R Z6856 u4 4),Z2645,Z2645⟩,⟨Z3710,(R Z7520 u18 18),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R Z192 u67 67),Z3858,(R Z7549 u18 18),(R Z192 u67 67)⟩,⟨(R u96 Z1247 96),Z5440,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1989,(R Z6116 u18 18),Z1989,Z1989⟩,⟨Z2748,(R Z6895 u6 6),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z452 65),Z4856,Z7704,(R u65 Z452 65)⟩,⟨Z1407,Z5628,Z1407,Z1407⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6385 u18 18),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z2985,(R Z7017 u6 6),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z715 74),Z5066,Z7816,(R u74 Z715 74)⟩,⟨(R u96 Z1560 96),Z5748,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z6621,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3175,Z7141,Z3175,Z3175⟩⟩,⟨⟨Z1041,Z5251,Z1041,Z1041⟩,⟨Z1796,Z5865,Z1796,Z1796⟩,⟨(R u112 Z2430 112),(R Z6746 u4 4),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3456,Z7368,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3882,Z7581,(R Z295 u66 66)⟩,⟨Z1314,Z5484,Z1314,Z1314⟩,⟨Z2014,Z6153,Z2014,Z2014⟩,⟨Z2780,(R Z6930 u6 6),Z2780,Z2780⟩⟩,⟨⟨Z512,Z4913,Z7720,Z512⟩,⟨(R u96 Z1440 96),Z5670,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2197,Z6428,Z2197,Z2197⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7034 u6 6),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z774 u77 77),Z5116,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1602 96),Z5776,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u13 Z2315 13),Z6649,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3226,Z7157,Z3226,Z3226⟩⟩,⟨⟨Z1141,Z5272,Z1141,Z1141⟩,⟨Z1854,(R (R Z5956 u4 4) u6 6),Z1854,Z1854⟩,⟨(R u48 Z2466 48),(R (R Z6799 u4 4) u18 18),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3563,Z7384,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z335,Z4754,Z7606,Z335⟩,⟨Z1355,Z5541,Z1355,Z1355⟩,⟨Z2030,Z6270,Z2030,Z2030⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6964 u6 6),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z548,Z4934,Z7774,Z548⟩,⟨(R u13 Z1482 13),Z5704,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨Z2223,Z6510,Z2223,Z2223⟩,⟨Z3061,(R Z7086 u18 18),Z3061,Z3061⟩⟩,⟨⟨Z936,Z5160,Z936,Z936⟩,⟨(R u32 Z1638 32),Z5807,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),Z6696,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3261,(R Z7312 u18 18),Z3261,Z3261⟩⟩,⟨⟨Z1173,Z5337,Z1173,Z1173⟩,⟨Z1901,(R Z6022 u4 4),Z1901,Z1901⟩,⟨(R u112 Z2483 112),(R Z6831 u4 4),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3654,(R Z7496 u18 18),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z383,Z4776,Z7623,Z383⟩,⟨Z1388,Z5583,Z1388,Z1388⟩,⟨(R u112 Z2071 112),(R Z6359 u18 18),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2876,(R Z7001 u6 6),Z2876,Z2876⟩⟩,⟨⟨(R u74 Z594 74),Z5007,Z7798,(R u74 Z594 74)⟩,⟨(R u32 Z1522 32),Z5727,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2241,Z6587,Z2241,Z2241⟩,⟨Z3121,Z7104,Z3121,Z3121⟩⟩,⟨⟨Z1016,Z5221,Z1016,Z1016⟩,⟨(R u96 Z1655 96),Z5836,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R (R Z6725 u4 4) u6 6),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,Z7330,Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1210 32),Z5400,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1954,(R Z6069 u6 6),Z1954,Z1954⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6860 u4 4),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3719,(R Z7533 u18 18),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3862,(R Z7554 u18 18),(R (R Z244 u77 77) u85 85)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5453,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1993,Z6128,Z1993,Z1993⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z6899 u6 6),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 Z491 74),Z4886,Z7708,(R u74 Z491 74)⟩,⟨Z1411,Z5636,Z1411,Z1411⟩,⟨(R u34 Z2150 34),(R Z6394 u18 18),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u114 Z2989 114),(R Z7021 u6 6),(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨(R u13 Z735 13),Z5070,Z7824,(R u13 Z735 13)⟩,⟨(R u32 Z1574 32),Z5752,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z6629,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3182,Z7145,Z3182,Z3182⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z5256,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5869,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2434 112),(R Z6770 u4 4),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3508,Z7372,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z300,Z3886,Z7585,Z300⟩,⟨Z1335,Z5497,Z1335,Z1335⟩,⟨Z2018,Z6162,Z2018,Z2018⟩,⟨Z2796,(R (R Z6950 u6 6) u18 18),Z2796,Z2796⟩⟩,⟨⟨Z531,Z4919,Z7725,Z531⟩,⟨(R u96 Z1450 96),Z5683,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2203,Z6436,Z2203,Z2203⟩,⟨Z3035,Z7057,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5137,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),Z5782,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,Z6660,Z2332,Z2332⟩,⟨Z3234,Z7161,Z3234,Z3234⟩⟩,⟨⟨(R Z1145 u85 85),Z5288,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z1866 u98 98),(R (R Z5976 u4 4) u18 18),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u48 Z2471 48),(R (R Z6803 u4 4) u18 18),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3569,Z7389,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z342,Z4760,Z7610,Z342⟩,⟨Z1368,Z5550,Z1368,Z1368⟩,⟨(R u48 Z2039 48),Z6278,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,(R Z6968 u6 6),Z2840,Z2840⟩⟩,⟨⟨Z557,Z4959,Z7779,Z557⟩,⟨(R u21 (R u13 Z1486 13) 21),Z5708,(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,⟨Z2228,Z6520,Z2228,Z2228⟩,⟨Z3080,(R Z7090 u18 18),Z3080,Z3080⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5178,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1643 96),Z5813,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6704,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7316 u18 18),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1191,Z5371,Z1191,Z1191⟩,⟨(R Z1919 u97 97),(R Z6030 u6 6),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u114 (R u113 Z2549 113) 114),(R Z6835 u4 4),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,⟨Z3675,(R Z7500 u18 18),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z391,Z4782,Z7627,Z391⟩,⟨Z1395,Z5597,Z1395,Z1395⟩,⟨Z2079,(R Z6368 u18 18),Z2079,Z2079⟩,⟨Z2892,(R Z7005 u6 6),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z606 74),Z5028,Z7803,(R u74 Z606 74)⟩,⟨(R u32 Z1532 32),Z5731,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z6596,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7120,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1021,Z5230,Z1021,Z1021⟩,⟨(R u34 Z1723 34),Z5847,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2402 48),(R (R Z6729 u4 4) u6 6),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,Z7346,Z3395,Z3395⟩⟩,⟨⟨(R u32 Z1218 32),Z5408,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1966,(R Z6080 u6 6),Z1966,Z1966⟩,⟨(R u114 Z2665 114),(R Z6865 u4 4),(R u114 Z2665 114),(R u114 Z2665 114)⟩,⟨Z3760,(R Z7537 u18 18),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z185,Z3826,(R Z7542 u18 18),Z185⟩,⟨(R u96 Z1235 96),Z5415,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1976 u98 98),(R Z6098 u6 6),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u114 Z2670 114),(R Z6881 u4 4),(R u114 Z2670 114),(R u114 Z2670 114)⟩⟩,⟨⟨Z404,Z4836,Z7697,Z404⟩,⟨Z1400,Z5615,Z1400,Z1400⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6375 u18 18),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2965,(R Z7010 u6 6),Z2965,Z2965⟩⟩,⟨⟨(R u13 Z634 13),Z5059,Z7808,(R u13 Z634 13)⟩,⟨(R u96 Z1547 96),Z5738,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6606,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7125,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z1027,Z5242,Z1027,Z1027⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨(R u48 Z2407 48),(R Z6737 u4 4),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,Z7351,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z282,Z3875,(R Z7561 u18 18),Z282⟩,⟨Z1292,Z5463,Z1292,Z1292⟩,⟨Z2002,Z6141,Z2002,Z2002⟩,⟨(R u114 Z2773 114),(R Z6923 u6 6),(R u114 Z2773 114),(R u114 Z2773 114)⟩⟩,⟨⟨(R u74 Z501 74),Z4903,Z7713,(R u74 Z501 74)⟩,⟨(R u32 Z1420 32),Z5652,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2169 74),Z6413,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2999,(R Z7026 u6 6),Z2999,Z2999⟩⟩,⟨⟨(R u13 Z740 13),Z5087,Z7835,(R u13 Z740 13)⟩,⟨(R u32 Z1579 32),Z5765,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2307,Z6639,Z2307,Z2307⟩,⟨Z3207,Z7150,Z3207,Z3207⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5261,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R u34 Z1830 34),Z5883,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u48 Z2457 48),(R Z6776 u4 4),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3515,Z7377,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4740,Z7599,(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1340,Z5508,Z1340,Z1340⟩,⟨Z2023,(R Z6238 u18 18),Z2023,Z2023⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z6955 u6 6) u18 18),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z4924,Z7731,(R (R Z537 u3 3) u139 139)⟩,⟨(R u96 Z1458 96),Z5691,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2209,Z6501,Z2209,Z2209⟩,⟨(R Z3050 u115 115),Z7063,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5142,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1630 32),Z5788,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2343 u77 77),Z6676,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3250,Z7168,Z3250,Z3250⟩⟩,⟨⟨(R u21 Z1151 21),Z5304,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1871,(R Z6004 u4 4),Z1871,Z1871⟩,⟨(R u112 Z2476 112),(R Z6810 u4 4),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3614,Z7395,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4769,Z7615,(R Z352 u67 67)⟩,⟨Z1375,Z5564,Z1375,Z1375⟩,⟨(R u48 Z2050 48),Z6289,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2865,(R Z6985 u6 6),Z2865,Z2865⟩⟩,⟨⟨(R Z564 u67 67),Z4969,Z7785,(R Z564 u67 67)⟩,⟨(R Z1515 u77 77),Z5715,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2233,Z6569,Z2233,Z2233⟩,⟨Z3101,Z7096,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5189,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1648 96),Z5821,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R (R Z6715 u4 4) u6 6),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7323,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1196 u85 85),Z5380,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u34 Z1925 34),(R (R Z6046 u6 6) u18 18),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u114 (R u113 Z2557 113) 114),(R Z6849 u4 4),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,⟨Z3686,(R Z7517 u18 18),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3830,(R Z7546 u18 18),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z5434,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1981,(R Z6113 u18 18),Z1981,Z1981⟩,⟨Z2674,(R Z6890 u6 6),Z2674,Z2674⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4851,Z7701,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1404,Z5623,Z1404,Z1404⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6380 u18 18),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7014 u6 6),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z671,Z5063,Z7812,Z671⟩,⟨(R u96 Z1557 96),Z5745,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z6616,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,Z7138,Z3158,Z3158⟩⟩,⟨⟨Z1036,Z5247,Z1036,Z1036⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5862,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2411 48),(R Z6742 u4 4),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,Z7365,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z289,Z3879,(R Z7566 u18 18),Z289⟩,⟨(R (R Z1306 u81 81) u121 121),Z5477,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2009,Z6149,Z2009,Z2009⟩,⟨(R u114 Z2777 114),(R Z6927 u6 6),(R u114 Z2777 114),(R u114 Z2777 114)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4910,Z7717,(R u74 (R Z509 u66 66) 74)⟩,⟨(R u32 Z1430 32),Z5660,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2191,Z6420,Z2191,Z2191⟩,⟨Z3018,(R Z7030 u6 6),Z3018,Z3018⟩⟩,⟨⟨(R Z771 u77 77),Z5101,Z7846,(R Z771 u77 77)⟩,⟨(R u96 Z1599 96),Z5771,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,Z6643,Z2312,Z2312⟩,⟨Z3222,Z7154,Z3222,Z3222⟩⟩,⟨⟨Z1138,Z5265,Z1138,Z1138⟩,⟨Z1851,Z5943,Z1851,Z1851⟩,⟨(R u48 Z2462 48),(R (R Z6795 u4 4) u18 18),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3540,Z7381,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z329,Z4746,Z7603,Z329⟩,⟨(R u74 Z1350 74),Z5538,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2027,Z6260,Z2027,Z2027⟩,⟨Z2823,(R Z6960 u6 6),Z2823,Z2823⟩⟩,⟨⟨Z542,Z4930,Z7771,Z542⟩,⟨(R u13 Z1476 13),Z5700,(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨Z2217,Z6506,Z2217,Z2217⟩,⟨Z3055,Z7067,Z3055,Z3055⟩⟩,⟨⟨(R u114 Z924 114),Z5146,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u32 Z1634 32),Z5800,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2347 u77 77),Z6686,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3255,(R Z7307 u18 18),Z3255,Z3255⟩⟩,⟨⟨(R u21 Z1163 21),Z5312,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6016 u4 4),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),(R Z6816 u4 4),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3618,(R Z7493 u18 18),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z4773,Z7619,(R (R Z379 u4 4) u6 6)⟩,⟨Z1381,Z5580,Z1381,Z1381⟩,⟨(R u112 Z2065 112),(R Z6352 u18 18),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2870,(R Z6989 u6 6),Z2870,Z2870⟩⟩,⟨⟨(R Z590 u4 4),Z4977,Z7790,(R Z590 u4 4)⟩,⟨Z1519,Z5722,Z1519,Z1519⟩,⟨Z2238,Z6582,Z2238,Z2238⟩,⟨Z3108,Z7101,Z3108,Z3108⟩⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5203,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R u96 Z1652 96),Z5832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R (R Z6722 u4 4) u6 6),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,Z7327,Z3335,Z3335⟩⟩,⟨⟨(R Z1200 u85 85),Z5389,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u34 Z1936 34),(R Z6058 u6 6),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2646,(R Z6857 u4 4),Z2646,Z2646⟩,⟨Z3713,(R Z7521 u18 18),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3859,(R Z7550 u18 18),(R u65 Z221 65)⟩,⟨Z1250,Z5441,Z1250,Z1250⟩,⟨Z1990,Z6120,Z1990,Z1990⟩,⟨Z2749,(R Z6896 u6 6),Z2749,Z2749⟩⟩,⟨⟨(R u74 Z486 74),Z4857,Z7705,(R u74 Z486 74)⟩,⟨Z1408,Z5629,Z1408,Z1408⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6388 u18 18),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R u114 Z2986 114),(R Z7018 u6 6),(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨(R u74 Z716 74),Z5067,Z7817,(R u74 Z716 74)⟩,⟨(R u96 Z1561 96),Z5749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z6623,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3176,Z7142,Z3176,Z3176⟩⟩,⟨⟨(R u21 Z1044 21),Z5252,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5866,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2431 112),(R Z6747 u4 4),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3460,Z7369,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3883,Z7582,(R Z296 u66 66)⟩,⟨(R (R Z1328 u10 10) u18 18),Z5487,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2015,Z6156,Z2015,Z2015⟩,⟨(R Z2784 u117 117),(R Z6931 u6 6),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z518,Z4915,Z7721,Z518⟩,⟨(R u96 Z1444 96),Z5671,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2198,Z6429,Z2198,Z2198⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7035 u6 6),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z775,Z5122,Z775,Z775⟩,⟨(R u96 Z1603 96),Z5779,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,Z6652,Z2326,Z2326⟩,⟨Z3228,Z7158,Z3228,Z3228⟩⟩,⟨⟨(R Z1142 u85 85),Z5280,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1863,(R Z5966 u4 4),Z1863,Z1863⟩,⟨(R u48 Z2467 48),(R (R Z6800 u4 4) u18 18),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3564,Z7385,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z336,Z4757,Z7607,Z336⟩,⟨Z1360,Z5543,Z1360,Z1360⟩,⟨(R u48 Z2032 48),Z6272,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6965 u6 6),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z550,Z4935,Z7775,Z550⟩,⟨(R u21 (R u13 Z1483 13) 21),Z5705,(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,⟨Z2224,Z6511,Z2224,Z2224⟩,⟨Z3075,(R Z7087 u18 18),Z3075,Z3075⟩⟩,⟨⟨Z941,Z5164,Z941,Z941⟩,⟨(R u32 Z1639 32),Z5810,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2351 48),Z6697,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3262,(R Z7313 u18 18),Z3262,Z3262⟩⟩,⟨⟨Z1180,Z5362,Z1180,Z1180⟩,⟨Z1906,(R Z6024 u4 4),Z1906,Z1906⟩,⟨(R u112 Z2484 112),(R Z6832 u4 4),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3656,(R Z7497 u18 18),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z385,Z4777,Z7624,Z385⟩,⟨Z1389,Z5585,Z1389,Z1389⟩,⟨(R u112 Z2073 112),(R Z6360 u18 18),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2887,(R Z7002 u6 6),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z595 74),Z5008,Z7800,(R u74 Z595 74)⟩,⟨(R u32 Z1523 32),Z5728,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2242,Z6588,Z2242,Z2242⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7105,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1017,Z5223,Z1017,Z1017⟩,⟨(R u96 Z1656 96),Z5837,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R (R Z6726 u4 4) u6 6),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3392,Z7331,Z3392,Z3392⟩⟩,⟨⟨(R u32 Z1212 32),Z5401,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1958,(R Z6072 u6 6),Z1958,Z1958⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6861 u4 4),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3724,(R Z7534 u18 18),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨Z275,Z3863,(R Z7556 u18 18),Z275⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5459,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1996,Z6133,Z1996,Z1996⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z6900 u6 6),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u74 Z492 74),Z4887,Z7709,(R u74 Z492 74)⟩,⟨Z1412,Z5647,Z1412,Z1412⟩,⟨(R Z2159 u10 10),(R Z6396 u18 18),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u114 Z2990 114),(R Z7022 u6 6),(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨(R u13 Z736 13),Z5071,Z7825,(R u13 Z736 13)⟩,⟨(R u32 Z1575 32),Z5757,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,⟨Z3184,Z7146,Z3184,Z3184⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z5257,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1818,Z5870,Z1818,Z1818⟩,⟨(R u112 Z2435 112),(R Z6771 u4 4),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3509,Z7373,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z308,Z4733,Z7586,Z308⟩,⟨(R u74 Z1336 74),Z5501,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2019,Z6164,Z2019,Z2019⟩,⟨Z2797,(R (R Z6951 u6 6) u18 18),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z4920,Z7726,(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1451 96),Z5684,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2204,Z6440,Z2204,Z2204⟩,⟨Z3044,Z7059,Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5138,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),Z5784,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2333,Z6664,Z2333,Z2333⟩,⟨Z3235,Z7162,Z3235,Z3235⟩⟩,⟨⟨(R Z1146 u85 85),Z5291,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z1867 u98 98),(R Z5996 u4 4),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u112 Z2472 112),(R (R Z6804 u4 4) u18 18),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3572,Z7390,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4761,Z7611,(R Z347 u67 67)⟩,⟨Z1369,Z5555,Z1369,Z1369⟩,⟨(R u48 Z2044 48),Z6280,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2841,(R Z6969 u6 6),Z2841,Z2841⟩⟩,⟨⟨(R Z559 u67 67),Z4960,Z7780,(R Z559 u67 67)⟩,⟨Z1499,Z5709,Z1499,Z1499⟩,⟨Z2229,Z6522,Z2229,Z2229⟩,⟨Z3081,(R Z7091 u18 18),Z3081,Z3081⟩⟩,⟨⟨Z967,Z5183,Z967,Z967⟩,⟨(R u96 Z1644 96),Z5814,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6708,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7317 u18 18),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1192,Z5372,Z1192,Z1192⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6037 u6 6),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u114 (R u113 Z2550 113) 114),(R Z6836 u4 4),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,⟨Z3679,(R Z7513 u18 18),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z392,Z4810,Z7628,Z392⟩,⟨Z1396,Z5603,Z1396,Z1396⟩,⟨Z2083,(R Z6370 u18 18),Z2083,Z2083⟩,⟨Z2946,(R Z7006 u6 6),Z2946,Z2946⟩⟩,⟨⟨Z616,Z5053,Z7804,Z616⟩,⟨(R u32 Z1533 32),Z5733,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z6597,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3134,Z7121,Z3134,Z3134⟩⟩,⟨⟨Z1022,Z5231,Z1022,Z1022⟩,⟨(R u34 (R u2 Z1725 2) 34),Z5848,(R u34 (R u2 Z1725 2) 34),(R u34 (R u2 Z1725 2) 34)⟩,⟨(R u48 Z2403 48),(R (R Z6730 u4 4) u6 6),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,Z7347,Z3397,Z3397⟩⟩,⟨⟨(R u32 Z1219 32),Z5410,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1970,(R Z6084 u6 6),Z1970,Z1970⟩,⟨(R u114 Z2666 114),(R Z6866 u4 4),(R u114 Z2666 114),(R u114 Z2666 114)⟩,⟨Z3761,(R Z7538 u18 18),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39207 ok39207)
