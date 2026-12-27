import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s22401 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043537106642709839900) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 666609719321985036) (lf 1417261) (lf 1417261)) (node (lf 14564368595) (lf 1071938082556788756) (lf 14564368595) (lf 14564368595)) (lf 2105599)) (node (node (lf 42333143965709) (lf 9150404802561591132190) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 945846087204503585) (lf 1499191) (lf 1499191)) (node (lf 137453853434066) (lf 9076743930354720194596) (lf 137453853434066) (lf 137453853434066)) (lf 3359023)) (node (node (lf 117108525703317) (lf 9298086849239174463532) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523341871) (lf 7748272096877392019464) (lf 8523341871) (lf 8523341871)) (lf 16577781959) (lf 3309943)) (node (node (lf 270367) (lf 9150566947541339553850) (lf 270367) (lf 270367)) (node (lf 22146662478) (lf 9076536751577721241612) (lf 22146662478) (lf 22146662478)) (lf 69827109511223) (lf 6420178589958019465240))) (node (node (node (lf 4764803079) (lf 8043618171436002656284) (lf 4764803079) (lf 4764803079)) (node (lf 11611185293) (lf 88520215674894) (lf 11611185293) (lf 11611185293)) (node (lf 65427317907527) (lf 9076689878363098628116) (lf 65427317907527) (lf 65427317907527)) (lf 3482023)) (node (node (lf 1171471) (lf 7896134291938117009438) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 1157555957258895398) (lf 8120639543) (lf 8120639543)) (node (lf 14832803997) (lf 9224317884044176670758) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 10256777044238889312262) (lf 8855401021365870575662) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564849) (lf 891787497707847688) (lf 1564849) (lf 1564849)) (lf 16174915757) (lf 3506557)) (node (node (lf 11544101029) (lf 9372081006510169096264) (lf 11544101029) (lf 11544101029)) (node (lf 114912858267791) (lf 9224443970540092112908) (lf 114912858267791) (lf 114912858267791)) (lf 9372063017957968232630) (lf 7379454317788934766616))) (node (node (node (lf 13745036271621) (lf 9150566931048665137180) (lf 13745036271621) (lf 13745036271621)) (node (lf 1450033) (lf 738671711406555156) (lf 1450033) (lf 1450033)) (node (lf 8120901719) (lf 1107975676205760534) (lf 8120901719) (lf 8120901719)) (lf 3178773)) (node (node (lf 1187857) (lf 7379472340983537303592) (lf 1187857) (lf 1187857)) (node (lf 16711622809) (lf 1157560358258262098) (lf 16711622809) (lf 16711622809)) (node (lf 14967038159) (lf 1108000964973756498) (lf 14967038159) (lf 14967038159)) (lf 3195219)) (node (node (lf 6107389983) (lf 8855337975369133785142) (lf 6107389983) (lf 6107389983)) (node (lf 1671368) (lf 7748524298456525225992) (lf 1671368) (lf 1671368)) (lf 132507192058063) (lf 7379409277394614468624)) (node (node (lf 819750800968704134) (lf 9371909876321398472788) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7583965201) (lf 1071934784021905422) (lf 7583965201) (lf 7583965201)) (lf 139105067229371) (lf 9150404799263056248856))) (node (node (node (lf 92919001391241) (lf 7379472335485979164702) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959873589) (lf 108862456250390) (lf 3959873589) (lf 3959873589)) (node (lf 1794139) (lf 1108016358136594454) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 15944596496389) (lf 7896161319033439420456) (lf 15944596496389) (lf 15944596496389)) (node (lf 12685107381) (lf 5239505895649074839560) (lf 12685107381) (lf 12685107381)) (lf 1810649) (lf 3473761)) (node (node (lf 990895282853224596) (lf 9372062982216054931510) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1035941177416278150) (lf 6051198665889813790732) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577880275) (lf 8043708236831480463376)) (node (node (lf 97318121808009) (lf 725156514947497992) (lf 97318121808009) (lf 97318121808009)) (node (lf 133605092925651) (lf 7748524301755060109326) (lf 133605092925651) (lf 133605092925651)) (lf 69827243729007) (lf 6346391615862070296604)))) (node (node (node (node (lf 1204363) (lf 7600842270470639566876) (lf 1204363) (lf 1204363)) (node (lf 11068316686594672459788) (lf 1157515273583230988) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14295916693) (lf 7748371182666264117268) (lf 14295916693) (lf 14295916693)) (lf 3162371)) (node (node (lf 9887797121270329483268) (lf 7822257243650597011486) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 65425170161687) (lf 141298250874916) (lf 65425170161687) (lf 65425170161687)) (node (lf 8389369947) (lf 1125990074984235044) (lf 8389369947) (lf 8389369947)) (lf 3277107)) (node (node (lf 954848893111279762) (lf 9372080991117006307372) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12819325087) (lf 9224011622776840503304) (lf 12819325087) (lf 12819325087)) (lf 8121098345) (lf 3473785)) (node (node (lf 1319071) (lf 9298239979323086733370) (lf 1319071) (lf 1319071)) (node (lf 1810637) (lf 747674510937079820) (lf 1810637) (lf 1810637)) (lf 1684412239320891446) (lf 7379409281792660979736))) (node (node (node (lf 2617434119) (lf 9371783744745506291740) (lf 2617434119) (lf 2617434119)) (node (lf 11879702695) (lf 747686058359308302) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215052822) (lf 9076743921558627172372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211529)) (node (node (lf 43433863553039) (lf 7896161313535881281566) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825541145) (lf 945864784204152902) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 9076870032243798425638) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 84628054252200188107210772) (lf 9372026949020989390894) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 1125974681820774408) (lf 1548465) (lf 1548465)) (lf 16107798700) (lf 3408255)) (node (node (lf 30239724216359) (lf 8855401038958056620110) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978771065200838) (lf 6124985643284297842702) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 13872528070710259417144) (lf 6641611576436974796824))) (node (node (node (lf 40133852209157) (lf 9372062967922403770396) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670225) (lf 1157533965818052628) (lf 3288670225) (lf 3288670225)) (node (lf 8120901705) (lf 91266444738582) (lf 8120901705) (lf 8120901705)) (lf 3326231)) (node (node (lf 82208726765350394861289480) (lf 7896026211044618059816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16845889723) (lf 141303216980072) (lf 16845889723) (lf 16845889723)) (node (lf 14966972575) (lf 1126035154961088616) (lf 14966972575) (lf 14966972575)) (lf 3342675)) (node (node (lf 155037179789342) (lf 8043708257722201391158) (lf 155037179789342) (lf 155037179789342)) (node (lf 47834058006599) (lf 945830695518486536) (lf 47834058006599) (lf 47834058006599)) (lf 1144046262788341966) (lf 8043492064049366286352)) (node (node (lf 1035927981531652230) (lf 9371927891819419615318) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027432137) (lf 7305649321597894688782) (lf 14027432137) (lf 14027432137)) (lf 1144052860663513274) (lf 7600959361861928157208))) (node (node (node (lf 756688309946753158) (lf 6862972508620426952734) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1482805) (lf 10805379094) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 7748380198661611896868) (lf 778331) (lf 778331)) (lf 3522847)) (node (node (lf 46730922074117) (lf 9371927866530652176424) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685058221) (lf 6124949611188743929864) (lf 12685058221) (lf 12685058221)) (lf 1777873) (lf 3211631)) (node (node (lf 2080563215) (lf 9150485882748046737466) (lf 2080563215) (lf 2080563215)) (node (lf 57729259986953) (lf 666609717644263436) (lf 57729259986953) (lf 57729259986953)) (lf 16309199029) (lf 9371927853336512643088)) (node (node (lf 828755251310133384) (lf 141296371154952) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1089990970954121427) (lf 9224263827654508593166) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 140204578889967) (lf 7379409283991684235292)))) (node (node (node (node (lf 2483101701) (lf 8043591149838238384156) (lf 2483101701) (lf 2483101701)) (node (lf 12684992677) (lf 1157540562351046668) (lf 12684992677) (lf 12684992677)) (node (lf 1745045) (lf 7305658332095684329492) (lf 1745045) (lf 1745045)) (lf 3260675)) (node (node (lf 95118293082253) (lf 9297996769550045495326) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954168998) (lf 1125990077601628196) (lf 104465954168998) (lf 104465954168998)) (node (lf 6241820701) (lf 7748524314949199642662) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 17044108140551) (lf 9297978763947629002798) (lf 17044108140551) (lf 17044108140551)) (node (lf 17114325175) (lf 7305577260705321746440) (lf 17114325175) (lf 17114325175)) (lf 8121032745) (lf 3244411)) (node (node (lf 1351717) (lf 9298122893429356281928) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 891789699013197836) (lf 7449747535) (lf 7449747535)) (lf 136905775440087) (lf 7895918115857467949080))) (node (node (node (lf 11208302727) (lf 8043708243428550230044) (lf 11208302727) (lf 11208302727)) (node (lf 11745419407) (lf 88520216346638) (lf 11745419407) (lf 11745419407)) (node (lf 135804653068487) (lf 9076870022348193775636) (lf 135804653068487) (lf 135804653068487)) (lf 3211535)) (node (node (lf 9961593105863934074886) (lf 9298122870339612098590) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416639145) (lf 1157555959406379078) (lf 12416639145) (lf 12416639145)) (node (lf 6376054863) (lf 8781596043866528170054) (lf 6376054863) (lf 6376054863)) (lf 3162443)) (node (node (lf 828750302635262088) (lf 9372026952319524274228) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515681) (lf 738665112659066888) (lf 1515681) (lf 1515681)) (lf 69826572574799) (lf 7895891089861657165840)) (node (node (lf 1324087980348203014) (lf 8855419053356566134862) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 5436465229) (lf 8781316789903305113614) (lf 5436465229) (lf 5436465229)) (lf 1153058410315055288) (lf 7895990173451506008088))) (node (node (node (lf 40134926082057) (lf 6715371534432717832222) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702673) (lf 1071945231933227028) (lf 11879702673) (lf 11879702673)) (node (lf 16711885015) (lf 945864778902454294) (lf 16711885015) (lf 16711885015)) (lf 3490073)) (node (node (lf 79724190736521) (lf 7379535391378320605224) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 141303753916520) (lf 4094124061) (lf 4094124061)) (lf 1056861) (lf 3490133)) (node (node (lf 6241361941) (lf 8855401025763917086774) (lf 6241361941) (lf 6241361941)) (node (lf 1468216364308684806) (lf 1125974681821446152) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 13577380161131920359472) (lf 8043564121643404345360)) (node (node (lf 57727112241189) (lf 9372026973210245202010) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027399313) (lf 9076536752677232869390) (lf 14027399313) (lf 14027399313)) (lf 2072701) (lf 7896161310237346398232))) (node (node (node (lf 900812294652559497) (lf 8043564129339985739806) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363464596172608667668) (lf 141303753916438) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1007707) (lf 9224119724561060380708) (lf 1007707) (lf 1007707)) (lf 3260711)) (node (node (lf 46732801122309) (lf 9372062974519473537064) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980091053) (lf 8781280757807751200776) (lf 16980091053) (lf 16980091053)) (lf 1712289) (lf 3342703)) (node (node (lf 6375858207) (lf 8043708259921224646714) (lf 6375858207) (lf 6375858207)) (node (lf 14564270279) (lf 738667307118805004) (lf 14564270279) (lf 14564270279)) (lf 16980287669) (lf 6420169582758764707864)) (node (node (lf 11745468555) (lf 891801246032773128) (lf 11745468555) (lf 11745468555)) (node (lf 1744981) (lf 9224317870850037137422) (lf 1744981) (lf 1744981)) (lf 9445881521099733975230) (lf 7895918118056491204636)))) (node (node (node (node (lf 1105927) (lf 9371765730346996776988) (lf 1105927) (lf 1105927)) (node (lf 1548461) (lf 1157555955514064908) (lf 1548461) (lf 1548461)) (node (lf 52232641470487) (lf 9076545763175022510100) (lf 52232641470487) (lf 52232641470487)) (lf 3326211)) (node (node (lf 918820095555379338) (lf 7896107270340352737310) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1515577) (lf 945847192018108454) (lf 1515577) (lf 1515577)) (node (lf 14832853205) (lf 9224263840848648126502) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 30238650327047) (lf 9150512897748741242926) (lf 30238650327047) (lf 30238650327047)) (node (lf 466993) (lf 9076464691784659927048) (lf 466993) (lf 466993)) (lf 62129453998121) (lf 3391869)) (node (node (lf 3557072901) (lf 9371927884122838220872) (lf 3557072901) (lf 3557072901)) (node (lf 7449862223) (lf 8781596011980690964492) (lf 7449862223) (lf 7449862223)) (lf 140204310192311) (lf 9297870665461944008728))) (node (node (node (lf 13356032135) (lf 8043744272225569259548) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 1157562552718147598) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108007568621101254) (lf 891802890870751254) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3440913)) (node (node (lf 7600842263877932630150) (lf 9298140884738121613342) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622745) (lf 115455700910113) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 1107994367903989830) (lf 14967070935) (lf 14967070935)) (lf 3293515)) (node (node (lf 7969822190145161560200) (lf 9150422830154240180278) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105505) (lf 7748380183268449107976) (lf 2105505) (lf 2105505)) (lf 1648386740367253582) (lf 7822122127965194256400)) (node (node (lf 127004935774343) (lf 9150666037728258162766) (lf 127004935774343) (lf 127004935774343)) (node (lf 7583965261) (lf 747675606019391502) (lf 7583965261) (lf 7583965261)) (lf 68727731871803) (lf 7600878297068635340824))) (node (node (node (lf 110510650499207) (lf 7822176178857304195102) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686381) (lf 90170758299670) (lf 16174686381) (lf 16174686381)) (node (lf 14564368537) (lf 1108000964973576214) (lf 14564368537) (lf 14564368537)) (lf 3277083)) (node (node (lf 7674638256168252833928) (lf 9297996775047603634216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107765) (lf 1108016361022341230) (lf 8389107765) (lf 8389107765)) (lf 1827033) (lf 3318163)) (node (node (lf 103914386137229) (lf 9150566945342316298294) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486189767) (lf 7748272099076415275020) (lf 127007486189767) (lf 127007486189767)) (lf 2023667) (lf 9297978747454954586128)) (node (node (lf 97318121824421) (lf 9298276037806919712880) (lf 97318121824421) (lf 97318121824421)) (node (lf 185823237144659) (lf 747675610448707598) (lf 185823237144659) (lf 185823237144659)) (lf 14020102025499227422780) (lf 9371909843336049639448))) (node (node (node (lf 1155085) (lf 7600878300367170224158) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 891802890870751265) (lf 12685058213) (lf 12685058213)) (node (lf 122060556427474) (lf 9076689887159191650340) (lf 122060556427474) (lf 122060556427474)) (lf 3391789)) (node (node (lf 99516339626131) (lf 9297978762848117375020) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228341791) (lf 639585915353808904) (lf 4228341791) (lf 4228341791)) (lf 860197) (lf 3482023)) (node (node (lf 122058542678175) (lf 8043744288718243676218) (lf 122058542678175) (lf 122058542678175)) (node (lf 181425459019852) (lf 7305649320498383061004) (lf 181425459019852) (lf 181425459019852)) (lf 138554707181748) (lf 7895909108658213191704)) (node (node (lf 12483674284) (lf 1071945231127920648) (lf 12483674284) (lf 12483674284)) (node (lf 12544200349672429731860) (lf 9224443971639603740686) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1056895) (lf 9297870667660967264284))))) (node (node (node (node (node (lf 17314136068) (lf 9371702679952213475356) (lf 17314136068) (lf 17314136068)) (node (lf 11068316686594672459788) (lf 1157506477490077708) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14832804051) (lf 1107966880112623636) (lf 14832804051) (lf 14832804051)) (lf 2105597)) (node (node (lf 42334217707533) (lf 9371765731446508404766) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691307031) (lf 945846092506480676) (lf 3691307031) (lf 3691307031)) (node (lf 1810525) (lf 9224317882944665042980) (lf 1810525) (lf 1810525)) (lf 3162419)) (node (node (lf 117110136316053) (lf 7896161321232462676012) (lf 117110136316053) (lf 117110136316053)) (node (lf 8523341855) (lf 639585920856735752) (lf 8523341855) (lf 8523341855)) (lf 16577781927) (lf 3408249)) (node (node (lf 270365) (lf 9298140900131284402234) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 9224110704167666089996) (lf 1679437) (lf 1679437)) (lf 66528440148023) (lf 6641539518842936737816))) (node (node (node (lf 1543626759) (lf 8855274910680699322396) (lf 1543626759) (lf 1543626759)) (node (lf 1433647) (lf 141296773808142) (lf 1433647) (lf 1433647)) (node (lf 65427317907479) (lf 9224263830953043476500) (lf 65427317907479) (lf 65427317907479)) (lf 3514795)) (node (node (lf 17043571204103) (lf 8043708244528061857822) (lf 17043571204103) (lf 17043571204103)) (node (lf 3825639465) (lf 1107976778603741222) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 1071947978162110502) (lf 16980353229) (lf 16980353229)) (lf 3211591)) (node (node (lf 10256777044239291965446) (lf 9150548926545760272430) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564833) (lf 74773770190856) (lf 1564833) (lf 1564833)) (lf 16980222125) (lf 3539325)) (node (node (lf 12080971941) (lf 9372081008709192351820) (lf 12080971941) (lf 12080971941)) (node (lf 131406606491847) (lf 9224479999337111142412) (lf 131406606491847) (lf 131406606491847)) (lf 9372063017957162926262) (lf 7600815246673852039192))) (node (node (node (lf 22541129293829) (lf 9298140883638609985564) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288719405) (lf 1157515274120101908) (lf 3288719405) (lf 3288719405)) (node (lf 5973385289) (lf 1125990074983677974) (lf 5973385289) (lf 5973385289)) (lf 3211543)) (node (node (lf 9346855575561) (lf 9371729708147047514152) (lf 9346855575561) (lf 9346855575561)) (node (lf 1531963) (lf 1126015366369067090) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 1126015363751673938) (lf 17114587351) (lf 17114587351)) (lf 3227987)) (node (node (lf 155035032076316) (lf 9150485880549023481910) (lf 155035032076316) (lf 155035032076316)) (node (lf 1736904) (lf 891787499989942280) (lf 1736904) (lf 1736904)) (lf 132507192058031) (lf 7526983229984559317008)) (node (node (lf 1035927981531660455) (lf 9372026969911710318676) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14027448525) (lf 1107963581577740302) (lf 14027448525) (lf 14027448525)) (lf 139105067032763) (lf 9371765728147973521432))) (node (node (node (lf 110511187435657) (lf 8043555122140730982430) (lf 110511187435657) (lf 110511187435657)) (node (lf 20535754804) (lf 141300532297750) (lf 20535754804) (lf 20535754804)) (node (lf 761947) (lf 1126030756914511894) (lf 761947) (lf 761947)) (lf 3473693)) (node (node (lf 29139004497941) (lf 9298122875837170237480) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685107373) (lf 5460866824533992112136) (lf 12685107373) (lf 12685107373)) (lf 1810641) (lf 3490145)) (node (node (lf 990895282853224588) (lf 9372080996614564446262) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1035945575462789254) (lf 6124985642184786214924) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16846315731) (lf 8043744265628499492880)) (node (node (lf 101716168319113) (lf 1157503178686709768) (lf 101716168319113) (lf 101716168319113)) (node (lf 118211795902611) (lf 891790798524825614) (lf 118211795902611) (lf 118211795902611)) (lf 115457138711704186634616894) (lf 6641539521041959993372)))) (node (node (node (node (lf 9799024774) (lf 7895990175650529263644) (lf 9799024774) (lf 9799024774)) (node (lf 11879686309) (lf 747686058225090572) (lf 11879686309) (lf 11879686309)) (node (lf 1777877) (lf 8781388850795878055956) (lf 1777877) (lf 1777877)) (lf 3195139)) (node (node (lf 9887797121271134789636) (lf 8043618172535514284062) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 65424633159703) (lf 1157555957124677668) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869853) (lf 9076870031144286797860) (lf 6241869853) (lf 6241869853)) (lf 3309875)) (node (node (lf 954862087250813074) (lf 7600878309163263246382) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 17114325179) (lf 666607513118081032) (lf 17114325179) (lf 17114325179)) (lf 7584161865) (lf 3506553)) (node (node (lf 1319069) (lf 9298276008120105762874) (lf 1319069) (lf 1319069)) (node (lf 14832738445) (lf 9076545758776975998988) (lf 14832738445) (lf 14832738445)) (lf 1684415537855774774) (lf 7526983234382605828120))) (node (node (node (lf 4764917767) (lf 7896107269240841109532) (lf 4764917767) (lf 4764917767)) (node (lf 16040468655) (lf 891801246435426318) (lf 16040468655) (lf 16040468655)) (node (lf 119311441748167) (lf 1071938082557460500) (lf 119311441748167) (lf 119311441748167)) (lf 3326217)) (node (node (lf 43432789794823) (lf 8043735266125826129950) (lf 43432789794823) (lf 43432789794823)) (node (lf 8120639529) (lf 108862456528966) (lf 8120639529) (lf 8120639529)) (node (lf 6376087639) (lf 9224443984833743274022) (lf 6376087639) (lf 6376087639)) (lf 3342663)) (node (node (lf 84628054252200188107210760) (lf 9372062977818008420398) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 6125057697579801018376) (lf 1548449) (lf 1548449)) (lf 16913105068) (lf 3539327)) (node (node (lf 30239321546759) (lf 9150548944137946316878) (lf 30239321546759) (lf 30239321546759)) (node (lf 999913480378695822) (lf 7305577264003856629774) (lf 999913480378695822) (lf 999913480378695822)) (lf 13872528070710259286072) (lf 6715398552731947221016))) (node (node (node (lf 22541666230281) (lf 9372080982320913285148) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703057) (lf 945844442366623764) (lf 7583703057) (lf 7583703057)) (node (lf 8120901657) (lf 1071947978161569814) (lf 8120901657) (lf 8120901657)) (lf 3408153)) (node (node (lf 82209907429036952849072140) (lf 8855256902879259574312) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 137451705696443) (lf 135247849914401) (lf 137451705696443) (lf 137451705696443)) (node (lf 778329) (lf 9224480053213180903534) (lf 778329) (lf 778329)) (lf 3375445)) (node (node (lf 1286173) (lf 9150512902146787754038) (lf 1286173) (lf 1286173)) (node (lf 43435608825863) (lf 8781596009781667708936) (lf 43435608825863) (lf 43435608825863)) (lf 1144046262788341934) (lf 6715371526736136437776)) (node (node (lf 1384489) (lf 9372026971011221946454) (lf 1384489) (lf 1384489)) (node (lf 16174948557) (lf 7748371179367729233934) (lf 16174948557) (lf 16174948557)) (lf 1144052860663316666) (lf 7896107267041817853976))) (node (node (node (lf 900803498022609030) (lf 7379481342685233922078) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825639461) (lf 17247830038) (lf 3825639461) (lf 3825639461)) (node (lf 8255135827) (lf 747687705076613156) (lf 8255135827) (lf 8255135827)) (lf 3178789)) (node (node (lf 46732801155093) (lf 9150666016837537234984) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685058205) (lf 7305541231908302716936) (lf 12685058205) (lf 12685058205)) (lf 2105561) (lf 3244399)) (node (node (lf 6375596055) (lf 9298059835337991585850) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039095304) (lf 8781316788803793485836) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 16980582613) (lf 9372026932528314974224)) (node (node (lf 828759099802173576) (lf 738678858701897736) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1089988771796639890) (lf 945833994053369870) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 140204578889951) (lf 7526983236581629083676)))) (node (node (node (node (lf 1409392645) (lf 7896026204447548293148) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 88520082128908) (lf 11611185293) (lf 11611185293)) (node (lf 1761367) (lf 7748380189865518874644) (lf 1761367) (lf 1761367)) (lf 3285391)) (node (node (lf 112711552868493) (lf 9371783745845017919518) (lf 112711552868493) (lf 112711552868493)) (node (lf 1107989974287311014) (lf 1157562554194542628) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8389369933) (lf 891803992664358950) (lf 8389369933) (lf 8389369933)) (lf 3350935)) (node (node (lf 30238650343447) (lf 9371846805035894243374) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226783) (lf 7748299118475156291592) (lf 12819226783) (lf 12819226783)) (lf 7047028777) (lf 3277179)) (node (node (lf 29139809902597) (lf 8855419050058031251528) (lf 29139809902597) (lf 29139809902597)) (node (lf 6375989319) (lf 9076689873965052117004) (lf 6375989319) (lf 6375989319)) (lf 136905775440055) (lf 8043492068447412797464))) (node (node (node (lf 13355786375) (lf 9298086840443081441308) (lf 13355786375) (lf 13355786375)) (node (lf 16040452263) (lf 141296774479886) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 9224443974938138624020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244303)) (node (node (lf 9961593105864873598982) (lf 9371909846634584522782) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416639129) (lf 1107994370789785670) (lf 12416639129) (lf 12416639129)) (node (lf 8523604055) (lf 9076743949046417866822) (lf 8523604055) (lf 8523604055)) (lf 3195211)) (node (node (lf 972865490711117960) (lf 9372080995515052818484) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 2105529) (lf 8781388844198808289288) (lf 2105529) (lf 2105529)) (lf 69826572574767) (lf 5829873768000938803216)) (node (node (lf 100617059377319) (lf 9150566958536455831630) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465225) (lf 9076464695083194810382) (lf 5436465225) (lf 5436465225)) (lf 2056315) (lf 8043564126041450856472))) (node (node (node (lf 79791760605864921497911300) (lf 6862945487022662680606) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16174686383) (lf 1107974028952256532) (lf 16174686383) (lf 16174686383)) (node (lf 14564384921) (lf 108858631045142) (lf 14564384921) (lf 14564384921)) (lf 3162395)) (node (node (lf 7674566190327676371080) (lf 8043618178033072422952) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107771) (lf 137447141605409) (lf 8389107771) (lf 8389107771)) (lf 729169) (lf 3539285)) (node (node (lf 6241361933) (lf 9150548930943806783542) (lf 6241361933) (lf 6241361933)) (node (lf 1468220762355195910) (lf 5460875833932270125068) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16175194321) (lf 7379517363785671557136)) (node (node (lf 57727649128487) (lf 9298276025712291807322) (lf 57727649128487) (lf 57727649128487)) (node (lf 16174948497) (lf 9224110705267177717774) (lf 16174948497) (lf 16174948497)) (lf 1711438235534573660) (lf 8043744270026546003992))) (node (node (node (lf 9597722763) (lf 6862999530218191224862) (lf 9597722763) (lf 9597722763)) (node (lf 101716973625493) (lf 137449758998550) (lf 101716973625493) (lf 101716973625493)) (node (lf 138003542139091) (lf 7748524313849688014884) (lf 138003542139091) (lf 138003542139091)) (lf 3309863)) (node (node (lf 10182981059645553156100) (lf 9372080988917983051816) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16980091037) (lf 9076428662987640897544) (lf 16980091037) (lf 16980091037)) (lf 9445732885817342951584) (lf 3408241)) (node (node (lf 86441664369572614550765582) (lf 9298086856935755857978) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490512009) (lf 1071933684510277644) (lf 13490512009) (lf 13490512009)) (lf 138555110080724) (lf 6715317487938654404632)) (node (node (lf 12550774923) (lf 945844441561317384) (lf 12550774923) (lf 12550774923)) (node (lf 48933972369429) (lf 1071934784022577166) (lf 48933972369429) (lf 48933972369429)) (lf 9445881521099197104318) (lf 8043492070646436053020)))) (node (node (node (node (lf 1006706695) (lf 7379535384781250838556) (lf 1006706695) (lf 1006706695)) (node (lf 1417357) (lf 1107974028415385612) (lf 1417357) (lf 1417357)) (node (lf 65426781003847) (lf 9224119715764967358484) (lf 65426781003847) (lf 65426781003847)) (lf 3350935)) (node (node (lf 918828891648401546) (lf 9150485867354883948574) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825655861) (lf 1157540564095877158) (lf 3825655861) (lf 3825655861)) (node (lf 14832853197) (lf 945847188192903206) (lf 14832853197) (lf 14832853197)) (lf 3473729)) (node (node (lf 47832447049751) (lf 9298086850338686091310) (lf 47832447049751) (lf 47832447049751)) (node (lf 96718788214909369626001440) (lf 9224038644374604775432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 66527500509225) (lf 3416479)) (node (node (lf 10773132750418941878276) (lf 9298239987019668127816) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 7449731087) (lf 9076743917160580661260) (lf 7449731087) (lf 7449731087)) (lf 135805189939383) (lf 9371657641756916432920))) (node (node (node (lf 891803995215036551) (lf 9298122869240100470812) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 131404458746023) (lf 88520618328084) (lf 131404458746023) (lf 131404458746023)) (node (lf 1777753) (lf 945846087204503574) (lf 1777753) (lf 1777753)) (lf 3457297)) (node (node (lf 7600842271574581174410) (lf 9371927861033094037534) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622837) (lf 141301337882706) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 1126008766681907270) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 3959676957) (lf 9297996782744185028662) (lf 3959676957) (lf 3959676957)) (node (lf 9445588753034933305504) (lf 747672311913824264) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1648379043718479918) (lf 8043483056850111528976)) (node (node (lf 100617059360903) (lf 9372026966613175435342) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436448785) (lf 891790796242731022) (lf 5436448785) (lf 5436448785)) (lf 69827243499579) (lf 7896026202248525037592))) (node (node (node (lf 92919001325703) (lf 7895963155152276619294) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653521) (lf 141298250317846) (lf 11879653521) (lf 11879653521)) (node (lf 16711885001) (lf 130849266532374) (lf 16711885001) (lf 16711885001)) (lf 3293467)) (node (node (lf 14161191059) (lf 9371783751342576058408) (lf 14161191059) (lf 14161191059)) (node (lf 4094009373) (lf 1157560360137310318) (lf 4094009373) (lf 4094009373)) (lf 1827025) (lf 3375457)) (node (node (lf 121506572181645) (lf 9298140897932261146678) (lf 121506572181645) (lf 121506572181645)) (node (lf 113812943986823) (lf 639588119879991308) (lf 113812943986823) (lf 113812943986823)) (lf 2056435) (lf 9371765723749927010320)) (node (node (lf 101716168335525) (lf 9372063014101892137072) (lf 101716168335525) (lf 101716168335525)) (node (lf 185823505580115) (lf 8781397854696597929998) (lf 185823505580115) (lf 185823505580115)) (lf 1711438235534327868) (lf 9372026936926361485336))) (node (node (node (lf 15944059559941) (lf 7896026205547059920926) (lf 15944059559941) (lf 15944059559941)) (node (lf 12685058197) (lf 891802896977936420) (lf 12685058197) (lf 12685058197)) (node (lf 1126021967399051474) (lf 9224263839749136498724) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3440941)) (node (node (lf 117108525670547) (lf 8043618180232095678508) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341883) (lf 6051171642093026263048) (lf 8523341883) (lf 8523341883)) (lf 16577847527) (lf 3211639)) (node (node (lf 999903581619609742) (lf 9298122885732774887482) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 181425459019852) (lf 7748371178268217606156) (lf 181425459019852) (lf 181425459019852)) (lf 138555109834932) (lf 8043483061248158040088)) (node (node (lf 11678351498) (lf 1107974028146950152) (lf 11678351498) (lf 11678351498)) (node (lf 1531272257522515988) (lf 738671705165316116) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1056893) (lf 9371657643955939688476))))) (node (node (node (node (node (lf 1138823) (lf 7895981168451274506268) (lf 1138823) (lf 1138823)) (node (lf 1351112876781576204) (lf 88520081457164) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1745107) (lf 6125057704176870785044) (lf 1745107) (lf 1745107)) (lf 2105593)) (node (node (lf 42333143932933) (lf 7527109338470707314718) (lf 42333143932933) (lf 42333143932933)) (node (lf 7986405415) (lf 1157540563961659428) (lf 7986405415) (lf 7986405415)) (node (lf 6241869909) (lf 1071946878650482724) (lf 6241869909) (lf 6241869909)) (lf 3195187)) (node (node (lf 117110136348821) (lf 9298122878036193493036) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325111) (lf 8781289765007005958152) (lf 12819325111) (lf 12819325111)) (lf 15503777959) (lf 3424633)) (node (node (lf 270361) (lf 9371927876426256826426) (lf 270361) (lf 270361)) (node (lf 1495245659191222284) (lf 7305658327697637818380) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 69826975031351) (lf 6715326495137909162008))) (node (node (node (lf 2617368583) (lf 9150422815860589019164) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 738678859104550926) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426780905495) (lf 945837292588253204) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 25840603766799) (lf 8855364983772758523934) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639449) (lf 1157560355305472038) (lf 3825639449) (lf 3825639449)) (node (lf 14832738461) (lf 1107976775717945382) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 1253401) (lf 9371909855430677545006) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 1071931485487022088) (lf 2105535) (lf 2105535)) (lf 16913400012) (lf 3359103)) (node (node (lf 12081004709) (lf 7896161339924160348238) (lf 12081004709) (lf 12081004709)) (node (lf 122609439662223) (lf 666610811652964366) (lf 122609439662223) (lf 122609439662223)) (lf 9372058511608756486326) (lf 7895963151853741735960))) (node (node (node (lf 40133315338245) (lf 9371927859933582409756) (lf 40133315338245) (lf 40133315338245)) (node (lf 3288719377) (lf 747686058761961492) (lf 3288719377) (lf 3288719377)) (node (lf 8120901717) (lf 891803990382395414) (lf 8120901717) (lf 8120901717)) (lf 3277079)) (node (node (lf 26939175854089) (lf 7379517376979811090472) (lf 26939175854089) (lf 26939175854089)) (node (lf 1007675) (lf 1157562557281550418) (lf 1007675) (lf 1007675)) (node (lf 14967038111) (lf 9076870056433054236754) (lf 14967038111) (lf 14967038111)) (lf 3277139)) (node (node (lf 155037179559964) (lf 9371846809433940754486) (lf 155037179559964) (lf 155037179559964)) (node (lf 1736908) (lf 9076689871766028861448) (lf 1736908) (lf 1736908)) (lf 132507191861423) (lf 7600770206279531741200)) (node (node (lf 1035923583082487942) (lf 9372081013107238862932) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027448521) (lf 1125977980355657742) (lf 14027448521) (lf 14027448521)) (lf 140204578660539) (lf 7600896311467144855576))) (node (node (node (lf 110512261177481) (lf 9297933719155262193694) (lf 110512261177481) (lf 110512261177481)) (node (lf 20535787572) (lf 115459526115350) (lf 20535787572) (lf 20535787572)) (node (lf 6376087635) (lf 1126035154961088534) (lf 6376087635) (lf 6376087635)) (lf 3490077)) (node (node (lf 46731190542357) (lf 8855419032465845207080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685107357) (lf 630578716099051528) (lf 12685107357) (lf 12685107357)) (lf 2105565) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 8043681238323460374586) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575865442438) (lf 7305577262904345001996) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16980533461) (lf 9298122862643030704144)) (node (node (lf 828759099802173604) (lf 725160912994074632) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 120410819158163) (lf 8781541969884674048014) (lf 120410819158163) (lf 120410819158163)) (lf 115457138711704186097745982) (lf 6715326497336932417564)))) (node (node (node (node (lf 872488965) (lf 9297942725255005323292) (lf 872488965) (lf 872488965)) (node (lf 11879686285) (lf 891801246301208588) (lf 11879686285) (lf 11879686285)) (node (lf 1810645) (lf 9076536755975767752724) (lf 1810645) (lf 1810645)) (lf 3219847)) (node (node (lf 95118293049483) (lf 8855274911780210950174) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802102669479) (lf 1157560355171254308) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 9224443983734231646244) (lf 6241820749) (lf 6241820749)) (lf 3326259)) (node (node (lf 954862087519248530) (lf 7896026214343152943150) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819292335) (lf 6051198663690790535176) (lf 12819292335) (lf 12819292335)) (lf 7584161833) (lf 3187075)) (node (node (lf 1319065) (lf 9372062984415078187066) (lf 1319065) (lf 1319065)) (node (lf 1679501) (lf 9224119711366920847372) (lf 1679501) (lf 1679501)) (lf 140204444672231) (lf 7600770210677578252312))) (node (node (node (lf 4765048839) (lf 8043699236229295472668) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221927) (lf 1157533965415399438) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609976631495) (lf 1107966880113295380) (lf 122609976631495) (lf 122609976631495)) (lf 3178765)) (node (node (lf 43433863667727) (lf 8043744273325080887326) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639513) (lf 141300532576326) (lf 8120639513) (lf 8120639513)) (node (lf 8523604059) (lf 9224480013630762303526) (lf 8523604059) (lf 8523604059)) (lf 3408201)) (node (node (lf 84628054252200188107194376) (lf 9371765743541136310324) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 7305649318299359805448) (lf 2105533) (lf 2105533)) (lf 138554572898476) (lf 5829855753602429288464)) (node (node (lf 1324083581899038726) (lf 9298122896727891165262) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1071978771065200782) (lf 7748299121773691174926) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 13872528070709319761976) (lf 6862972505321892069400))) (node (node (node (lf 40133852274697) (lf 6346436652957855711262) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702701) (lf 1157540562887917588) (lf 11879702701) (lf 11879702701)) (node (lf 14564384981) (lf 1107976775717404694) (lf 14564384981) (lf 14564384981)) (lf 3424537)) (node (node (lf 82209907429036952849072136) (lf 9150404808059149271080) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 135250735710312) (lf 4094124085) (lf 4094124085)) (lf 761945) (lf 3391829)) (node (node (lf 1946329101) (lf 7896161326730020814902) (lf 1946329101) (lf 1946329101)) (node (lf 47834057990151) (lf 1071931485487693832) (lf 47834057990151) (lf 47834057990151)) (lf 1144046262788145326) (lf 7379454313390888255504)) (node (node (lf 26940786663461) (lf 9372081014206750490710) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432081) (lf 738668411193950222) (lf 14027432081) (lf 14027432081)) (lf 1135045111048782010) (lf 7896134288639582126104))) (node (node (node (lf 900812294115631238) (lf 7600842271570151194654) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4094074917) (lf 130852689133590) (lf 4094074917) (lf 4094074917)) (node (lf 745555) (lf 8781397866791225835556) (lf 745555) (lf 745555)) (lf 3211559)) (node (node (lf 29139004465157) (lf 9298239969427482083368) (lf 29139004465157) (lf 29139004465157)) (node (lf 16980091061) (lf 7748263089678137262088) (lf 16980091061) (lf 16980091061)) (lf 1777825) (lf 3285391)) (node (node (lf 4228112399) (lf 9371846811632964010042) (lf 4228112399) (lf 4228112399)) (node (lf 12101532535098593320968) (lf 9076464693983683182604) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 16980582581) (lf 9372080975723843518480)) (node (node (lf 828759099802157192) (lf 747686057956655112) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1089990970819895442) (lf 8781596013080202592270) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 140204578889919) (lf 7600770212876601507868)))) (node (node (node (node (lf 2483134469) (lf 8043600157037493141532) (lf 2483134469) (lf 2483134469)) (node (lf 1417381) (lf 141296640262156) (lf 1417381) (lf 1417381)) (node (lf 48934106587159) (lf 747678908983590932) (lf 48934106587159) (lf 48934106587159)) (lf 3293443)) (node (node (lf 112711552966797) (lf 7527172388865490616350) (lf 112711552966797) (lf 112711552966797)) (node (lf 135252682408119) (lf 891803996489564198) (lf 135252682408119) (lf 135252682408119)) (node (lf 6241755165) (lf 8781541983078813581350) (lf 6241755165) (lf 6241755165)) (lf 3375425)) (node (node (lf 47830836387863) (lf 7896134300734210031662) (lf 47830836387863) (lf 47830836387863)) (node (lf 9371806279240076607646) (lf 666607518621007880) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 66528037642313) (lf 3309947)) (node (node (lf 3557105701) (lf 9150566955237920948296) (lf 3557105701) (lf 3557105701)) (node (lf 7449731143) (lf 9224263826554996965388) (lf 7449731143) (lf 7449731143)) (lf 136905775308983) (lf 8855148807692109463576))) (node (node (node (lf 11208351879) (lf 7896161312436369653788) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 1157555955648282638) (lf 16040583343) (lf 16040583343)) (node (lf 999917878962176198) (lf 9224480003735157653524) (lf 999917878962176198) (lf 999917878962176198)) (lf 3293455)) (node (node (lf 6420178585566483398790) (lf 8855419026968287068190) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16711622839) (lf 1157560357452955718) (lf 16711622839) (lf 16711622839)) (node (lf 8523604047) (lf 9224317901636362715206) (lf 8523604047) (lf 8523604047)) (lf 3244363)) (node (node (lf 972878685320454292) (lf 8043618185729653817398) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1450145) (lf 9076536749378697986056) (lf 1450145) (lf 1450145)) (lf 62129856700463) (lf 6862891436130552741904)) (node (node (lf 96218610196615) (lf 9298140911126400680014) (lf 96218610196615) (lf 96218610196615)) (node (lf 5436465169) (lf 9224038647673139658766) (lf 5436465169) (lf 5436465169)) (lf 69827377979483) (lf 7600869289869380583448))) (node (node (node (lf 79791760605869319544422404) (lf 7379454321087469649950) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879686313) (lf 1125988427461771284) (lf 11879686313) (lf 11879686313)) (node (lf 14564368585) (lf 1126008766681628694) (lf 14564368585) (lf 14564368585)) (lf 3195163)) (node (node (lf 7674638256168252850316) (lf 8855274917277769089064) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074925) (lf 137449758998632) (lf 4094074925) (lf 4094074925)) (lf 106390194915959185433296928) (lf 3359063)) (node (node (lf 6241624093) (lf 9371909859828724056118) (lf 6241624093) (lf 6241624093)) (node (lf 1468220762757849094) (lf 6051171644292049518604) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16175194289) (lf 7600878292670588829712)) (node (node (lf 57727112241161) (lf 9372063002007264231514) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 7305658328797149446158) (lf 1728595) (lf 1728595)) (lf 1711438235534573628) (lf 8855401009271242670104))) (node (node (node (lf 1155211) (lf 7379508364282998194206) (lf 1155211) (lf 1155211)) (node (lf 12416622757) (lf 141304022384662) (lf 12416622757) (lf 12416622757)) (node (lf 138003676356819) (lf 891802893152731172) (lf 138003676356819) (lf 138003676356819)) (lf 3326247)) (node (node (lf 99516071190675) (lf 7895990184446622285868) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 9224002615577585745928) (lf 1564735) (lf 1564735)) (lf 1990887) (lf 3441009)) (node (node (lf 104464343359630) (lf 9371873833230728282170) (lf 104464343359630) (lf 104464343359630)) (node (lf 14027399305) (lf 1107962482066112524) (lf 14027399305) (lf 14027399305)) (lf 138555110080692) (lf 6862891440528599253016)) (node (node (lf 12550791307) (lf 88519813693448) (lf 12550791307) (lf 12550791307)) (node (lf 51132995624981) (lf 1107963581578412046) (lf 51132995624981) (lf 51132995624981)) (lf 9445881518900173848766) (lf 8855148809891132719132)))) (node (node (node (node (lf 1543577607) (lf 7527109337371195686940) (lf 1543577607) (lf 1543577607)) (node (lf 11879686309) (lf 1125988426924900364) (lf 11879686309) (lf 11879686309)) (node (lf 47834326425623) (lf 7748524305053594992660) (lf 47834326425623) (lf 47834326425623)) (lf 3416479)) (node (node (lf 918828892453707914) (lf 9298059819944828796958) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825655849) (lf 91270270484518) (lf 3825655849) (lf 3825655849)) (node (lf 14832853149) (lf 8781596026274342125606) (lf 14832853149) (lf 14832853149)) (lf 3506497)) (node (node (lf 10256632915856673923078) (lf 9371873826633658515502) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564861) (lf 738665108095549448) (lf 1564861) (lf 1564861)) (lf 16980517069) (lf 3441021)) (node (node (lf 99517413531813) (lf 9372026963314640552008) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028197523471) (lf 1071933684510949388) (lf 61028197523471) (lf 61028197523471)) (lf 9372063017957968363734) (lf 6420223625954293252120))) (node (node (node (lf 1122313) (lf 9371909845535072895004) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 738671705165406228) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401685) (lf 90166933094422) (lf 5973401685) (lf 5973401685)) (lf 3490065)) (node (node (lf 7600842271574581174406) (lf 9372026940224896368670) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12416524441) (lf 1157555960211685458) (lf 12416524441) (lf 12416524441)) (node (lf 17114587355) (lf 9224444002425929318470) (lf 17114587355) (lf 17114587355)) (lf 3457357)) (node (node (lf 6107160605) (lf 7896107283534492270646) (lf 6107160605) (lf 6107160605)) (node (lf 14295867593) (lf 9076545756577952743432) (lf 14295867593) (lf 14295867593)) (lf 1648386740299874350) (lf 6715326490739862650896)) (node (node (lf 127005875364007) (lf 9372062995410194464846) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965257) (lf 945833992576483342) (lf 7583965257) (lf 7583965257)) (lf 1702428837122097210) (lf 8043600154838469885976))) (node (node (node (lf 110511187370119) (lf 9150341752166807830558) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174686377) (lf 91270269943830) (lf 16174686377) (lf 16174686377)) (node (lf 14564270233) (lf 135247849914390) (lf 14564270233) (lf 14564270233)) (lf 3326235)) (node (node (lf 14094074003) (lf 9371846801737359360040) (lf 14094074003) (lf 14094074003)) (node (lf 8389107757) (lf 1157562559160598638) (lf 8389107757) (lf 8389107757)) (lf 2105567) (lf 3408225)) (node (node (lf 846764701413179532) (lf 9150666024534118629430) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 127008023060679) (lf 9076437672385918910476) (lf 127008023060679) (lf 127008023060679)) (lf 1990867) (lf 7600896307069098344464)) (node (node (lf 92919941079177) (lf 9372081028500401651824) (lf 92919941079177) (lf 92919941079177)) (node (lf 185823505596499) (lf 9076545759876487626766) (lf 185823505596499) (lf 185823505596499)) (lf 2072827) (lf 9372080980121890029592))) (node (node (node (lf 42332338626565) (lf 8043600158137004769310) (lf 42332338626565) (lf 42332338626565)) (node (lf 12148056213) (lf 891802894830452772) (lf 12148056213) (lf 12148056213)) (node (lf 137453853442267) (lf 945846088681275428) (lf 137453853442267) (lf 137453853442267)) (lf 3457325)) (node (node (lf 117110136283283) (lf 7896134299634698403884) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341879) (lf 6124958618387998687240) (lf 8523341879) (lf 8523341879)) (lf 16040911047) (lf 3252619)) (node (node (lf 999903581619609742) (lf 9371909862027747311674) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 22146564172) (lf 738667311682322444) (lf 22146564172) (lf 22146564172)) (lf 2023543) (lf 6198817661073102192664)) (node (node (lf 12483657866) (lf 725157614727577612) (lf 12483657866) (lf 12483657866)) (node (lf 1531274456545771540) (lf 945837291111366676) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 1056889) (lf 7379454319987958022172))))) (node (node (node (node (node (lf 1204359) (lf 8043555121041219354652) (lf 1204359) (lf 1204359)) (node (lf 1351112876580175884) (lf 738678858970333196) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 14295916693) (lf 7305649324896429572116) (lf 14295916693) (lf 14295916693)) (lf 2105585)) (node (node (lf 9887797112474236461060) (lf 7600896314765679738910) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7986405399) (lf 90170758856740) (lf 7986405399) (lf 7986405399)) (node (lf 6241869901) (lf 1107975676206317604) (lf 6241869901) (lf 6241869901)) (lf 3227955)) (node (node (lf 810733705035423890) (lf 9372026947921477763116) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819325103) (lf 9076437670186895654920) (lf 12819325103) (lf 12819325103)) (lf 1108016365720617126) (lf 3449251)) (node (node (lf 270353) (lf 9150666026733141884986) (lf 270353) (lf 270353)) (node (lf 1712333) (lf 7748380185467472363532) (lf 1712333) (lf 1712333)) (lf 1684415537923153974) (lf 6862900447727854010392))) (node (node (node (lf 4764852231) (lf 9297996768450533867548) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567662002214) (lf 1157515273717448718) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 103367511432038939215151126) (lf 8781596016378737475604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707)) (node (node (lf 43432789811215) (lf 9371873817837565493278) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120639541) (lf 1157562554328760358) (lf 8120639541) (lf 8120639541)) (node (lf 16980353181) (lf 1125991174495862822) (lf 16980353181) (lf 16980353181)) (lf 3260743)) (node (node (lf 13745439023113) (lf 9371927869829187059758) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 1107960283042856968) (lf 1548473) (lf 1548473)) (lf 16913399980) (lf 3383707)) (node (node (lf 1368103) (lf 8043744299713359953998) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 6051198666989325418510) (lf 131405532684431) (lf 131405532684431)) (lf 2039929) (lf 7895981166252251250712))) (node (node (node (lf 22541666164741) (lf 9372026939125384740892) (lf 22541666164741) (lf 22541666164741)) (node (lf 3288702993) (lf 891801246838079508) (lf 3288702993) (lf 3288702993)) (node (lf 5973385241) (lf 945847186716147734) (lf 5973385241) (lf 5973385241)) (lf 3293463)) (node (node (lf 44531361898505) (lf 7600878305864728363048) (lf 44531361898505) (lf 44531361898505)) (node (lf 16845873339) (lf 130852689133672) (lf 16845873339) (lf 16845873339)) (node (lf 17114587343) (lf 1126030756914511976) (lf 17114587343) (lf 17114587343)) (lf 3293523)) (node (node (lf 155037179789340) (lf 7896134305132256542774) (lf 155037179789340) (lf 155037179789340)) (node (lf 1630279) (lf 9224263824355973709832) (lf 1630279) (lf 1630279)) (lf 131407143362735) (lf 7895918111459421437968)) (node (node (lf 1035927981128999046) (lf 9298140915524447191126) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16174948559) (lf 6125057700878335901710) (lf 16174948559) (lf 16174948559)) (lf 1144052860663513306) (lf 8043618169236979400728))) (node (node (node (lf 110512261243017) (lf 6715398556030482104350) (lf 110512261243017) (lf 110512261243017)) (node (lf 20535787574) (lf 6979592214) (lf 20535787574) (lf 20535787574)) (node (lf 6376087635) (lf 7305658340891777351716) (lf 6376087635) (lf 6376087635)) (lf 3522845)) (node (node (lf 29138736029701) (lf 9298140890235679752232) (lf 29138736029701) (lf 29138736029701)) (node (lf 16980091067) (lf 6051162634893771505672) (lf 16980091067) (lf 16980091067)) (lf 1810593) (lf 3539297)) (node (node (lf 1302559) (lf 8855337977568157040698) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7748299120674179547148) (lf 1646665) (lf 1646665)) (lf 16980533429) (lf 9371909838938003128336)) (node (node (lf 792726454291169416) (lf 88519813021704) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 133605361377491) (lf 9076689875064563744782) (lf 133605361377491) (lf 133605361377491)) (lf 115457138711701987074490430) (lf 6862900449926877265948)))) (node (node (node (node (lf 1409359877) (lf 6862999529118679597084) (lf 1409359877) (lf 1409359877)) (node (lf 1450157) (lf 945844441829752844) (lf 1450157) (lf 1450157)) (node (lf 14832803989) (lf 9224110708565712601108) (lf 14832803989) (lf 14832803989)) (lf 3227907)) (node (node (lf 112710479093899) (lf 9150422816960100646942) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802505322663) (lf 1125990074983677985) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369941) (lf 9224480012531250675748) (lf 8389369941) (lf 8389369941)) (lf 3391797)) (node (node (lf 954862087519273109) (lf 9150404811357684154414) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819292319) (lf 6124985639985762959368) (lf 12819292319) (lf 12819292319)) (lf 8121032777) (lf 3219847)) (node (node (lf 1319057) (lf 7896161336625625464904) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 7748524300655548481548) (lf 1695823) (lf 1695823)) (lf 140204444672183) (lf 7822131139562495524888))) (node (node (node (lf 9597689991) (lf 7896134290838605381660) (lf 9597689991) (lf 9597689991)) (node (lf 12819226791) (lf 945844441963970574) (lf 12819226791) (lf 12819226791)) (node (lf 135804116164807) (lf 1125981278891212820) (lf 135804116164807) (lf 135804116164807)) (lf 3326221)) (node (node (lf 9961593097067841052678) (lf 8855401012569777553438) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416639157) (lf 1071965573770756166) (lf 12416639157) (lf 12416639157)) (node (lf 6376087583) (lf 945864780378947654) (lf 6376087583) (lf 6376087583)) (lf 3457353)) (node (node (lf 101715094446217) (lf 8043618184630142189620) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515697) (lf 7748371176069194350600) (lf 1515697) (lf 1515697)) (lf 1957999) (lf 6715299469142098378768)) (node (node (lf 1324087979945549830) (lf 9371909873022863589454) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 8781650092566125265038) (lf 666610817155891214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16712130777) (lf 7379481339386699038744))) (node (node (node (lf 40134926016521) (lf 6641584558137745408030) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702697) (lf 141297177133076) (lf 11879702697) (lf 11879702697)) (node (lf 14564384969) (lf 1125991174495322134) (lf 14564384969) (lf 14564384969)) (lf 3473689)) (node (node (lf 82209907429036952849055752) (lf 9371765736944066543656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 135248588226664) (lf 4094124077) (lf 4094124077)) (lf 761937) (lf 3424597)) (node (node (lf 4093878293) (lf 9371900852629469298742) (lf 4093878293) (lf 4093878293)) (node (lf 1468220762757857351) (lf 1107960283043528712) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 1144045712428351662) (lf 6715398548333900709904)) (node (node (lf 22542605918217) (lf 9298239996915272777818) (lf 22542605918217) (lf 22542605918217)) (node (lf 16174948553) (lf 8781388847497343172622) (lf 16174948553) (lf 16174948553)) (lf 1144052310303523002) (lf 8043708241229526974488))) (node (node (node (lf 900812294652502150) (lf 7895990176750040891422) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3557072917) (lf 141303216979990) (lf 3557072917) (lf 3557072917)) (node (lf 8255135827) (lf 9076545771971115532324) (lf 8255135827) (lf 8255135827)) (lf 3227943)) (node (node (lf 46732801187861) (lf 9372026945722454507560) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 630578721601978376) (lf 12684992669) (lf 12684992669)) (lf 2105553) (lf 3309935)) (node (node (lf 6375596047) (lf 8043699252721969889338) (lf 6375596047) (lf 6375596047)) (node (lf 14027399367) (lf 9224038646573628030988) (lf 14027399367) (lf 14027399367)) (lf 16711852213) (lf 5829873772398985314328)) (node (node (lf 12550791341) (lf 1157516372826439688) (lf 12550791341) (lf 12550791341)) (node (lf 1089990970954113170) (lf 9076743918260092289038) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 140204578824415) (lf 7822131141761518780444)))) (node (node (node (node (lf 2483200005) (lf 9297978754052024352796) (lf 2483200005) (lf 2483200005)) (node (lf 12684992653) (lf 1071945231396356108) (lf 12684992653) (lf 12684992653)) (node (lf 65427317907539) (lf 8781397857995132813332) (lf 65427317907539) (lf 65427317907539)) (lf 3318163)) (node (node (lf 774704907479523466) (lf 7822320294045380313118) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1107989974287311014) (lf 1157533967026012198) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8389369885) (lf 9076689888258703278118) (lf 8389369885) (lf 8389369885)) (lf 3408193)) (node (node (lf 47832447000599) (lf 8043708253324154880046) (lf 47832447000599) (lf 47832447000599)) (node (lf 1056829) (lf 8781316786604770230280) (lf 1056829) (lf 1056829)) (lf 66528037642281) (lf 3375485)) (node (node (lf 2751766533) (lf 9298140907827865796680) (lf 2751766533) (lf 2751766533)) (node (lf 5302181903) (lf 945832894541742092) (lf 5302181903) (lf 5302181903)) (lf 135805995245751) (lf 9150296712871999160344))) (node (node (node (lf 13355835527) (lf 8043735265026314502172) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 1157560353694859278) (lf 16040452239) (lf 16040452239)) (node (lf 1108007568621101266) (lf 747687700647411734) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3408145)) (node (node (lf 7600770206283894702214) (lf 9150566932148176764958) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622761) (lf 1157562556476244038) (lf 12416622761) (lf 12416622761)) (node (lf 8523603999) (lf 1071965570348154950) (lf 8523603999) (lf 8523603999)) (lf 3260747)) (node (node (lf 972878685320454280) (lf 8855274924974350483510) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105521) (lf 9224110701968642834440) (lf 2105521) (lf 2105521)) (lf 69826438094895) (lf 7600761199080276983824)) (node (node (lf 100616656707719) (lf 9371927887421373104206) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436448841) (lf 738668406630432782) (lf 5436448841) (lf 5436448841)) (lf 69827377979451) (lf 7379517368183718068248))) (node (node (node (lf 92918464454791) (lf 7527028273677414498334) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686289) (lf 1157562553120800788) (lf 11879686289) (lf 11879686289)) (node (lf 16711885013) (lf 115455700910102) (lf 16711885013) (lf 16711885013)) (lf 3244315)) (node (node (lf 7674638256168252850312) (lf 9150422822457658785832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074909) (lf 141304022384744) (lf 4094074909) (lf 4094074909)) (lf 1827037) (lf 3424599)) (node (node (lf 85837127663781805736230924) (lf 8855419040162426601526) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 7305550241306580729868) (lf 118211393167559) (lf 118211393167559)) (lf 1153054011731607728) (lf 7896026197850478526480)) (node (node (lf 57727112224777) (lf 9372081016405773746266) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 7748380186566983991310) (lf 50033618231379) (lf 50033618231379)) (lf 14020102025499227422780) (lf 9298122867041077215256))) (node (node (node (lf 1171595) (lf 7379517371482252951582) (lf 1171595) (lf 1171595)) (node (lf 12416622741) (lf 747687708901818404) (lf 12416622741) (lf 12416622741)) (node (lf 1126021967399051474) (lf 8781541981979301953572) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375405)) (node (node (lf 117108257235091) (lf 9297942734051098345516) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341815) (lf 5460875831733246869512) (lf 4228341815) (lf 4228341815)) (lf 1982694) (lf 3457393)) (node (node (lf 122056529404046) (lf 8043735281518988918842) (lf 122056529404046) (lf 122056529404046)) (node (lf 972891882211819656) (lf 6125057699778824273932) (lf 972891882211819656) (lf 972891882211819656)) (lf 136355683926196) (lf 7600761203478323494936)) (node (node (lf 102266259734666) (lf 141296371826696) (lf 102266259734666) (lf 102266259734666)) (node (lf 12544200349672429731860) (lf 1125977980356329486) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2105473) (lf 9150296715071022415900)))) (node (node (node (node (lf 2617319431) (lf 7822257242551085383708) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 725160913396727822) (lf 12684992677) (lf 12684992677)) (node (lf 65426781003799) (lf 891794097059708948) (lf 65426781003799) (lf 65426781003799)) (lf 3449251)) (node (node (lf 918828892453732493) (lf 8043699237328807100446) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825655833) (lf 141298385092646) (lf 3825655833) (lf 3825655833)) (node (lf 14832804045) (lf 9076743931454231822374) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 10256777031044749778950) (lf 7896161322331974303790) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1564857) (lf 747672307484508168) (lf 1564857) (lf 1564857)) (lf 16980517037) (lf 3473789)) (node (node (lf 98967590600869) (lf 9372062992111659581512) (lf 98967590600869) (lf 98967590600869)) (node (lf 131405666967751) (lf 1125976880844701708) (lf 131405666967751) (lf 131405666967751)) (lf 9372063017957968363702) (lf 6715371531134182948888))) (node (node (node (lf 22541129293831) (lf 8855419025868775440412) (lf 22541129293831) (lf 22541129293831)) (node (lf 8781505959783715618958) (lf 738678859507204116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973401673) (lf 1071946878649925654) (lf 5973401673) (lf 5973401673)) (lf 3522833)) (node (node (lf 7600842271574514024582) (lf 9372080983420424912926) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711622825) (lf 1108000967859552338) (lf 16711622825) (lf 16711622825)) (node (lf 14967070879) (lf 1071972167417921618) (lf 14967070879) (lf 14967070879)) (lf 3490125)) (node (node (lf 6107389981) (lf 8043681236124437119030) (lf 6107389981) (lf 6107389981)) (node (lf 14228750536) (lf 9224119709167897591816) (lf 14228750536) (lf 14228750536)) (lf 140203907735783) (lf 6862900443329807499280)) (node (node (lf 127005338427527) (lf 9298122900026426048596) (lf 127005338427527) (lf 127005338427527)) (node (lf 5436416017) (lf 78072305074190) (lf 5436416017) (lf 5436416017)) (lf 1702429936633724986) (lf 8855256894083166552088))) (node (node (node (lf 110512261111943) (lf 6862963501421172195358) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686353) (lf 141298384551958) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 137447141605398) (lf 16711884953) (lf 16711884953)) (lf 3391773)) (node (node (lf 1220629) (lf 7896134297435675148328) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 1157562559697469558) (lf 8389107741) (lf 8389107741)) (lf 1826977) (lf 3440993)) (node (node (lf 990879889489035404) (lf 9372026953419035902006) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127007083520135) (lf 666609712141336588) (lf 127007083520135) (lf 127007083520135)) (lf 16846348531) (lf 8043618164838932889616)) (node (node (lf 97318121824393) (lf 9372081032898448162936) (lf 97318121824393) (lf 97318121824393)) (node (lf 120410953392339) (lf 9224119712466432475150) (lf 120410953392339) (lf 120410953392339)) (lf 2089087) (lf 6198817663272125448220))) (node (node (node (lf 24740957921293) (lf 8855256897381701435422) (lf 24740957921293) (lf 24740957921293)) (node (lf 846777897163456660) (lf 1157533966891794468) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 137453719216338) (lf 8781596025174830497828) (lf 137453719216338) (lf 137453719216338)) (lf 3506477)) (node (node (lf 99516339658901) (lf 8043708252224643252268) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243487) (lf 7305550239107557474312) (lf 4228243487) (lf 4228243487)) (lf 16040911015) (lf 3277175)) (node (node (lf 1318945) (lf 8855419042361449857082) (lf 1318945) (lf 1318945)) (node (lf 22146662476) (lf 8781388846397831544844) (lf 22146662476) (lf 22146662476)) (lf 69827109511255) (lf 6346391613663047041048)) (node (node (lf 12483674250) (lf 725160913262510092) (lf 12483674250) (lf 12483674250)) (node (lf 1531274456747122708) (lf 81370839957524) (lf 1531274456747122708) (lf 1531274456747122708)) (lf 1056881) (lf 7895963154052764991516))))))
set_option maxRecDepth 524288 in
private def p22401 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4401e8d6b05e20c7c6c78d3d033e1df43c482b70f060b5c33081db0d7a2d82330c78305ae052c35e8b62833f001c15c82bd0566367442988511b22067c5bb8661038d34f60a58d3d0efa0adc0838b6103b62d8a69ec33102960ae415e82b31b3a214c42a8851109e117416b8133021a3644426833d1a7a215a6c8c1a316ee07bc0e18661850e140c5c042f19ad619140b480450082010c06280c7030e003c0068011007a1ecc17883210cc236443be87891b261dfc6d882db1b6635726cbc2db01fa35763c784911ab9364e0048d93033a2e0c6cb8b769b2705a46c887890012364c5b78b631b2f0b2411781fe9b271e0c16b814b0d7b043c19e878b092a055c33186210d7a0e12330c03d002200340078187018a01040228d6b0f66052c0b487c50f1219843bf8d9705b636b45008db30f1e12446c94db3867a15c42954dad829604243bf82db1b5934f624a8d5c8cc3010401e87b302d2010c008800d001e35ac3e2877d029619840ce8d9916c1198601e80410f6605a4008800d001e061c0638043008a35ac062864505e21f140a58001020e1e0c5b78b63045e0b244358787015204fc1308d3c85e305a43308d910efa0bc46d7cdaf0efd36c60d281ec9b5f0b6c3c48dab840619f4310866302ae124424a8dab0f1d0bc66c8814b14121e0c16b8da505e21e642fd849702ae199431187210bad36965048da504aa0cec10a8a069b4b280c6cac411021d36460c68da48cc3052c330877d1b2a1dfc16d8d971b5e280c5b089ff16c607646c8833a9b5f0b6c3c4814b021236b6101867d0c42198c0ab84951b570cf43c54d97820e06945b04d9584aa28240838a0316c227fc108833a94130954174819d1412281c19d4661829636046ca843b08b2117422f845310c2226444b889b05b612442fe81570cbe198430e861f0dba1b3c20a83f69ad7365c060814b001235aa6d2c1311b02369407a845d05ae21d2548ca9115260cea6d4c18d1b0213ac19d4da7833a07b26d2c18d0262360407a80f708ba117c43a889711360a9c248815704e219846d0c7070d21365e322814b02d201140208043018202840078011007a01d404b80990426365c18f8d8f1b421df400582b70562041c3c28c0f180a0a1c0dc8c0d1b47157c27b4da18662052c15c82bd10aa1174099833d0219365e0a580c100ea025c109820d0f661f146cb4d95831a365409847b3814206240ba87ad027e1eca3e2cd8108b21f126cfc2610f09367615c82bd0566213c13088509b37141427b4d99882204226cbc1ed0ef936560c68d8109d6116422e810d10aa0ba412a833a9b27055c33086650c3e188c367872107fe175c22287990ada1e5a6c8c2ed0f32125c6ae47cf831a04c23d9c323014205dc18984d9097e13246c087b301521f3a6c7c18902e936366c087c588ba0d0a3d6c323014205dc184831309b213246c087c501521eb26c5c853057a1e1a6c4c189031a1df26c3c1db034521ae43581370f0136161ee8d319a62190a69ec11d1a7a190a6c1c38306fd04de0c6845d026d36060c681369aff0f6c6bec37f1af734bc3614d798cb635de36c8714883310643524d7599ae1aca6b9c4fd09ed35c605986338cde106637e8632882b106420a84d49adf13ec27b4d6d8d461834359837c8b4b17a427d85a49ad70e3404c4d6989fa32122f3c5f90bcd359e18d86f70df21a6a322c1690082010c00082830c89359611081a48c27052432c86130d6e0e026b1c6c30e231bf43884d61871a027a6afc0750426025a322c11d0c8a184c33881ae8dab1c9c36a4d5d82ae198c310867d0411356e13e81a491af1bb432248d589de0ce419b809301a92346303860511ae234428a88d49a1715846854d479a8e0d426acc6d90d51183e0098d290006183c32b4d57801600bc0f54d5582ce05226a9c0030c2f185c30a4d5199d60d4230dc61b0ce9353e33a83551a9b186c3554d4b82d2052405986550c631c3c3184d079a0e06c26a4c1ad1a8f1aa436c86729a8b0f6c6a1c3f1068935061a88367068134fe3518d3d8c1a1acc1c0495d8c0e181428c851b12b934ee69983549a73106c69bc3551a6b0f74699c6a31a631c3c3604d2f8dfa1ad267bc6030c0233dc696c55b0b8d34ae14282669a371b0c1ed470d8c0e180c68d46538ca6190638686409a5305340a34d278a12257a692c2851a47106c6894d2184ca34441ed46c78db21b1a68fc1ef0a4d347637686c49a3708542934cf799ee345a68cc6070c0a18044b0895d0a62252a68bc4e509ba11e268ac02d035d344e1ee82671a231b1c36c868a9a1f009411281b09a1b1c3c3424d0b8c0a180419983250522167a684c3e5001503ce0a6801301e533de2b18cf69a0f19b4306868504cd34161418a709a07036c681466b8e1a19aa316c70d0c59340e203810c9a03181430184090ae51a26376868899ff0dfc67ec0030d6a183e37e860e99f703440178073017133e62c2892a937b160c4de4cf78c0a180c6734cf580e633ba679c38119e31b6435c4cef806e002a676c38106aa33ae66f86b299d31814300842f0b39339e202857299cb01cc671c02f00153386039800a99bf1c3c3514cdd88da2af266dc9b70a6626c266cc029005a298a66bc70f0cd933561ca835499a7181c30082330a9533461a983670685333e01681b0999b0cdc19981b303c9) (ReplayFast.packedGroup 6 0x129404a8162823b067c18e8169008200f4008800d001e061c06380c500860114060813102ea1dbc0c58783023a0584241849d0942129425387930cc21e3a08ec03d002200340078187018e03140218041008a05a4060813102ea067c3c183210efa36c40cf831d02d2010401e8011001a003c0c380c7018a010c02280c1026205d43b7818b09b61e3c08e81630906127425284a70f2619863c587990cfe17ec37185b90bae1c7430f86cf08da0ff208ec169008205d401e8011001a003c0c380c7018a010c02280c10262136c3c78789033e198443580a90f1a0f14192876f031600040ad80950f16123433f86e305861c943cd83150bf20a0408e86430c1a19540a284ad07ee1e4422784c109e50fde21e83d709aa0fdc366c6dd0e361b32392c3111b3d1b8e17a80010f0e050c182830b0caa1e143cd860d053617e4321831b023e1a7421e84b30d7f188c37184d48cc30c1c33087868cff12340cf82f502ea00f4008800d001e061c06380c5008601040228169018204c40008317059a1e1c0a1830506160c1c32a87850f3621ac30680a90c86047c21e84b30b0a135436d86270e4a178c238861289b7067c192831d02d2010401e8011001a003c0c380c7018a010c02280c1026205d43b7818b0f121df405084a108aa03ec0b1808d0016136c161866110d602a43c683c50d2213cc0db84c7062919861868d9e89b700f4008800d001e061c06380c5008601040228169018204c40ba878908aa067c3c3830710d60c3e054878d078a0d6c1bb419f82d2010401e8011001a003c0c380c7018a010c02280c1026205d43b7818b0efa067c175866102c2128425284a7061e1e2c3cc877f05ba136a330c169008200f4008800d001e061c06380c500860114060813102ea1dbc0cf82eb03161e243be80a101f204143c7830f0efe198419d824f10d602a43c6867f070a1e2c25286bf02c50e1624683848d7f0f14047800b06b60ddc26c83aa8d230d6c01d467f8082010c3be876f05d6062c19d824f00220034082830f0efe0b743cc84a702c619ee03a81fa8cc3180c30287990f2e123c16e844507fe082436787070cf50c3e50480950689067e01e8011001a003c0c380c7018a010c020804502d2030409881750efa1dbc3c1819f061e19840c581610676129425382550f161e643bf82d909b50c3e0b48041007a0044006800f030e031c0628043008a030409881750efa1dbc187866186520bbc6d844db89260e1610483850cfe1b9435f430f830e03140208169018200f4008800d001e031c0218045026205d43c1819f0ede062c3c4877d0676095412e824f0efe1e5443582d50bfe02a43c684db061e058c24184a70f3208242ed867d0df21c7a187c18b02b60c3a26dc5ff05aa00340088001095212ec26384c10f261e6c3c883010a66136c08e86430c1a19540a185bb04061794229867689b70a6c2c2831b0bce132634a84538e4e1c92187c3c50f0613cc21d844f08b611543c8879702161e3c15380db05e2121423c8792833f003c00880010bee180430186050f361e643cb82d9054e09c4347861d0d2e0c6c17d82fd0286047432a81778e1e190a0bac03d002200340078187018e03140218041008a05a40608131014206240ba8177061e0c4c3d6831d09ae136426d84c9033e05840b1869104c2114c3b886610f3a02a43d147718f5e02a43e446618642198235ec46d1905198608280f9007a198404783448d231eac05487b88cc3002c322c1eb00720dda229c7a901521ed20cfc77101521dda098c0a1031a04c46c0843b09b21384275845908ba117c229817710aa226444b889b0fd217f407f8875054e067c178848d091e225444e82f30676058c17a809510c20b54138831b0d1e1c6c34b42f18bfa0ffc366861d0dba1c0c26a84230b55067e12a886105aa09c4348861f0cf6080a060c1690082010c050819f0b66030418f83271b1e0bc43be82b705621e0c3c282610596362a178c327063e0af46ce82cb10a503060cf864502d201140208043018a061c007800d002200f43d987c50efa1e24060866114062d8450089ff16c60764178833b0d7a1e0c0ce877f05b636aa35ec2f505ae1af43c7849102ae197c30e869706360a6c15387850f2e0a3c69ec45b0b611af616b82f508aa0cf43c5849502ae197c30e869706360a6c15387850f2e0a3c2d842f184220bc40d24661801e0034008803d0cc20c840f686bd029606743bf8d971b311af60a58d948cc3003c00680110cc228246d746618296003c0068011020e043c06d83f10cc21af45bd82c508de0f6c0a48a438d86195e37e86568d7b08440d24661829636946d740c1807a01043d98169008a0044006800f0086067c3e2877d018a198419086bd03da03040c381690f661f143be87890296067404f877f067a0b6c6ae46bd807a0104021877d064235940f64661807a01043d980450f12010c3be814b0182003c0088661148634f435e82e91ac134f669e82f185c20bc269ec5b302963644084834501b60e2c1658d3c9b23052c19e8d6b80ea026269ec47f0f0e04fc3c94a438296357a330c041008a1e24021877d0182003c008803d1abe198435e832903d91af651f8a43067609546b04661820e043c004833d01310bc61628786833f19140a58169008a010402180c5018e061c050800f001a)) (q (ReplayFast.packedGroup 6 0x1952047c6010c0e1dac02d87db11de023c379804b09de13ac1bb8007000a181c30084dd06720c9409980371376278c0be80a71179023e30086070ed623bc124805b0fb6012c30289db055a112c0c280790bee00bc0198031011e033c31c861f0c9a1c1409586d10afa16aa047c6010c0e13bc04747a3806e00bc01a84ef09d60cdc19981eb06ee1bca368c6070c0213ac26e8333064a10e414b89cb022e0252296c6230da1023e26e83b5075626ea02dc33706660cb4192805b1b51023630186070119016e30386010c0a276c03a808f0016016c02e878f005e03de37b88bd01eb29ac0b48a32811f0ce419984eb026a180c30280f701ea15ea046c08f011a14b23cec6e50ca103f607e800a8f370b7c0ab472581b60faa37bc6070c021bdc28a87248def181c30086f713391e6619b83331b4d1a0628b86808f2f181c30185268c43188431d478f89ba0ce419281788f17002c01783768c1b18343674785825a0db40ab46fb8e1e1bea3c1c3d91a22098a3bfc333064a0a423bbc02d0ee306bc3adc6710e4f1a2413147258a3623ba37bc51711b91bd62c189ca8de7181c302860113b61f6c477899d0a3601444fb46e39a0a2a92366c6050c0603ec07c857a8d8b10441a246af8b0629c2348c2cb03fd1a3e199832d082209fa340c04b13ed19fe2778339066e027c04e807301ad191627784eb066e0ccc02f86448cab00e40f54643850a33dc56f45c3850a02521b6c65f0e36192a18cc6210ded05962d6836d0e121be43574101866e0ccc6ab40958c0218144b086070c06149432a809501be170c300860512c2181c4af860312c617dc2778339066e040440c8183092e0b7c33a85db06320aac15687190e42233c3e1861d0c461bcc332855102ae0ef41e08079128a1d6c03380d88203025406f86070c06149429385c30c0218144b0895f0bee05942d687030e0a1c2c30e861f0c461c6437a865102021f0c0c2812d007a190c3ad867784960f042a841018c0618044b185f7020203fc4a7892d091e0b642ed4165855a0a9c3e180ff1259025630386030a4a149c30084e506720cb433b8819012a059233bc5c30c0218144b0860712be180c4b185f709d60ce4199849705be176c33a871906320aac156861d119e1f0c37981390aa2019c1de89448ceb0b7c24b85ad0bb61c0c330c71b0e3119562228449129e0cf44a2464389de0ce419b809301b1189e30186050aba339a306c7070e39170e300860512c2181c69345a195ae11ac55d459f89d60ce41998134899301dc005449d865a0c9467b82ca890b2adc1ca8adc89070f7422ac0030d8a1bb4308444188f2171a1fbc6070c0618042a484f50b910e1627e836486b719d46a68352864f0a0c683431d88d60f6a18bc6070c06149218ac49d02c50c3e43c80a910cd0bd626e83aa85e30c9426e817a85ab11341a142b389aa1b341ff410585d6062c250810502c10a6617282898316058208ec30d0239089e2ad84f6836f1a8c1a9419f8932126c1a241758d2e0c6a0adc4c90635050e2ac859e82670d6c00541318b4213d42d1411f8c4a1b9a08ec1b30521031e6868642818b187c38240c1808a010402180c5018e061c050800f000205a4060811d063e0c9c1988d8f02661dbc3be82b705620afc3c187850f2e17f413081430caa1834321811f02620584241849d09421e4c3c784ab07ed04c60c380c7018a010c020804502d2030408e80a1063e363c099877d057e1e5c0008011001e0adc3c182b10f0a09840a186550c1a190c08f8441053204c40c380c7018a010c020804502d2030408e80a1063e363c099877d057e1e5c15b87830f121dbc19883270532003c01e800105aa0b64166877f0f32362c0a184db094e19543c581630c1a0234321811f0882056c3c7848d05e1056e22a80fb001607bc187878082670cc41938299001e004401e800105720af415982c10fbe2154428884f10ba1174099810110b2111409882d5059a21340a184db0caa215c306848d0c860bc408f41318bfa09c4347861d0d2e1c0c18d82890b5504760608169008a010402180c5018e061c007800d002200f409881750ede062c0cf831d023a058425084a50689047608e819f06420c740b48041007a0044006800f030e031c0628043008a030409881750ede062c3be81050f1e369c3bf81b70f160e1416e815b0f32129c0b1415b836e00f4008800d008201140078187018e03140218169018204c40ba876f0efa067c190811d1b4e056c082878f0f1612343bf8001062e0b3c16e878702861e6418583070caa1e6c435860d0152190c3c6811f09660fdc3c984bb0b8611f20dbc169008200f4008800d001e061c06380c500860114060813102ea1dbc3be819f063a0c8408e8da70efe04143c780f905ea062c3c480a1094a0f240b1808f0016198433f878d06b61a440d381b7036a21ac24282c3062a080c2638677075e189c2978681044d121600780010f0e050c18586550f3618342fc8643090a047a33fc321015221ac0da81ea8cc300f4008800d001e061c06380c5008601040228169018204c40ba876f023a03e40cf831d031612940b1808f00161df41908da70efe04143c787890142000418b82cf0f0e050c18583070caa1e6c435860d0152190c3c6811f06b61216259866109761e4c24283f68cc30f241d544db8316) (q (ReplayFast.packedGroup 6 0xdb630186010c0a277c1b587dd08960dcc01e862703060bfc02b85f709d613745278abb0b5a0394382870b138a1c1c372833d0dbe19444d1812b0772125420a843513990dae1b9803d0c4e060c30186010c0a277c02b85f700c6019c3b688f304960f0428b8abb155a0a9c56885a90ab21c142b98707067a18e44d18081019d0a9e301860109d613742be841b086627320a1c6030c02212c17f860513be015c2fb833909d60ccc13482a70af60dac3ee8139007a05940a189a082cb0ef428a844902c90dae302860305fe18044ef805701c6142452742ff88221814301857309ba15742ac86030c020ce419282ff02f222fa048c18305be024217fc6030c0218144ef84eb09ba0ccc1928437052a273404a8583023629c2048c49701221e6a17ac37306810a86372866482db156427b406199ee0c9419682cb09ca0cb419c81630c020bd4030878f01ef0a8407b816c85eb180c300855b0b91018627284dd00c211ec2ae86050c0634242b9406180ee0182150c7fb108a050441442498c4a19a20b6c985027a224a030c0610f2d03266b3855080c30ce4277833701aa1394196816300ae1814301860109ba0ccc0f980c9042a189c0f284790b96080c030816d1092145c401420386e601b20b6c4e509ba11e419c82f10c02018407b80f980ae1814300898d0a2e236a07bc13f027622ea064c4dd09de07c407b83ad066e0ccc2828361038a0dcc10a81ec80c31374272847709de0cdc19c80d50c0228544fb8a3315762b5c061846b0ed1016e54f828515a1015e303860109ca0ce4196805700b6058c423405b8c02181c030805b1385024633286230e42176a02dc6070c0213ac27284dd06720ccc1928179117a04f44e8847900b61f6c203813480c3180c300860713ba0b7c24b860513b617dc27584e509ba0ce41998325088a05e445e813d13a211f423c85b307aa175c38e861f0d9e0fe406f80e500c1023619983250522140c14a4061826a1f6a02dc6010c0e0c9426e805b067205e445e84eb022a044c4e5809507be10dc2cd806080f3187c36783fe80c3165c27b405f805e132202dc6070c02016c30e87190c06277416f84970bee176a02dc6010c0e060c02b860513b613bc19c83370c96016c3ed844b055a04ac094803d01ca03644e1876b009a050c4ce405b8c02181c02d89310e0618144ed860309d60ce41998325026a040c4e1844500be0a8404a82950ab215ca02fc339066613ac09a83250c02181430389db0bee16ac2be8295012a080c2ae8d0080b7192c30086070c0a276c02d87db00be11144e184eb06720ccc208813480bf1804303860513b6192c02d87db09d60ce4199805f01be04d202fc6010c0a181c4ed82a70bee1c0c2d585ad0c96016c3ed826900be180c302857b06720ccc2758139007a15f436e86ad0c02181c4ee84970306276c2fb84dd080a293418b833d133a1bdc030876b077e13541b58417068e10cc4e5405f8c06181413484110af5016e15381830896038c09440578c06180430389dd0c0a276c03c805b0fb6061422582ad00be24c404680570191023630186010c0e277430289db00be24c43c788bd00b61f6c156844b00f217dc19983250226025414a857d0b561c0c30e865f011a015c423408d830a125c071879a80af015c2728339065a058404686cd0015017e02b805f01f213bc0b684eb01220ddc28281c70c0a180c1998325052a15642b98143867a0c5a048c0f900ae016c03481430c4e03e430086070f1e22f427284dd034202444238479027a2742103c1850f0905b602b805b00de1bca07cc0f904fa050e30086070f1e22f402d87db0c0a180c19983250d1e189c2b98559052a0254089820281f31804303878f117a016c3ed8333065a09fc0c8819d120e03e404a811302da189c10186050c02050a101c6010c0a181c4ed84eb09ba29c421b86f4837315742b9416d8c02181c3c788bd00b61f6c04a811300be18144ed860309d6137427a85050a0615cc20284330d5e272a07cc6030c02181c4ee82dd0f1e22f402f860513b6016c3ed82ad030a01e42fb81b312520bfc121831b0d2e187433c82028193211c24b80e30f360db4094408f8d320c6a02fc05b00be180430387db0c0e180426e833906660c940bc88bd02260a4404a405f811e0cdc19280c900ae181c3008a5f1446137419c817d117a01d430289db00b61f6c156844b030a17dc199803d0256002c325864d0c3a187c33c869900be296c0b680f9063607340f288ee81f3180c300860713ba0ccc19682df05b2211c49880f904fd032602b86010c0a181c4ed805b0fb60ab4225818500f20cdc19980a1011e00f4068812b0ed601a4326861f03ca18e410980c9048e241a047c9e914be181c3008337066629ac0f5808e81ef181c30084fd0a95023e0ea88ee80bf180430380790c0627740c88213120e0b74103405780be016c3d186010c0a181c4ed84ef09ba0ce419b832501ae016402b817d01ed017e30086070ed6023c0dc805f133a0efc018803d066e0ccc0f281910c02181c02d87db030a01e430189dd0426241c16e82470406033c33c871b0c6d06e604784ef066e0ccc12486d103d606e417a86548da3001c00280350201195604786010c0e1dac4dd8655125215340548a35072a28b232ac6070c020cdc19281b50a9208fa124c3370666) (ReplayFast.packedGroup 6 0x23a2080c08d089214041928333052613f40f9832d0d2e14c406d82cb0c7207fc04a82230d1e2a9c56f8a5714ea00a430b81b1020219cc33683590db21c3c68c86150c8e1a142bf80030242039c131453189fa140434b8601065a0c941658531154e2a9454d82c50bc211bc4c24531865a0c9416584fd0a021a5c19982930c0e18142cf8ad715be2b142368285012a25644ab85310a2a25241ac893e8b3f14041928333052611c431c8603012a167c2db895a8d2f0c941998293065a2b745508adb050a0b2c347c2c50b3d1a0604a86050c0611ac4ad89590b6e15fc68946798c0e180c02b89cf0b6e25fa046ccf7011919a630386031a3d193e3018601135a26bc2da89a68b37180c300859b01ea25f42da897a8bb3181c3008adb15820e5423585d8890b1214327465f99fa0e02327caa715be2b14016846d1a7118ee2f085be8c6f11c41c045d999b6245a2cdc6030c0217644bc408d8caa197c046859a8c2f0cdc199867e8b9711bc162897f0b5314244c0459b8c0a180427584dd0c9d02360468ab7152e07cc1968325059607fc162822314c63364193413195420a0c5374101954e2b5c33c863a811b18143008101011a04c228cc1b107c7000c30b8672820307cc1968325059607fc11184fb09ea1814301859b0cd218dc1f18aa702022a7a1f1c325065a0b2c33c84f50c0a180c1418a6b02030b1408083e30ae504060f98605020216a446885cb0a32145c4b4467f8e1a079233cc28314e918de19683250596181c3028679154e2a7c16286368cf3104c0f981ff044600b40d886730db21aa466a466995ba2a84537802d058a0c9a32fc65f0a0d199613485748b870c94199829315622adc55a85c3152d14f62f086fd0dd614f232fc3250caa07cc19682370d21195651984f90e1a289a2c1c6070c02160c48a46518446341a327c08d086a04c231ec9470b0226aa311c0370c4518e631e8a5f050e1b8a2e5c6390c0e18142e585b711a2261c28d89668b97181c30286030b9518e6302860100ae1bdc31c8519133d19362df8d6307b9170e2f085c28c9700ac212864586aa18fe00186a30e1e182a0dbc70f036d18ee30386050c7625744a08517128518f614286e280b72a7c556805b005a341a31dc6070c0a232c4668515118918e630286010dee23c231bc9370a1224e2312c5e10a79188e0f9800a86d71814300836a8b0726bc29989a886d70dac2c185810afe24322c1c6010c0a0dac04a85831249187e38786e88c3b0ccc192829300b602522fbc4f9152117664e385b71391175e20983548b972764476851b133516a60f984ef09d61e2a2cfc603012a24d42da893a81eb16ec2dc80f48b2f181430080570a1a14244784565892a26dc2db89b48aa31b6435c853588e20dfa24ac6030c0225c44ba85b512e5119e38783670d460d42224c4e509ba11f2222c4ef09ba13fc28283a8882f11c456e41f58c4e2b120f9c1f50c0213d430185c903e61e5a0fac07709de181c301860109ba07d427e83ab0a9a07c429341f589ca137423e833900ee0bc403a833709de035419281f5082e0e6c1cb8add156211c4282823f0847108c3a480ad0ea1108e05380a910e1105e3008337064a28d451c839508e228b42828501047e28dc2f080570a6a249a0fac4dd00ee13bc1d684e508fa0ce4178832d00ea058c19b80d50c0618040fa8a19146a2b7423889b5106226dc3b088a30b6e01fc052897111fe07bc48b41f589ca137423e833900ee0bc4196807502c60cdc27780d503ea28e43cb81f103e6105c211875d02761cda211c417014a202409e8916882f181c30088a7114a14cc43641f588e2181c3018601136226d44db85330b6e245c0fa8970882b0fc41ed43d38aca13da1dec25701a90ee629d837d19e21bba1b6c4bd0be90dae4878cf9124504be097810a86b70f4c12f80d685ff0f0c1d542ab8792126c27942a785be17620abc18305b601fc0ab417d8bf6123c2ed416586b606ba0b0c23103fd04b6280812c828701d4005412d8ac233a2095c6e50c79032e12583c1019503d617f833909ca0cb40b082ff0c06180430289df00ae0ce427783370286167c3ee80f502ca04b44d080d90c8a1db434088f281eb180c300860513be050c425805706721374192802f02fa22fc09589a10a2a03d2096c6010c060bfc0a1859f0fba0014425833909de13ac19b816513420ddc096803701ae02620b2c6010c060bfc2cf87dd0c0a277c15680570bee14540b28a4f024e29aa0a1c6010c06189c0a189a100ae180c300860513be145455d84e509ba11e423689d68287189c3008603028624cc425818305fe18144ef80570bee0ce427784eb09ca1374199812b02720ddc3ee8061055a112c09689a30cfe0ee424a879911e6145c55d85ad0e0a1c1c36f84d508ce11e44eb412d8c4e0bfc30286030c02139426e833d138a15cc072855b149a295c23b846b13ad04ae30186010c0a277c09582ab055a23cc03387dc82570dcc01e862705fe180c300860513be015c2fb84eb09ba0dac3ee844b06da145c47980650eda092c1e0812d0b5615f421989cd0256268c19e89c501ca29341538a488257060c24a8081019e18fc31d86a10df21b9c32784d5084604aa096c0570782092c30186010c0a277c22581830e0a1c2c38386e50c721944067812d010203944d1833d1389)))) (q (q (ReplayFast.packedGroup 6 0x1a7e27e82268d3b1a5c1a9469b86fa1a661b3867d87060d020dbc1b70be903c6013867c81d3000407880e9018f098c06381208d2b0dcc349c03300d51a3613386818cee1aea33fc46d07b919f61cb835489ab0c6426a46758bf619d208ec2b1023919a60158668854f17ec15345ad8bfa16b22f1c5f90bc517962fc85e48b5717f42d545d58bf61752067c187019d04a60c281288bb717ec2ed45d38bf6174a333c6a10ccd182e349860a8cef1a4c346465d8d261972324c6930c9118be349862e8c571a4c315465b8db2196a32cc6f90cf9195638386d68c9f1c1c36746478dda1962314c70f0c51135637084d48c331b7c26a46158dba1352308c6db09a90c6e34e831a8c131a6c18d40038c12000a305c619000517d630580028a93181c04686010a9103360c380cc82e706040b942ff89760bfa1b6c60106d90ef63028d3c85b3063c1de417d85b205f2065c187019517ce2ff8676862b062c18a40d9831e0362069c18f01a5035e0c780d681ab063c06a415f8316057a0aec18b02b9058e0c5816282f306240bc45578c0e155a09cc18d027104d60c681348be318042fa45b18c0a16c20bdc18902f5176630085f28b9718042f845c380ea1a021adc18f06b5136e17784da8b4713fc669411f8636135408f869e8b2f1a5418d458586361a8434f458389fa0e9c01b83648a9b01cc068809a890b0dfc1ed83831a85111620d83af88d60a4e1c08d7b07b90596016816480b7016c55684f90d3106ce03b8231006a02fa0b0c07702c1016e34883af00b619fc04684ef09ba0ea414984450366168c1ca856515ae28e4013854d06fa0e0c18b41b3875e13bc33f84dd0752016c1498445072a06cc300860309ca10ce23c8d2c836713ac26e84330c0e181456f8ad70b2e12144d585831352145c0d988de888b016c1d782930cfe023456e85650cfe2b6c2228abd0b0a28d4013865519ba34da2c2c67f011a01dc118849503fe0a0466e82c30c8d0a4e277867f09ba0ea404684eb06660c945508aa5154e0e541498485086615962b184f6890b161430286010c290ebe2b285b30cfe13bc27284dd075212141ca847d075d16a60138cec8b4702341998325052a12522cdc5bf1aee1ae22b2c67f159219fc2d9860509ca1374196832508fa0b2c20b82c50b5219e22a6c6070c0a1acc38786a306a2143c28589b8893b18440014495846200d40e4405b834e016c0468d0b0b450ebe24a80f5075d12162d9864e875f180c300856480b7189c02d43398aba13da178c077017d016e24e81a70cfe33dc2e182f10446016c24284dd09ca33dc23d81a7064a0ccc14986070c0a1a3c14285cb15810bc626e84e508f613ac219867f0c020ce4277832d03fe01dc03a83af05e212140b185d90b3615342f080f68d331c3453f469799be1a12348c08d02d9168e04686050c0213ac26e8333064a0a4421a85a28cff023430086070a9613bc2a484dd046e0eaa336cd71036118d636c86348cd310941aa466588de0f7231ec0330015161630286010b0a26f404a45858afe16144a546238062002a02dcad7058a016a2a3c1d5035d0236313808c8883242c3028601123a160448c43f78dda1bfa0f9c6ed0e2502360f9808d01420fdc2828325066e13f411f81ff09ea180c300832d0c460b2a1fbc4dd0c0213d430183f709ca11021fbc3f70a0618f42cb854709ba13bc04680a109fe0ebc301860109ca11ec32a84710ac918f61fb81f30a8e07fc0de84eb09ba140c21984ff09ca11ec26e84ef011a02841d786050c02166c32a8adf0c2b18f44d7454d888a2b6a054c0a9015a1d1a2a3c4dd07ee140c277808d014213fc1d786070c06139423d86550a9a347c27584dd0866180c3008547123a246c48b85b50b2d153626e84e508f613ac21986070c0a180411185470b2e11c44d989b1136e15fc2998ada8a8f160c30a8adc87ef13d430186010c4607cc04680a1064a0cdc1fb84fb047e15340ff43f78a0e07cc1fb849d03fe151c30084f50c0617242cb808d0cca0c94199829309ca137419b847b0d1e19fc3344597956e165c56f466988e214c42c28ab5058a0e5c24a454d865a0b2a1fbc66d064a0ccc14984eb09ba10cc272854d0a8e12741fb8669154e11ec2cd466989d61374219832506660a4c336854d0a8e12741fb832506660a4c04680a10672139426e847b05e2166c32186688c9f0cb419282ca8a9b0234303860106d6153455a8aa515a20e3c013864e8cd3023405081f3067213bc19b890d10f6151c4a380a70eae03543348681843607f2334c669121919b60f98223093a07fa332caad15a2106c55d465587360e5c558464f8c0e1814490892306aa145c6a4461589ca137423d864e8b2f106c56244459562106c55e408d89ea18143018601011a13fc28286150b92171c1618461088a28b451a839507021ad437e86870b2d191e56d8ab11a462af2222c08d006a08c40f9833909ba0c942228179017d188e68b85c68c2b195404681f3065a0c941188690811b13d43018601011a171c3138d168b2f199413241018bc22a8455e82850d010236080808d03e618542cb86468c2b0234080850103e633bc51b45978c2a02340808337066617843118a330e1a07942cb464799de28e230bc4f915191856080808d09fa07cc6778a348b3f13e454545318c0a180402b89d50a2e) (ReplayFast.packedGroup 6 0xfc3fd449f807e127a239c03f08e50aae01f82aa89e700fc279433b807e0cea1a7c41b069d13be2ab825309d7083c0fd44e5807e07ec0e281c9041e0ac419d44dd804e0d42109c213117111de09e88268893072c0d1444186061792219c4b70606047a20bc7f102261de21f3c7e5022a1dca1f0c4530bc90dae3f08863027e217a19bc6210cc50cce2388d3e865b10941458164864b214446481150f3d0c5e20383448427260c09d8842840701d404d41f580ee07ea0f8c039038d06d60b38223017d066e2f0864c81f3008c6a540f58b6a224a04ac367011b0e5c01380899aa20df202dc03906c5015e10981a0807f015c046803f0c0e181419b83330e1a168c0f285130a1e142c475405780b6022404683a71466168c54f80250e1a0cdc19981e515120e3c02b82230c0e180c18b8527070623541be86b319ae06b442480330405023602d808d007e0d9c02b836b06c61374303860309ca1c340da84f70a4e07bc67b80f9012a2a2407a83e708ed025602d805706d6023467b84f709f22b2404a855915a103e619b8333065a0c942fb8ad6811300fc1b38057011a15241b5836080c307740d0403f80c2189c55d808d00b61c3418b8797044e2a241c1838d04022b5c50a83e108d600541b980f906fe27dc13486b10d7618b4335860b011200fc0cd41b58e1a016c02b808d09de137419b833303ca07b42d18231036a0dcc0fa40618d22180c30084e509ba07c41ea843300c107d61d6836080c3018438684f9152507c60308cf703e904ce0e587c881f318143018317067a15ea07ac59f01e90186220805700b601843cb81f10266002c2a4836a81eb03e407a853080c3015c30386031a3e16cc22480070e1a016c02b83370666170c03084eb0b3e079466685a30d1e2b6c2c084170a29167e30386050c06167c07a85b51312262c28b88d88b3f180c33c85150a2e239c2db88d28a2b181430189d30b6e2602275c70d0bc2185a1f0c5b300ae0234301860109ca13743cb84f703de157423b84eb01ea0f82275c6030c0225944cc85b7132d110631384f90b66139426e847709d611ac22044eb8c0e18144ca8509132511063868a8487c325b42da896a816705a4059436b866e0c9401b8039047d0c3e345826685d7089401281ac826300cc1b1405780ae023427b412d843619ea080c6610c29025656b85e1062e0e340304057825a1dfc2ac855d0ab6015c08086070c06149c0988639012904c627284dd08ee04c417585330c0e0cdc199830f0bc22a940d4846b11ca08540f242eb8a66181c2368956825b0234096805a80af016c0468057025b211c19983250ab20a5202bc05b05d6156c1f0812d00b6180427284dd08ee249c2d086050c0224ac02b833706660daa1f0c6050c020bac495805700b60cdc199861d06d7145c28a88c30fb6244a175c55b0efe0baa187c643154d0bae2ac860309d6137431c891105d60dac313843685d718e456f8aa514e216dc0148d0682f71efc08a887e82632b042f08ac482030bac02d808d02020a0442381308203156417586070c06149c292805b011a181427784dd02020eb40bd8039038a0d8419e857b06e61e620bdc6030c0e1494293810111aa0bac51a84ef09ba0eb456d8333064a05ec14b83e1061e029c052844087c31d3c3aa80ad0e7904061758adb0c06181c292805b006e214c1f0838d05d6016c04684e509ba0184313822715ba11dc3bf810087c30bac04683e1109e167c56443e1811a016c01b81c507c2016c04683630c0e180c29385250c0a0cf43cc857a87c3016c01b82eb011a0d5c1a183e10d522af2429c05b006e02341b086030c0e149427784dd066e0c941c6837301b205e405e462b8c561aaa427c1dd00620712426c0211061212642489f703a227ba424c1cf03ae2a7a175c08d0c0e18042a5415f82be058c175810a908f00e40e4484586e20d0a418c63f06a120a605f80b704a2036240cc01f00522c82404c39506f918be5358a690675022e045862f0d7505d6330817490070a1c13347fb85d2093419d47df9422283c19d47dd850a098a3edc37303d51f2613481a28f8b03142d6469b804e1a6a3dac029035d1e16351867f07061b041a08cdf0f091c3e20f828b0e1d1bce20d86f282b7056c2f247b3856e07aa3d7c27503451eb61e682d88f53107c3d447ab807200dc5e347a9850e1b6a3d1c3950cd11c6e010871a8f371a2424e439f873e1bfa34dc3970d351e3e1c183448f170fa420983430f0b0d9c379469b8d360d423b5c40506851da623084130ea111d60f2806888e711cc23a84f28ebb10141a247518ac60fba39bc01d001e127238dc01b17911c661c08d7b07b50a4e23682928e2711541ec470f8052048a383c28b005206c2382c37306851bfe1b783608dfb008458f46f9872a0d3a37bc3830dbd1bd61c78167017d1bce0168352893f0d0c1a0844d093e13ca377c3d90ddb0d9c375c3f106851ba62c4851b035d1b9e230837e8dcb0da41a946e38d8e33c4370c46d09091b7e1a0834506ce0fc436ec3531a660f6236dc127001e007409088d709391b6600d8d528daf354c34582628da30ac414a46cf89fe089a366c2751b0d1ae61e680d6845b13fc11681d903890e2e1c583448d6b00ac1a946af87021ab6209838f06c91aa6236836106c60e3c20982928d4711b4350cd7d0cfd)) (q (ReplayFast.packedGroup 6 0x11c4075881d054a16b438187090cc20c642f988230a3a11dc17bc4890ba50a960c5878701d62074284850f1046206c09ec33d0a3a15cc236855d158503ae0c4818b0fce12bc0c787350eea0ab422585fd066205fc195833506460eec24386bf0e161c842d685d309f2142423b8a9101ea208a041c77501c61e1c156844b027a03ac23b8471010504a61e084d50be5020e0c4818f0e7e21d40c581290b5a1c2418c85f3111a147428f809f110a0dac0418a1c82530cc40c4832b066a0c8c27c85091522223407ac51f0b460692075c189031e04f439f848b0eea038c3c382ad089617f443a84df02fe062c278833506460b7c2ed86750e2e1c74390850908a6031444685ab0aae15f429785cb01ee03d425685e50d7e0c041da88690a8a221a071c8750312062c15282f70eea03ac09e848b0caa03dc2b684770b6a174c38e864f01c62224223812881c706242b7887301c6104452a456d8312062c43a82f701d604f43ba818d0ad615b4087888901ca1652075c2f70eea21d40c4818b031a195407b858f0ad615b4087881f101e03ac2cac47114a9163e0c4818b0fce0c0c25784ed066211dc2da84890b1e174a17bc87509da0cc40c4818b027e050432a80f70b7612b417d82f70ff20b4c2ea858f8e2e114c2f1857d0b610bde0c4818d03161dbc2b5856d021e1fbc3f180eb14a90a9627683310b62163c30c86df0bfe063c0c482a502761d2412582c50312062c43a813b0caa03dc17b82d10afa1e4c0bf8729042622942ed87170e46114c2c285e3053e12cc43e859511591ca60c4818b031a15ac2b6810f1156039452a42a58afa163c30c86df0bfe1e4c43a8331031e06240c5832b066a0c8c39d87f30caa092c17c80f7096e0b1456a85e309f21ca43958a910cc20a941678215100d0a960bf818b0baa161442182a50ada204236fc189031620fc09d88b48c331e7430c458f89da0cc42d886df0ab235bc27b85030b1d1b7e30c85590dbe13da3cec4f1066a1d862ac8d6f0aad1b7e19a84f10ab235bc2ab897f031a1f1c0c4888b0662140c2c881e512f2234c08a850d14d1195626f83230b9616340b64337866e2602109c1890316084a2dcc41b0b6f11b4241458f842a0cd419181fd03f201dc11f4441842a07e219bc1890316210218dc41d052505c620d86de82df088c05d416b8a0605b2052c18f0312228c3b080a5122d054e27d816c82a317842c5412b866e033a07ac0f50b7216dc45d40f581ea222a094c0e507fd047e25b8440819705ac1e0824b023e0c6c0a8815302561e740658169025105ae125817102de05ac18d812b0f3a229a17bc18903160bdc17d887d0b1e03da30cc4ed066216c22c7c4ed0662163c2d844278c32195421347878312062c447813d104911de0c4818b08ed1dd60c4818b031a1dd409e8786914f032c0a681289083210409d88b6914b04ec24b88b88f2706240c5818d0f2604ec3bd48918312062c2dd85b7042516d60c4818b0b6a11de23b8890913b0b1423886370bc2166a37cc893005a1aac1a84459872a0d0c1a28367070635b437c41398306061c0c0873300c61fa2081c2b90206116409c489b8462071212bc4c502f1036612b80d8912f102c20684f2912b08dc0ff4893805a182a43fc363078a0d9243ac55b0bba17322a0c541078e155a436c2211aca0e34435c5290b4614aa098c3730261218e00d839b0cbd218635d838086670e541998cd490bf0b0c690485d89f229623eac189031a254445781130fa921660c4818d12aa22cc08987d890af107c689478d831206343c681171141215620e82831a25214e0c7818d00d121261b3806a8f43075454347538f36099a15bc189031a215408987a08097063c0c688c50f6e012c3a940bd856e0abc0e340bb8176001405e406f80d201bc1e882d8908f1d1c0898730904f009c1cb86448ff70eec2468618843f087c10e833a8fc3140c6d147db883a0f623e4c3d101ad1efe0fe81ff0422082c3dac22f06751e6610a85288b8b12f42e285ca88af116c22b8342898f131c18885ca85ab12e4279844f05a90aae25c82aa8f2f0854295471988d61c623bfc0050efb07f40fd81a1034a1dcc1708307049e0cea3b9c1a5056e06820f1c1e30345168601c85a0879f0f3c2ab475583ba1d5211ec03509fe08f40e4475583420ba40d1474f80720d92176c21106520694176859e8e1b14144234055824e0152326c077046200d427f864d02c11a4620d829285c707fc17181fa8d1f08a412e8259038a00140fd467b8a92048233cc4ff0a9d0aae22782aa8cd70e6c1c046438a0a00e43214663858e07f2321c1c50c8607fa326c1c50c8707ec18282b10c4d18e60ff81fb0c4f0954171833a8c3b11c42df41c18382185e18281fe8c0300d43004605831e063401886048c0f0534522460583ba01a2301c18f0312180611880b486ab06240c68cdf19ae0d543da811702361df22fbc18f031206343e68731014e1e422d1c51d0ae20d122a2c3c70a8a094c2ab45a18a0a0d822cfc52b0b3b149c2ccc3cb0aad160611984ff03fe00140e4457b82460d542a4c6490d55034627d85e90b39026614183e3035d01ce03980d10a9a0264177828881a70364069825103e9113622885b087bf11341ef84368a63130c18885990b9514562af8d6e8a270e341a0450b80ea07ec18381fc807f) (q (ReplayFast.packedGroup 6 0x156c3a9414191ae050409144558056115211cc41b04720f6436086c919ae19dc13087dc889707440b2426184d209840d181cb1a2908e620d844b1a5507261478239039111de235839508ed115622a85ba8f2719d424e478787e219d23bfc3f10efb156433ac68903e6099433a85bc8ef70a1c42b477588da0e0212dc25b01ad0db627a85dd10ea17242cf832106d91d7e01283e31a1d1d565218d288d6b177435a88748ea717742bc474f82d208944334749850a343a39fc46b02a218041ee47358b8214aa0cdc89d0d5a066a2a3c01f0a8d1cae10a81a08e5305a40a4470b88da35fa36ac02905061d4a08cc26702320522214c6d508511c2600482150ef91c0e00d8b3e859f0c8c273832b05960b3a304c2851989179e1418287193d093601181690c121272124c2cb00f102f630280bc838308cc0e041738bce05cc124872a817b1d5442781dd00c2071c0d1824d061a02f419d46df851606ba01fc0bd007d1ae60b486128d6b171c18585f080ab007402a46af84f20692341c231038111362bc85730576113233cc01b0c1519d62e882690af1146601482830a31198e2808da28cc3074432cc02507491956012860a8c9b0a0c36b4603825a180c2e143a587c60baa1d0c3a5074213ca262c4c5016d16962d282668c8711b436486bb0d5e19fa2c1c0290b05186600e8afa87730e6c1dc46158236099a304c6470291180e16186508c031b1c38045838506160a2fec2831a1d160e004856f8ce61a2c2b781b0874f001c0048257874e04f42c18237017e0c2412b45f385ae06c22f2c2c31005176e14381508bb307540d645d5872e143c43045a9872e16a22e5c2c903fd171662b80db17fd16ee20e867e869b0d3433f45b597f6036c61d45ad804e182c1cb86bb06f916ae35d88088b1f05a42c742ef891634cc3ed42e58c821a0a0aec15d05ca0bbc0fe45a58292196c34545a3884a0a1c1254595805630da2c7c425024515ee11181ac8adf0b5c13340af82d202ba2b6c0271aa5147e0e482b10389143e013860a883334ec1ec40af883202ba284c28d039113561428164895f107469a848a895b106c1a94493838a072415881ec855b177c0a740cb88da0ab2036c0cb00d9117622e80688627088c67d4179862605e2245c41d0d69122611981c888bb1f3c09a845d00d9121e20980f689030d9c209805a88ff07440e78b02812f025c35c809c88f7052c0a34477883a00ac69b42a78056354a0c0c181054d112e68883d888670c1419d43df83921b440e243c1860a0c1c38643bb8bd2171a083c18d0316041a10bc075042d0ed611982e286d711b41ed435588da0dfa19bcd3102410c66014860a85f311b467f42f781b6050a16bc2c3044607fa169cd3306a1085e10b866285a30b142378d12859f11ec03c420d841a08ac0fd42ad88aa0f6a153c5f9086504a62ff8128854b00b41aa409980520262125c02b0af50706321870c81930f0c06440d9845e0702069c0d901a5091601a889a83d310441a141e783d20cbc0f3423d842a1dfa109c64d0479082625c83de840b01dc301417f80ee18020aac55f0b4903462af80d0829f08cc33c413f892e0a9a09ec077112903de282874e80b7141402d40f586161712075c2150349038e0e381c903b607643da40cb857a04d2064c3c50681031624084d708fd023e212835281072f8c1ca8bf280f3063c0c4817f0316063443a80e301060cdc2fe80f50192222c3e3875f01d6112c07b84b7011e0b6c16b8155029e0b7c47d892f130615c4291897712de01e43fd408f81060624064888b031621d407580f70606038c19b818d0f8e0ab4225818f0ebe03d42fe817f019623ec123807f011e182406286590b5a13e410440cb810603240bf81891116063c3af80f5031a1f1c07183370bfa0ab40c5887501d603dc181844b019625fc25b851f0a42084c4b784970bb60eec08040c981ea038c04183370bfa21d40c7818902fe062c27883350f2604ec16882ad0e9203ac07b82fb01921b7c09e82131122229415387170e46155c22985850a5e09142f28871096a1514451413d810605fc071833701ea0b443c982ad031e062409d8749031621d407580f705f6032436f85fd0a3a147c44f836b0102091c3048659040903262fe850904960f0406440f581c6020c19b85fd10ea063c0c4817f03160634410873b0ef61fcc22582ad01d603dc25b80f5059e0b4c166880710862044291851f0ae220b436f88370ff614243e240f5827e06240c580830fe621d407580f7096e208417c80e3066e06343bd82ad0896063c39d85fd02fe04f4123824b01ea201c36f82130a42175441686610776124c30a413d8bfa05fc2788335011e165c06284530b5a1794284852f027904fe0c58083058a208209ec5570dbd03d60c5818f0e762084123824b100e147c36f40eb89be0c8c07a408390ea137c0c4818b0646020c07585bb01ee03d62ec81530b9503ae041813f031206340c581410ede038c3fb844b031e1ccc43a817f01d61fac1dd813d0ff22b54198818903160cac19a832309f2142454880f50fe904f624385fd05ee1c8423486be81d706240c6818b0ede1fdc156844b01d616b4284850f0fea04f43f440eb8316063c0c487330e061c24330831905ee1fe428e87f50a1217ca041c0e310ea063c0c587750f0e112c15680830e6a) (ReplayFast.packedGroup 6 0x137c27884e7080a299423c846d00f207bc05283ab075a13f443c42a5835a28840b783830fc629cc295857507e210141e98a65054a1c620d6c5c706620cac19a8323042a06b22e3c07702de0e0c27883350a5207ec11b85568aeb1e3c0b743e59a3a35121d4c23303f50d7e37784ac86af09f46ca416f86460cac0b784df09ce092623e8248856f101440e42a5872e0e6c53084fd14d905be15280471442063c0c584f1066a1ed46af8215140a356c51d80130aae1a7c2d68a6081fb036c447404780ee011a053c7c1022a254a025c32309fa137c28085f109da0cc42d8804b06be13d42ee85750ae6171c07e800b07ca0372025c04b00b614140264049831e06240c6874100921cb2026c4ed09be368c0b7404b831e06341ab80710752213c198832307520cac19a804d035a0d5c0eb833106460a44025833106460a440eb80a7050e198c551404b831e063402540a7831e062414182b710a21d2c05388c6809b011c42b404b80961d2c026879e87531cac1abc331031e0cd40c6869303d5011e1ab8047005e02d21abc89b008d05be2b28436808f063c0c4817f02de011c3d041b18a0205b2023c18f031205fc0d88047006e02dc0b781d706620cd40f582a5056f0cc40c781890646063414182910f3e21443a58115009a23241ab804a854b0cc41958335064606b642e862e82df0cd419881eb0e55011e0d8818f031205fc198818b06560cd419180470f1a05bc52e81eb0c5e0da40ea874d0ffa06b452c8d5f042a281403f88c0835b0cd41918331065605bc27c862e82df06c402382b706d200840c7818902fe0cc419a81eb11120ea43958a87002217d40c7818919ae0a940d6838f02dd0ea6198833503d61cac0eb42b78f1a011c0d8818f031205fc1988323056e0a443db42b78f1a0cc4191841305220cc419a81eb031e062c44a82b703ae357c1418021141600340db404794c2063c0c4817f152a06c4141833106460a440148335075219cc0f580471aa50ea6530818f031205fc54a8283112106c64f38189031e05fc4f6802909be0cc4278832305220a0c2eb8461036227c431480bb071e0ea467689e7082610940aa89fa8c53063c0c4817f13da088c11b8ccf13f219cc1ca8cf2816b137c0c7818909e202dc44f80b48363279c014818f031200dc05b80b5071e088c0d88d750701175e4f3818f031205fc4f682830c5200a403c82c304ce1a1466f8cd70bae27c401b86510169175e0c78189199e088c05a80bb000e0e3c2eb87508c53279c0c7818902fe27b41988323031a27cc43e807905860a4414182670d161b1c236867f0b4a04543de40538c52014a303c60714152296506801514f5228e5068013148d22861cd8774913f08dc1d447a194ee13e454e41d78f42075c54e489b831e063434a4889952a22244f647a1839e1e8244cc26f01e52256276833109e20cd41bb81eb009522462a38aaa9117222c4f2488f831606342038108911b10141f6437b99d60dea445c00d13fd22261b48a9c910f368c1674885872a022243ec4df09ce11e243cc227059d1e6e3cd8264859f137c167487787c6151a0b2c18f031a05940344873801e004c4f047b78312063443987b70f12046c3e5487390e624f408a887690e7045c0898898909310742128abe8bef137c27883ab031221a42fb8947022622823e1c7c10f7615fc3e146298c5217d2023c18f031a011c3a580410f3d011e0c7818d008e010c39741658662063c19a818d039607ac424816490d30e5c4348aae8f03045c08d878090e318fc26e478d89da13c41bb442383121e3443c40a5831e062421180a490d30e541cd8a2a90c30e0c17c43bb8abe0eea0ebc1d703aa29da42bca2509f228c2427c9eb09f227d2426ca0709f2284a15fc2bf04aa07aa421c4570b611286250829890832f6c1ca8bd4907f11b42388cb4906f15742bc42718e3a36841384617861a185a416c3cd0a51082e10581e183c20682412c0251aa5208e1c383408df7141405e443386ce07a2157c2af086512662ee88750b9212f424c84788dd31bec66b8cdf005a106c14286e90de520860d281a104d2072c3b8425780ee095a26ac41b09a908d62388bf0845708d4115468f89fe1a3c2a546bd88e21af2329c4711919189612e81a08b2f34a432980f2894f1acc30f8624859b361409142a383b22082144c2cd0511058e253816285130a8c2cb40ff81fe0a22410c20b0341207e2ae800705560faa40ec55d07d9206e131868519be023a408c55b0af215cc22d82bb0b61203e2ae840507d5201e1b4884c85570aac1a147fb88be0b042d842ab868a0aac1f647f784fa068a224c449013112262808c868253061c09440bd806202f202ac00f00a902462fd8090839301dc0e4421389fe1222106c0750419081610980350409042e090810b04c51fd601a84c88fe708cc27f81c48da31254122816103920c14368422b84560cea3f7c55b1b351a0e01c820500ee1a0a284c5dd0b8d072628180350462081428481c88fcf08546ad4141850600ac20e849d0906050436a410b84d20494085464d8052193231cc07703f907261228231039218e23f1c5dd0a551f1e236841b0b511f1610d852a8b3f17742cf47b5842a09d62ee852683c709d40f1479d872a1a42130c6a70d561a2430d87dd04c234aa36ec02d0db91d4e69983528b77))))) (q (q (q (ReplayFast.packedGroup 6 0x1014017418b872e0eba017c02f07d502561a2834307060252017c02f055500fe017803e831300bc115417b805e207a0b2c02f055d050601781c0824700bc3844117805e0e8208ac02f112d038e01780e2822700bc3df4111805e087a083c02f047903f6017862681e300bc16a40e1805e139205ac02f093d029e0178472814b00bc2794081805e0cea03ec259079d013623586a080971c3c0da8706809308743124047872e01160138870805f137c19584e706460924022804d080a01341f8804b009213b426f8439005e02940c484e7031a11e40238ab31552107c389846d0fa60444456404780920294424802b005e17d424e8cdf1a3a0f640788047145d013602484ed09be012c21c804d00f202940c7818b00fa2acc5548a0d083e11b43518763010220e203ec0a5009200bc01588490bea337c052802b19a101e62b183e8809b012427684df09ce0cc42d884790bba06e2025c32b064601f403c82cb031a063c34a804906620a5419a804b0e5607ac28280390e1a366c026836503de15142e0852680970c8c1958079059601241988295031a063c34a84ed09be0cd40f680b509ea141402581150012029c4468436816b06340c7869506620cd40f6832b064601e41658049052a07c408a804d014d01f626f84e708fa11e42b18d7300f9029e083811280fb137c273847d08f2158c07e804900fa082427b835d068501f627b84f1066a155c191804906620a5405a818d031e1a5428281eb008e012c11f8075014e038403e4107820e029208ac1d713ea27ac0e889ec822702940c4818d0649041e083811b022e3622083c0a5031206343d2811310b5029e27683310b620c8c26f85f1014a029c42c890d12a623242998517158d029e27683310b620c8c26f85f10312029c4338883110214cc2bf8ad8814f13b419885b1014a063408a80a70f861e7c28b8acc816b02940c4818d016a05ec3ea407d814a06240c6807d07a50386052818903160634070811b022e36243b781a90c0d038619184df009217c41988297014a06240c5818d10b2105c299860705162b6205ac0a5031206343ea811b022e1e5203ec0a5031206343c0407b872a18da024c331064601ec148802f014a13b426f807d059e011c6d1855f1ade140421a8049145228ac0a08a2e80fb101403d85611ade01f426f84e708fa159428084f1066a155c1918047047e0d0c3c687b5068a03f4198818f06560cd40c6827f03ca01a400281fb0a4615e203ec323065601e4165807b080a15846b784f1066a155c2b285010662063c0c6834307da1e3400387b508e901ee26f832b09ce0c8c3f08248809321a426f84f1075a02940c684230bee046c08a87b8805f00bc022c38d054900be05a802f00260124022807d02450126024802f016a01ec0704049805e004c05a8001014a063c0c680fd02ca1a5430288a3148a10143ae834307060d9c39581cb01120cb41ca8a5302a62942017c0b50002063c0c6810702ca27fc34a8605114601240178153080a1d7450b808586860e0c1b38884805f02d4083818d031e059434a88a313fe0294198832b066a0c8c3ef8085083a00ba083c18b031a0d5a05ac84d031e062c0c68013002a003451f89eb01fa1a5454188a50822041c0848009000e02d4317416590e6222a070c013001a2794302818d031e1a5452380a509da137c1988323149610d420e80e10522059203dc0a509da137c198818f0312062c191818d01fa067414a843700f5067607e80a509da137c198818f0312062c191818d110e140c2808291086a01ee0708165022a0f9c03d872e82cb063c0c5881300f61d5a070c0a5031e06240c5818d0236105c03d884680e30fc4177402f801e27843028a0b014a0a0c00789e10c0a282c0528165005e05a44fe404994160d1c05284ed09be0cc40c58323031a0a5c50d8439084a0a2c40980e10f7501160228343009201c420889e4820f029427684df068e107421a862880e306741a0818f031a1a5430285d700d600bc03880fd148e291450f8107072e291c05282830495041e07e8a47014a104c212834914a6041c2b082ff07dd06760c7818903161d0403d87e8820f063c0c4818b0fda01ec3a24071831a063c34a80a509da137c21a86290aea06340c7869500e2175c302819d020d01260c7818d13fe278407e8695010901160c4818d009201040228788810b0c8c198832b066a1f7c05284ed09be10d4506841d0ca101f605284ed031e06240c584f10026003403e833d010a0d4c1bb86050a9203f42e38a448a9302942a48575948e107452545498c0a062c0c68109021e001c429819d833a00040528549083a15d454c4549800202942ba8a9486a7063c0c5818d0d2a279413e810e810b0cc41918291052a181428189e501fa221a03ec18f0312062c042873300fa1faa042c18f0312021403d8742824718a4006801309da137c0c7818d02461a541ae89e501fa221c21b412386ce000405284ed09be13c421a837701fa18145238a4505060d4c2a481228ca30294198818f03120c8c0c687470f2201044f086050522282c141887a8c5f02940b48a248c53063c0c4818b0e8e01ec3f845d7831e0634003806a8b8f0a0c3f2807b0e7915d6141882087a721bc08987b0854b063c0c58d6a835b11c4126416f883e120a052c16f07060d1415281ad1442) (ReplayFast.packedGroup 6 0x18e05284a90b661334269843d00c6174c38b871f0e42114c31082a1019a02a441e821f102503363a383030ecd02a60ab80a901990396072836d0922123c3fc811b102d03961ff86cb0da614b422986670e42174c07280f501fe055c425821f102d03fe3b6821f0eb103d647c811b10c90396482876502ae20ea05dc55b0bba0d242b9408d8fc6177429383cb0ab615cc2dd80bb0936023205dc7e30bba149c1e582bb0ab621d4170830b0102155405d86b50b5e040205dc4d9065d013e2ad804f09ed023625e8349014901a627c8cae809f17742ad8573009e17342e4858d01e9013e2ad85dd0ae6149c02784130fc60f2c1c185bb058601a413e872501ca117c3fd816b0b1a14543b085010b260cd4129825f08c2126c13880a5097e02ec09681e906ce023407f8cb117c23244141874e81ff03fc63f8bed1732005412640ff80562212046cc51011a2ef2072c0690bba149c3f183cb00fe0c843b0881103d101fe2dd82e10ab617742b985270fc60aec040855504a601fc07f833480ff0f2c24d84ef025a00240af40698b76156c2ee857305c20aec13f845700a31f8c2dd855b0bba15cc29383cb057616c415581a0809f1f8c2ee85270796156c2b985bb057601a4095849b009e029425e85c905c216c415581a104fd013e3f185dd0a4e0f2c2ad85bb009e0ca417085570b9214fc27b404f8b76156c2ee85730a4e01a409582270ab617742b985af08a2116c22f843b0fc6126c29383cb0b760aec2d980f50b920a6402780810a82059410e8557061214bc02889bf1382240c48f898f0fa220d44d2894d11520b7c121849700fd01461b6811f00a220ec41e882b0ef22014405882f10261fc416e824300ff0ecc14f818080a3060c07287cb0fb21f5c3e685f90ba608f4390404f84820974129825f02720db40278991120a1f5c471876510760aa4028807f05b60394103404f8bf6174c38e871f0e46193c31083f9009e1de440287ff1016061416e82a90b0a0c0441e404f81ca1f2c3d387310f4a01fc1df804e827326fc0c389c11206238448f87d1106a17ec16e82a9060205d409f412b8576156c19a887506160b84040855509ee03fe2c685b109b21ad2034c7e30bba149c1e5855b0ae601a421d80ff066a0cbc080c0cf014903fe03484cd099610ec2dd827b01be1f8c2ee85270796156c2b982bb0b66126c05284bd097e12e407f89bf115227042e9871708a616c42be830281ff0f2c21d849b014a12e426984cd0b66110c22380630ba61c7432783fc80c70aec4c889050fae0ef419580ff00c600f441d812b0ec901a62dd827d04f6037c3f185dd0a4e0f2c2ad8573057616cc14784a909b207a41c68367077a15f42f5816b066a079425f84b909760c54113832b0a2a1d840dd84ef0482094c12f800500d204e4080829d07f61b2c29684530e42174c458830313990a764a6891f137e26944e088e112060bf429b82dd053a056a080c4d1099e0db44df810110690a3e3f185dd0a4e0f2c2ad8573051e126c05284510e4a11e21b6c491091e20ea08fc3f90d9614b422987210ba622c408f89cc81eb177429380f50a7e0db2147c5bb04f61774293855b0ae60aec19a8875061602042aa85f10b1a13da146c46d10c50886147828d0101041623787550639027e289838d1aca088402b834500ca041404f43c3859202021d6c27d021908ae395822b0f31023e212801d024e0da433d808e874300e428281c486bf00346a941af850a06ba03ec5dd06821f8c03e852482f3025405cc3f10e3102de05b817901710d6e2b08d6e86af00240c6435380221b620c3c18703061ce2197c5eb0bde16c419785568693116c1a141e584ba07920adc5f902b50cf628e856b06890a262fc82fb07c20a22181c3030bc50cee1c18d40866b156c28442bf84fa356c3fb82bf0aed091e015808e8257091c0954119858a11c41c086b70d76191c3448119028e0994076860a86630f141e880b68657157c27b850106ed0c9623284b307b9063e2b1802e80b7016c0c785a086470dcc1a182ff068107be00f81ee838f106c1ec403f838e068c0e2803f03410c3625c847c81af0d6c41680d6860f3564678869a859b0a1c20f82cc82cb0b840b2427189760f0c052417d82fa03bc1384305898202d2085c8d70d12042a17fc3f107061c2a16ac3830d450a9627d82a4856b0e5c26e41bd8cd21a5c40141bb856a164c1de403f837606f401f41fd842a1cac0fe81fb034a1dcc127821c859f0a142a342bd857a07aa160c4a50211057e0af8108857319a421286a707ee176a157c2510f9104ae0ab807f02550aae12e8760854b17a42a54173896e02b429b8172852f0b2c18381fa8523007c0e7828503dd0a2e14286d681fb0c1407e425985960c1c09642498aba1024392423d896a0ecc35f41018306125c080813e845709741e740a991fa02a447a41378582117c6c0405d80ba04da10fc2fd0bc5087617083070101038611981ff09fe084c18280e0807f0c3401f417b880a05ea104c4f9167507c66228c4d0836311a0f7c26f0ee1075e1c68344838319dc32140cf83820e241a2404f809e033a0e0c4e309ae04520dcc2b90f9d00be06d8407005d03de28280f710fe12ec05241b58736129c1c041a988361a143458cdf0d8e0d7a0cec07700ea2b820c7c4c106820f0c05a418d8aba)) (q (ReplayFast.packedGroup 6 0x4be0aa869f02aa000c28a8011002e00541988b9318422d1410b8075041a104409781890b960202198c46d0662033606683da86631b2433b86c119ae00040d7819383261f72152c4f919710556001801102520ecc15280750c7a0552152c0150869055627c8b4c826f13e45a7412991421acc66b819705d503461b9851280070e9400183a2808f04dc10140038662000c1d2802d068e17d44138cd70826011c27d85e902aa03441408ccf04460a942a783c7067a0eac25d83ba808f011c413843f005a17d431888930de21aec1cb84f9197e0894335853b016211a4231812886630e9421b855b000600b424e8689066234aa1d2c003005a100a0e8c46d0ba9000e00181d10745000e0e8800300d201d431e82a9004a0e9427c869f197d07460e8800300ea0ee431e84f91606007c201442981960fc4430834487ff0a142f98d2a83a3000c012838d07fe0d12001c429074610a40018663004a354c218867303a213f409882a9035e10de27c8cc08553069c0e782a883a332fc0e88cc4886319843af82851981000e0128b8f0006190402783f10822226460e4429886210a4028443589f22e72218c4290ab6013c10783f108220b0c23683db0d86195c694842f89f22eba0e8c1d1035d10a6012840288470b0c20bc55b041d100e02783ff87e2032a1fec41b0db90fee27c8c5287f32dc40068b1c87df00cc61c43ed891231d21f5cb7f0026302a1f4c27115ce003c5b043e7801a2e021f0cb790026301a1ebc02515f504361f883d702190f4e00b8b6c879f13e461243c58a2a30b2174c4f9172d0b966ac86c705d2071a0fdc4f9169104de09b81fa81e7099417280f2877f19dc13143bd89f232fa1dcc4f917c50ece27c8cb6874713e45f543a180ee08dc0fd439f802a197a0dac22503690de633e83788717104402743858a1a14ea198c2c3041d0ac61c6807c852b10143824245848a125403b82b105290ca61cd8330852b185c14a412b807204ac10941f78072091411880770262124c190832904aa0b2c0fb437588c20a7a1b6c38d0a990d8e20881e9068a0d861b3838301110d261ca841907e2116219cc03519c10cd60268699095d05be00e816e866311ac32f42618cbe0984241432f84c21992195c6450ed2197a18ac28700461b5a186c38d0436170c04e84a106890c2e38c838107e21acc233834280ab18ac02a430580ea18f2181c8930b550c061ca8444856f101440782b7052e0c32098c033026109fe1c6818082eb09fc0ba42fd832a1b5a12fc53d0cdd060610d87350b8504ae11984ff0072087412f83a1030204aa085c3f1021509861c78486819301dc0fe406784fa356c0f48067021d02d6280837300660d8c0648431016908e61308238821f10440878344847308e4174c6ed0de5090e14286d71aa609a433981a3039606ba103c287040d05d60bd829f0eba090c0ba836484ff10bc216842b080a0a5c13f80a485c3085441042df880a02143ae42dd86ce1daa036c6ad090501ae036806a8107020c1cd8397196d0b6e27c8b0285830a0c0168d4f1a2901ce1c68072827300b41b48d4702710aee27f8338837708540dd42ab87460e120b1c2f302c50aa659c8b4903a22cba053c2c504c901e6053807885432fb45f885e117dd0a7e202855d07d10a762038704852f157422684a30eb90a3e201838a84ff0dbc1a1410d88f6043213dc405009d09de20e85a884e70dcc0f4415982b20a5a138c013002a0034586426d980a00545b1415f8582057a0ecc1d903b60202135c025005a2d5a12fc531098e0d9212dc397088902ce11285fd0c6602ca12bc46d1a51024e04987ac84a700840168b2a84a3004c0db424386e210ac1b14241801e2caa11fc00f166502ce01180b2847b08fc014823c847f08fc5dc801f15f108fe0128023047d08be011822e847f006c58f423d8046007457e422f82d20b32115c013093906e6117808081c7088407140b7800e00241b284c5016d043e26d810e8207040c0dc82731b1908a611283b8843f02941c385530a49087601c8505026304c41b980c9060a0d82064c0c90dfd04be13b812e841f126402742078056206a0f8c02b0b1d05f616f817c83cb00dc12b41c580ee1b420ddc86b034903861da80e081ef00e407b418780521b7a0c2c0210dc9060e27e839e830308a434740fd89fe03f20bac49b04e105ce11484ea82b70f44032825a82af08ac1a0413f800e0024198882881fb001c004821304660ea40e2851f01fa07fa09cc01f0bb104de128850b047d04ae0f681e705621c32092c4c10986153a08fc285050e312a08dc4f9194904060f88101192e107464f4101883e109464840ff850a316207acc3701cb13e462440cd87e2013a05dc375104502a6135826d02b5023613786d680ff10a430840638b9a12f42e4404f8bba013c4088342809f16ec2ad85dd0ae60aec027806305d202042f682c90b91018e107804e80a313e45ad404f8fc6023419a849b017609c42ee85270796029425f82270ab615cc2dd82bb0b621d84129825f04820c8425485910b2615f423085c905c20b0c02782690b66014413f812d01be01fc18a8125026e07a401e83671a42018c07280f5019a12441ff86cb0da6114c33380ff02ae23e44848865120202a447b40f5891e0ffc30685d2819b20cc42587f9101a205c054c2fd02e5) (q (ReplayFast.packedGroup 6 0xba11ec23d030f0a5404d818710da04cc183825f967e00345c64187813621b418381868487090c57980131631090e006800f16d9061e0998243167a00345c5409b8266026c0c3825f052a31041428001163a00343018b7084bf005c008819718060a74593419780020a140cb81990eb606ba0c3c187060e30da0c3c011030e2ca410e8c4e830f00441ec8187189a0874593418780220a542138b24813704cc1ec825f0002026c11e8c8d073608942fe86730c6a33c4058820d01820e0c17a8b36813708f40c3809b1995061e141819703321d6c0c342b781b60ada12fc25f088e0c1c638444784860c1c637425f87b2111c224813300220054068825e889304cc008843a84bf097c2828b8c888f090c223837302d20b142388613071e0e6c2d08ca8888f04cc00883071679110e5c1800d166d08f6141823c887f036c005443b89f22d4212fc13115e9090e143823d82d207be16284710b4906b614288208267016412f813303de06b40d38295178608f412140798eba10140ba8343108a0f241ae807887db08540ab872b0a4e09742cc413380b20f6412f81ef035a00946a9860b0ce61aec3ae8133070608346304133851604cc0d7425f835a1934134844903df09ec02c81ad04be07bc5e88bcd052a2bec00f83e387c60b3a0f7c55d035a13e45fa8295005e0a14581847f03de2eba12fc1ad04be05d427e84f907da310461f82850ebd0fb614180990ebe075414a8b3284bf06b41a38175087635a412f83ec88770ecc01280b318b9097e644839b044a097c3a442d78daa0b5c28c40ab815618da19fc387067d06b618381ad06ae07f221cc383041910de27c8bd8835b09ec0d6431584de0c520d6c059035910ce27c8c36835b06b421984f918dd10ce0d6855d1ae613e45e38c7118da109e1cd889c8843009433642a983220aa214bc405052d043e0878d5a80cf019c3fb40038322000a0d6c30717b2329c6248023035a0f6627e8174878b0a0418cc2c50d1a18da0d6c471058a06b432f839b18950c1e28281748273008c30c40458662000c022813918fe10c45e5809b18750c0e597800d16f504e634f8045800631cc19881a7008a31fc09c83030afa141c113413982722cbc02f8bcb060e017c5e586730bfa30ea09cc395001a04e42138b7a8607000c540833106322cbc02f8bcb044a14641814319872a00b40018a8106d20d443558319060501160018c73008a14540018c81050a00b43018b7b00260e2c60440458a5e00b40018a810b6614546408285078a2f2c1cb8285005a127414580451aa6209c34483f70ce6108469581af03a6146c1448586878b0cc4001807719c621dc597437d871a144c1a2836707e20ff219bc6010cfd039e20f80e681d31acc35b8cdf1a3a0d4437683da81cf0004074878307b2039c19b424988361e12097c6771a55037e012842880fb007c214400389f2037c0088017002a01f4001812f0492063c21b4249825e004400b801501b62da458a828f00e504be00b838b1849037e06f8029003e00b427c807d025e314c14a8b22825f00a462b40df825e037c21d8249082610cc0db40df80fa13e409780df000601dc1be8c57087202621becd53088504be21f843b09f2000c6a986730d16111c09783c500ee19346a9837c878b09bc615807707fe0f12223cd53087613e403e8009088e0a2c3268a6706060df2223cd5309f201f413784438b06171221fc43b09f201f4612826f15720a2c660864d0606054c65f443b8876063c27c807d000601dc6578d530ce61a2c1ff81b1198110ee27c80031aa619cc345843f04de10ea21fcc1f00ee0ffc3318c2c88770a2c3268c530cc6317221ccce3055110de5b48ce51629083e20e828300520e5466a82c10d4e0654393407d80fa083c236858319e21b1c24242ff802210a203ec2ff000613e4236807d18b604f428a82c31a4a317217fc20f000613e417f43a787e2217a17fc07d18b60e9c629407d8a5e013c17f807c876f0fc41db8d2886db086c1b644358506180a107c4f9000601dc671838b041e10a400b80111629083e001838b00ee338c1ea8019003e338458a8aef04de156c02783f1041e11b41618596886300dc2644427844604b21dbc6571a350c0e44986f10d5600b41ca830319aa197c41883b70956118c21f84270bfe17e429c43c7805a10a21ddc39506c50cee1ca833b1011012e20f867f05261b041c7817719ae012a1d9c099032a193202ac05509150eae00a801716cd014600a8050874b1b9c3c5437d8d1619cc62d83ff0a2a3172001c27b00050cf606b82ea83030e34096821b030213dc2a185288007000c198c38b01b90c1627e813085fb0e543ba41a9805a06a43ee42178c161aec3ba420d87360df2097c3950655000e13d80028253186c33b83fe816717d466b828505fa06ba04dc39b016501662808174808f13e460f4003808e000c00882db008e000c00a805900a1011e0018011008e07ec0238003002e0004094809b072e0d8a04dc39717fa05a405985a30136309a094c017002a04a41398068825330741828b6681af0c1c339409b8a2a30a2023c0030022005400081a7025e0e5c23681291a7209dc0238515042e2bcc03a820d04360e3406b809a842f00545ba805980ea050c10d838d0a26016404d4047802a2dcc03a821b071a011a0aac2850c05) (ReplayFast.packedGroup 6 0x30ea074c07b05fa11b4066c6b71a3a033203dc07b005603a464183950d7a0e0416283330d6e184c344861481d30c6c03dc0e9190616d435e82c500f61adc32381f31a5216f45bd85d1071a1f12074cc430d7a0b141ca82fd0e321adc323868903e6051c05382670b7a0a6c0be40d7850e07c2022c04501d20ae40e08bcb02d631a406b85fc83830c6c074404581d20ae40e081c9063601120e0c07719c600ac0e08b2f072a31f41b483510d5605ac30d8c690506151a0e0c07719c610741ca87f508ee2cdc6388c8903aa0b02074c2b90382094c074838586ba0fa21b2c38505d503a61ca87e106a611b40748774861711b43ba83650d6d094e0e081c904a6011663e804518d1094e03b8ce304a60e54158838b00f2085a0e0c1c1072a30ec6218179176d0abe1c68513043604b41578202838301dc6718c3b03820c2c62142b9880e0ae418d841599020a1c21283950f4606f435286a7058634bc1fb858b0bbe156c2e7846107010ae618d8c8319020e5415c440798761e746204401872a085a1ffc3f101290fa63f08c6887cf0b14394432b8c161aec195863719190f6663f8c3f079b00ac20e86f70d450ec62368276866b10742358334874f1aac35d869a86eb0f9c59a434988360d221b2cd1d082a025219dc60b0d561aec19d435f804e00ac5db4353804e00b45e34085880e02141a2431b872a0c6a185c46b072a0c2a167c80718f90a760078c0e825f004c010812f0c1e104c1ba4175858a05d211ec787063901c61b38070838300840158b1c836f00b42ca419b981a183c5c0417588de183a09bc39d106104be0108369036d04ae0d8810a82370c7423583f10335042e08d810b04fe000c1a3812b0022073c00f860b0d921aec27c8acb159e33242358665063a197c1bf843d09620ec4246809900fd046e085811b003202ca08dc10b0236007c059411b821608d408d84fd025e0b1469584f90d0e2d3438882b6825f000c21d411b84fe042c08d82c5025e190a08dc0030479042e085811b04fe042c09b81c109f205d45fa41c180721414008806d08d613e43f78cc8826f042c095c235026d042e09580370072001c167801104fe0704085846b09f205bc62441c1825600dc01c8353086e0a74072412b82560d7c13f836504de13e465382c5014e070434384fd0e220adc65141c18382029a1b2c12b06be09fc1d384f9194e30545ec81e9082211ac1a2837107060e2408b82c50d460d5420986b706ca13d433a43a782560d7c167801104fe006c30586bb09f2329c60a841108d6066e6c1834482570e9c1af84f90a0a09fc1e6846b033605d40958bf2879b05d45fb43a784fe0b3c008801b0c161414321435f86be09bc13f8059052f11b414b435f8fde0d4e27c838b18290b3e11a84f9167613e4167823516a205d40958b03084e2d32167c4f9046a1fbc59d423d846a10ea085cbdf189e0a1c20f810b0479066e162819a80db006c036865e85531b24332427f80b207ec13f81b1190109fe02c823503f62cbc13f8285003e31f416786730c060d7c5bd427f80b207ec634850502da01640fd8505046a2cbc0ba8bcb04fe089c0958c7f0d7a218a13fc1fb00b208d40ba8505165e00345bd8075028231fc1d3827f09ed02ce0cb80b283f708d402c8353055207ec008801f09f2354c33981b1035e33021a9c1b100b20d640fd823500b2141401c8175079a08cc3f9821309260a0412a81f90586099c345835307450f360ba805909f232fc3f783cc860b0e3436241fb846a01640fd40918b7a02440a3410b850e107c011849d02161c4a17acd530ce61a2c1ff42a188d6098214ac26901d504161628104846b0c8c18282f5062e016417a80b506e60d0402d823517da327414a802505c108d61c1820b0b321ed41f483d9046a2fc4150837f058a166a1f4cbd71942109c64f43d9841a08a43598cd70e920bac2868cc085eb016410e8359016a0bd41ae838307d213e435e8c8319020dfc16283d887d3330c66082c50a6a0f663408d2a879b0e9c27c8beb1986109c66043a79796320c2138c8086bb01140018c7c86b331a419fc4f919350c5e091805e862b0b0c66b857b08810a5e02783a7082d0a563048c9c81ff179c07f8c4680d711842d2405980b201aa122cb7d03aa2b9a11ecc4f0db6306a0bac505048904fe35b823c80d701ac14a817504f60a5c3b5835906ba1d7414f8389071a11f425f813e856f178430e429782ea10144078297085610b41ae833f01490a7600b831484e319dc133415f84de0b143cd40d582be003c0098af080f30a7406a406b80f201aa0afcb6b001a2c5a099cb63001a2c3a081c3e904e2004400b8ae280d7016414a82b700d604cc43683cd01b60c5c2238407034a040c0af43cd879a2b840078b52879b004c0068af6856f0a540358133056e061e0c38afb002e2bda0c3c011001e2e9a04dc09b00220054570409b95f600345aa406b813621b404d8187006601aa0c3c18710da026a0c3c18702660a7415b80d4853b003c0098ae481ab2c2c0068b5e80d70dcc382829d05ea100403583cd01aa024c0f0423d870614d20c3c09b030e08f40198283026600041b98705053a0bd4200806b0126208211ec187013604cc11e886d050600041ec8af500262c6c410844781b6101c18b84db1a06040c08443d9801a003c5b783078aba)))) (q (q (ReplayFast.packedGroup 6 0xe42828213050206aa055c12b077202ac095802309f2057415d816b196e109c65c40ab8256008c05580c309f2307c0ac883f01f9056627c8305002a2e4207ec4f9058a0934629409780ea05cc10d85c302b2025a055c12b0046030c00b883f058a0304345865b19e2354c0558148818704ac011815c80ff13e45fb40538036030c029402380fe05843f78bc901fa1f840258c7901b630e4639802302d211b4166422f815e08fc12c416184f604ac1c5824480ff092c3f7807f18e6158c0178161009501fe3f78bc900fe31dc236817f187208bc63c4259815e302a125c12b0716063412240f3809e105c1f882c301e50916023826f09f20a5c65742178bba20420fbc023003a2bfa0f9c4f9173d0706032827b038201920f8c011163507b60de8c4281db03b463b406580ca0cc43fa41e7802a004457641c9802e004458941b7802a0f4a08ac55b009e1774031811482ff157c0b0c4ff09ed03662ef841b066e162a032c2310fea002401a816105c60b2c18f832101b20c240f6817f00ca07a406e41b3815e31fa0d5c643058a09c20bbc0af191901ee008807a80e30e342898071068905be00a801716dd01160228c7282bb13e465d413f99e21b1c6a9834d0c6d04e627c8cc88207008420040cd89f2331a060c26f014d012e0258c76815f14bc025409d813a0f5a03ec3ef028501ee00e84288097012c13d807a8097012c11a806b18e6012c03d807d179201fe23680cd114101f6198805e809701f4025807b00fe02bc0608b2b0cc6094c3af8285166903060578253051a09fa057c18715f62f1c5e6809d015e198c5e840af87c62bea025c07b00fa1a0c13f8077006e11b433180af01822cd40258b1c818309fc01b801f066233840818402815f108c60282b1009e0edc5bb407f80fa1fbc03d407d80d631cc03e806b165a2f24097828c80fb01ac639812f165a301c53e8a7900ee01f4633801f042e16dc065839107320b5c17a83f307ea01fa03ec1c918f231cc0978b2d08da05bc61c407b80f601f40358059179201ac02c8c7b00b2301c61c839b023101f6035807b00b201f460380af18ce01ac02c8c7b058a301c61c8119050600a436a838f1a0e0c4c1f040af80d6016463d8c3902320e3c0d9816703de0a0414380c1092901f6035807b00b204bc03e8c6718f60b1436a8c3880fb01ec02c806b165a01f438d812f18f60b1424e84050aba11c433a407d806a08c4035807b00b22cb46038c7b058a11c461c81190e6e0e3c3238d5505e101ee03d823500fa01ec35e827f015e04e409f8253051a2cac32a86bb0cd504fe0c38afb013a10a209cc139027e2c341cd8119163904fe129828c8273061c13080ef82722eda057cb37015e0a345e940c5858a11bc00d86791aa61274364868b0c8e03bc18e409d8036007c5e3407d80f609fc03b807d0b860e3410d8259013a0bcc295407d80f601f435e80c500ee040c09f815d161a290451e8c05003e032c241821705f210f4246839107320aca0aec1e702060b140ae81ab02ee20040a68ae7003e06c417a819a83572ddc69481b10cb631bc38a82b682ef0b1412281751a5206ac32b868704cd052e6948d790c7503be077814680fb01ec0578c83166e04fc03e8c70827f14140fb407b80d631ec639814b027e2f2423782c5084e19ac1cd807b18f103be07780a6827f301c639846f058a0db45bc81051a520fc4323813f0689052e0358c73165a04bc0a5828d1791052e035812f165a31cc0a5807d18cd052e0358c070462052c0968b78829701ac63d8c73165a05d400e8c38825f301c0078b2c8183140c63c40af853a2cda035c1b7008a01ac06d80af001207c41f540af836e01ac61f82a7015e160c63640af836e30fc01580ed0bea05dc153868b0fc202bc64580d7179d02be0db8c3f01da1f840b085e5191501ae097804501da06dc06081b7008a052c5e78397015e31b40768c3f050605a4210824b0446104c0ff8751058601aa0a5c1b7008a04bc076805f1666003c0c78c0a815f06dc022812f01da02bc060c075031e0faa057c1b7025e1fd45e78397190a00043118b3306d230fc15a80c1015d04be0db812f179e009c0228397065504be03b81b719c62ccc01085f519ae04bc6368c850a8e0a0c61f412f836e01dc6718b33008a00d419c8161087e2dfc1618c85025e302a076c1b7008a32340f9800101da036c60583eb187e003c162811916660e3c1cb8bcf19f6088c118832718d903b60f981b7191a011432982c5051e2f3c1cb86370d6e191c3448147014e052c13480ed1a06302a147c1b703e6000403b805f00162ccc01a800d18da30fc21a8b7e83e706dc646804503e6036c6058653187e0b142ea802b02321b545e7849d071e31b43238d55036507ce0db81f3179e194c2ea41f3836e3234022807719c62ccc0108653058a1274202855d0ce906de0db81f30089094e15781028483090460241f380020b7a0f8c28f071a086c2e18299013906de0db827b008906de0f881b706be0cea0dbc33b039206da0f8c39503e207cc013833a83e72f4444e8bd283e30e5402281c1036e18fc32f8471191e19a462141c180ee00d4118816105c60b2c18f832101b20c240f6817f00ca1daa022c04507b105f600981d081d30d141a083f106ce0b4c18e407b8d6e1dfc38c4045808a01ec0748385082a) (ReplayFast.packedGroup 6 0x11ac1cd866b0d66335c30f836518e9017663d815300ba31e2021c02501f202c402180af190a08d41178b331aa6075433981af0cc6322a058c0f9008602bc0bb80b1045e03441f540b1804a03b2021c0f9046a0094362838301be03f4112839b041a08a4359863119ae02c4175850d00862cc207ecb33001a0c145bf40f98d3e037c11a825302a6037c11a86c507060c142218375009a107c1fc40ed8c161aec364811a81870e242078344815b020c00280ad18d20d746348c8300d6054c640805d850a0172056c08301da030c1cb80270f8e0d8c60680ad1702004c07740c38106030c076c0d9072e009c076839702f2323a076c6bd1a7103660a9806a8187145403540ad830201aa055c12900a5020e00280d900b20c1c025815300b2319c02c830718f20a141ab80250c060f8417a405d804a0b1418c81ef015a341a028c01305e9008e0578c3e800b0014055800500a22f2c0418001004601ac27f805d17a605b45e8841b02e20e0c0264083800a01440618bcb0046001404140c3800a01440118455176d02e6212869d1005014600280510157020c0114097812a0e5c05c4051800a01740288031004601ac3f981df00d61af410982810466025c110821903f20b0c17385a504ce14ac0b4868b07061544621409780d608cc27f821305021af41ef8311029e0e3c18c8c8304ee310a041c2bb00d50146028805d0106008c002839700d601d411981ff18760b0c35e86b8810701740288023000a020c1cb816b191e310420e83ae810701d4035823303fe0b0c1cb825b03d9017601180050d9e01aa028c023000a0144181805d010600345c1818b083a2dc2041cb370316107458e405d80a2008c0028397004e01ac28a837508360ffc20c405180460e5c00280ab059e2cba002c00500a200c404b808280a3030c028805c81d30004202875d06c20d0a061c02301860366202809481870364002805d002a00c4061809705d1030e061805d004603a41cb8179002e13e41828c2e81d30e5c0bc801503e50366061805d000a008c0b5801501b20ba4041c0bb010503661cb800101b20e340748171027103661cb800106c605bc12d81b681871b3c158805d002e005427c838b16d1020e1c6808480bb020c15d805c8107008c076805d068e0c1c13d84f901062fdc5d78119177d017607683a301da0014018802300ba13e4367815317ee2fd4222838f0426053c14080d880bb03b4011834709f2020c348805c810b01d410d84ef0a51014e35586c900a501760b58bf480a712b437681c6800b001407c8053060e0212029c02301860016042830701fa02140298005004604dc095823307520ed40ff800703d2104436783450596136c18f805d021104de0428053004600641dd410388220252042c253010a014c003802301fa06340818ba508aa2eb2095cbc108aa2fb2081c019093a1a2413780050dae03041328281058607fc2c081bf044e2fe207ec05300460064077c60b074d02160118053010a05ec00c85f519be05ac2008bbd0f462fba042c02300a6006409b83670c161aec21c834080a7008c0298085002a004407780fd160a067407040fd8046014c04280ef0022005407e82f7031e2bc457a8397078a084a07ec011002a000407e807503ce2bc42368397042634e41408af3063205fc57a40fd81c22d2c1d88b2481df03bc07cc2af013503be1ce800106c5030e1578011002a079c1d88ae4810b014c0118085018603bc07e80f900a503f6081802101f9040e1628b051602084c09f8281061d03f6162849d0c161a2468e86bb04ce0a0410986e117d903be06180ee81f30d5c21f40ef81de00ac03f40ef83d20d9c2978347106213e4041408580a6008c07c80ef01ae03f45f8808505762fe207ec455178903e6029802308220d141c185ac81df014c0f4841102d6085a076c023018b143c1d3407f80422be2029c25300fe10bc02980230187143c35d83970c6d01fe029807f004502362388d2880ff01fc062815e80ff009c0af40538186014c00b81f080a7008c061807f176a2c6c04680e10fe601d40e58b6f00a60da4617408d98660e744038c2e80ff008c06180d700fe084c140808c81af009c0108b0880ff030c03f80c30046009c27c833b198d030e12986cf018603b401180c301ae2ec40818af681af030c06b80ed89f209ec5f540d78186008c113850301ae0084582879d160d035e1ea826f093a1a242118264818b008416d40c38d9e008c013849d11ae089c28180ed018a035c06140ed8ada1a2c28786ab068e09bc27c82650586020c26e83670ed6105a061cbff1616030c60040c5985a30c458c80c3873a201a055c1d10045025e03a80e0804702ac011809718f62f241628471187205a439486130cb60e3c1cd871501da0ab42df4097846a02ac01180c300ea05040628bcf012e02ba062c0ab0046030c03a814104fe03bc04b80af04b208bc0628b3281df02ac01180c300ea050404b81768187087409580c3025602ac13f80fd0d1600e428282c50c86099c140870d044603e40ac809b01de0a820acc65d058a09fc23586790e5200345b840f995f62ccc1cd8059165e2bec23782c501f22c72095c0590156008c5e98c8317062cdc0958c8d0036003401c87f30396014c24085b68257003402c828d190503f62358cf10d8e0cbc1c040c384fe)) (q (ReplayFast.packedGroup 6 0x30545c4826f01e500be08080b709f2329c64984f9032200bc0688477189100be1ca8561005e312408c8c14820313e465140b7815a064402e84f9194a13e40c8805d1926064402e811f02020c1c362838b193a0e0c05b8caa8203047c0c8805d060e04042088458823f064402e8151182e005c1378c4b023e00ac36b41518322017427c815d02020564345870102be098c133815104de0b0c20b8c1a82bf0e5434880fe82bb13e41ca80e90c9631220accd590f4631220a4c191002e09b209bc70317bd04c6024802902ed045e27c8042821f2cbc0078c088157078c0554095858a11bc68e823c809301240d380cc809300a402481fd00ee04dc075827904d208543b981a7019202ec08b811503760e0c08781a7019202ec10a877301d609e408b8115005206b402482e10506025208ac2c9022902560fe80770246063404a8bb31852025c61a409583fa01dc07585591ade0fb42b880951749043e0228c228093069c02480cd846a032610a872b034a1ecc12e82790642093c13a82cb088101264368048815704443578116809302ac1ea80c901d607f413480770092004c06682c3082e05641628130819b0994345865b04ad0126075826903fa08540ae8149035a1ed43f18b9300920f2c3b040c9815600b40758269019a004c064815707060fb413485dd0ae20d0c1b38885008a2e82064c1fd005a03ac13480cd047201dc13c82150ee60f540a9818901922d742208117012e0b245d140ab8052057c09180eb03fa1cac0c6826900ee072c08780ab05162f84659865902a632c20afc02d042a048c07581fd0e5606341348077039606b40af80130199057e5ac8b9b02a60cf45cc40c98052042411c824281570324055415d803e009403b819d046a09aa0acc0eb04d203320aac269029f0e0c0224149972a0506022813f870606ea066c72b0396033209cc00f00262baa078c19f01e1046e23681488213042408d8b12826b13a409a4137805a00945d54131805a00945f4412f805a007c588412b962200345b24129805a206208dc10900262bb208bc08102220782087cb8f00263072085ccc706b63322084c00f001a2d9a07cc60b0d920b1418e846f07e21e4a073c4050eba0d0c1c4838706ee037e26c844f08fa0a7a061c0c301be058c13e8d6481bf102413e883681a7009400f8b08819b17d418a879a815700b405540c381b610241d640ab804a2f82014c38b0051027601680aa8133349442a8c40809b156c2088067057d011629a8681014d00a618381a701061b141c181e906ce013402280c3013209cc1de84f918ae32bc01488848133013402280c30d8a0e0c0f48367077a027406f8b4101323142061c6c5070607a41b38411019a09cc06180d308d602a427c8c5303ae00a45c8801519fd034e27c8cbb041e317a061c0d308d6030a069cc63197a331c20e828308950336362838303d20d9c06680d308d6039c27c80a91686026462940a9805a02a2073c46b0d8a0e0c20885350d6e02b4162877c81a70334362838303d20d9c03e80d301bf00b444240d398aa2d1c04cc1cf00220262066c1e906ce0334235807d018713e465b84af18b502a61ca837b06a101f60d880ac809b0114026841100fa025427c81e906ce054c6608beb027a03e462b407d89f207a41b380a908d612bc208809502a601f403b8bbe80fb00b403e8c5c815307a41b381530a5e13e45698cc90836135414282e50de6073434587010d4e1f74695858b1a3a0bec19280a8809b01140a980c300d21b141c1815d09f232e4026841f18a5030e0a980ad008902de20d804c808b010c03b80b7018601146398c3b005a0a0c2b78d5903d2054c1b382471901030e02180df016e01dc23581e90d8a0d9c1c180c3187200a4141837f19e215ba061c02d00d6054c07340b781be010c03b8cef0d7a08d413f80c3082207a43628305108a0dbc1c1811701a602dc27a835501fb1adc162867481bf320c18280fd18f601ac0a980de81fb1b141c18273166e110c00f82f88107019c04140f9858602e2073c04300ee11ac257807d1881037e1248c8e8107356c3fb808304aa0af205cc02b017103460288358816300ac0fb404b80d6012a056c191021502760c881fa81370714002408384fa043a032c05118d101760e0800480a301940024043808601745e58059179201ac0a98bd1000a2f1c1a98357060e2e9c142860300a22d5203ec41b02520aa202ec005008601745e4835300d62f1c03e815317a2106c1c5804f174e0fc41fe871306ce004c2898b5480fb010c03e8ba717a6001402e8bc906a601ac5e3846b02a62f4420d848300260df45aa407d83d20d9c362838300862f4c002805d17920d4c035846b06fe1acc66f84ad02a62f4202ec05d00860e2c057869f179d01760218bd3000a2f1c02e80af179e13f4098809d030e03b202ec04317a609cc3628383000a010c5e3809d08d60dfc35d83050136182a021c083015a010c13f8c72808702b4002804300ba01f463380af0d3e31b203ec005008602b4633805d18e202bc63684fd02622cac120801b01d901761c58005008631c423586c507060dfc35b864707ce30da021c0ad01060094021805d0162012c603815318f20cc41428403025e0f84073807c816331ec025802501da0f840a9815518f1017605680430716017463b8c7b044a) (q (ReplayFast.packedGroup 6 0x354c632868b014d02560168095016601cc61d4095850a106c17281a90ce61c0468a8589032a144461e407f8422038a00dc01b00fd00c610a80e50061006e05080270162006c590408f90da02ea01ac035000900f6099803d011d024e09c812a811f004c57440738eba0e0c039855d080a11c4047408982520222047c0fd0a69022601586fc80e701cc2ae840500b20d0c3ae808900ba0f243668377017a01842818523108615ca044c405068609ec061408189f2329a039c081060e09ec60d8c4f00b2326401584050eba0d0c1c1836703ae2e3403980130826182c14f86bb0dcd020613d8059010203cc02c804909f231ea040c089010200b4183875d0706023c00b809e811f00b42ae84050bea182c66f86bb0749022604482dd01d21be2044c57d072a042c27c8081805a01242028307026202bc3ae834319120e0c1b38c4301120e4c0a9828300922a3c6478247065a081c05c86a703a60a2428883f70b0d01ce6278c9918362e34015825080df01bc65082c5052a1e6a037c06f010201cc11382350a0d02061058515042a167a037c06f042a06840d2824f04d21e6c16181f880df08540d0877303d50136026807300a9015e1cb839b19290156017803980d6319a018c0050126015401c800500622f94366886d0fce03140678b5717562fa441f82c3029605ac5f34055800a1b3404083c1019d014e07880f6806305ac00286cd006200e404a886d0fce085406781a500aa0b0c134879b00a6042202ac02101ae2c145808301160d014e121834901a900c6002803103ba01843d780570fee01ba01cc00501b6072c04d80390d9e13fc05e82bb01be09a403f816b01ce014c5818baf17ea2fac0638bbe80a7014c5f78b07176601545e1405380a62c045d6808f1779014e0558af9050e0efc02940ab88360da408880ab178904461b4820681cf01fc5f08aff17562eec5f380c7824e107c06340df81d6001206dc0db0102001206dc00509fe08ec0e183110a9606840d184f70a4215a41a2409b8fce001201cc0390009025600285dd07d9013e5ec8117009e2f7c07581550375013e04a8ba901362f5c027823515fa198c5ee87a91771013e5ea809b044e018c0278506812b10dc0418042809f026c5eb8bdb08da0bf435b8d1d07b60fc42ac804f012a2f7a049c27b00b2024c07340c389c2037a049c18d0092026c00386cd018601840ee845d01261d72047c287011d031e14380c680ab0da402a409b8aba016413d8bdf01b60b142388bd5080a1dac33a83670d4e026a06dc05904f62f7c0c680db17522ee408c835b108101fe058807f1775040602480030085031615180c5019d03e60a98cac819f0a8c067844105da06e2072c23103e9033e1198440807b00f40078132819708542ce87968193044c062c2c707850296102800480df1174037813505b1020636681110342069413c81d88073033c36684ff00b600e40c18371045a0294155812504760444357808081571d4c33240658092000c032806b013b09ec039c063044d01960328049000600a4025822704f601ca032c06500b20cc2032c049000610c4021406389ea13ec032806300e6027405584f9005a031400b800301f23322062c26f035102ae0318049008601cc03284fb0156321c09e82c308da3492055c0630092010c0328073005a13ec11b813d058602ac014804908da04b40cd40ab8dd21a14695409f816630d204ec06500e613ec03180290092027461684f9181902760168049013e027402980770cee182c0c98042813f0a1420d802d09ea06bc3bb86730ce209a436383f7038e16241f885a70aed01ce0318029009213f40398047180d01ce031806509fa13ec03982a509fa000c13784f90fba32ec345846b0d8e0f6c1f8814f068901ce0328063009213f427d804318f204f41618d2b0dc61a2a031c065018a13fc04f84fb019231bc20d804318d602ac27a80cb180a013c20685dd08160fc410f8063038e0b0c23686c10d86337c32b81851a522cac0398b7681970e2c05540c989fe13ec0558065018a032408084f50716013c20685dd08160fc410f806306d60b0c23680cb0d86009c32b80e5028e2e2c0a68c1882030e2c0a440e589fe10dc03280c50156106c06484ff08da0f7468e829309f203941a5838b171208ac60a40e5883611b403b8237027a0f7416186c10d86337c32b84ad069e046c00c86f4819313fc289838d068a0fc41b382ef01c9031627e84ff013e02ea055c09f09fa13fc05580bb992613e463340ab80ca13fc0558ca7066a3122055c065013e13fc27c8c71066a30da04fc4fd09fe031404f80bb01d609a405581150282326204fc4ff09f6019406280c9013e2e2c18b808317ba05f460c40c980ca106c032813f0d45031627f80c880cb13fc08080c5023e005c009806502a321b45c3411f820213fc609815101a1031627f8101023e019427e8c91042a0e840628bd682a313fc041411f89fe0cfc080c04909f6040466084f919010406014804909fa0a1408f800102023024009860316f5047e014811f09f232bc612802d04de0a2a08fc04918e6010c016807705e9040600b83ce81e7012463a8003197502de6248433019a311204dcbdd048e2ee2017c0b7005e140c0c8809a805f02dc0d8802e810b086c1c68513010a0f44101402f805e13e41c5827b0562) (ReplayFast.packedGroup 6 0x40248003008600a4003804b027a0b0c0028009001611b404c40078002012400180070085000e001807d0009000e0018001078e002a001c0010006005c00a8029001a017c5b7400d80160b142378015002e0664053868b0d0e196c388809080170004014800b001a01cc00080490756017401c8042801b01cc005800100520124032827f000a00b424e8647001a30240d98b7b19060254046400d80e6000427c8065198601cc0008029009209fc002802d1aa61a2c06083b317f9002e000802900bd0026000804901b1001600684f9001e003400080290012001400b800b196e03cc5f180250651003e004800100520014005800d00ee007427c80f31686021400f8175172100260a9800d001e13e4006826f000232e414887dd16861a2c01c800917c5003e000800d0052011a006c00100520124025815300020124014800b00ca31ec235804b008604f41618c790ef630e2005c0730002069c03480aa8013005c412400580e6001461280010092096400280090016003423580ad001e308404b802d072a2ecc1cf806716d9003e000804904b200240568005001600342358301036a065c5d58077003a04bc17a400d8002000c61740098012002e0028c2a80130004004800d001600b42358395001e0d9c1a880a90d4e0e0c1f2400f88d6003c35b8d1d0dd60f6a007c39506f1003600281b1183d002e039800518490026000804904b2000c61780058002012427c825880030014083800500021b34006800f00120a8c018821510da032c07580cf001601842b382690586366c00d879b01aa024c1218079073a06f2007c03f000100360008005054608cc109800d034a05940fc400d842a0012005c16b000100263f38005800a00040288059014a00bc02540058002001403b8051006a10fa000c0010016008c03a842880030024436800b00460d1c0008083007a00e4027805706150006000802a80130004004807300460d1c04e806a800300040098023001a016a000c00110da020c01e800d8016003c0114001801a002c0398023068e01ac000800f8072025c02740018002054c59e841b05aa05c2006c00b08d6008c1a380730042004c008800d001e00640358153058a31bc3bd8c368033020c4368b62802703b4005c073001601340a880130106304a005c023001601dc02780270081002e0058019006600dc01d404181de008a01dc023068e01cc623803b054e0154345813d02a60b0c07f8266806f008c1a38073003a311c027839700aa182c0a986ab0cd2327a019c00b003201cc03740238046014c01b8033008a0104157807f00a60064214807a80a701c40178023000e014c038807b00e6018c354837300da01fe008801515d101b6027846d00da0822038c04500e2010a03dc045009b01cc0684045819a008a015c09d0011008e039802b0706008c04e815700d5008e0158383011e2e140398c9100463044004834507e20412015c0231822023c5c280731922004c236814d05f20d5401586b10d6e08043168647010e34a40a282c3014618e4027402380e632443628383009a1c2c351835500121adc02282c50c8e09a401140758032009c027807180ee002a003c0070861014e0038142807f001c3fa4023800e043200ec00719c5002e003800a801301cc0038ca1007e007464c800904be10a42188052803b00fc59f8ca100460084027801d04be10a2035c05100a9015e02b884080cf01dc186405f80ea0c32029c053026d01760e4810e80b70d1c04440538202034a020c7ab0142010a01fc03f046a326201fc023009e00e6003805e803b001c67a8c99003a313a015c08b06fd008e01380ef0206306c00b801318e221b45c6401d803a01c45c6401d803a2cfc0408c7100ce306c0098454803b1074006801d00561f6c1f884590b7203e4655401d8d82337c0c28ca6801300244368c708013001c67a8323167e04dc17f4007801201740038039013613e409181b118dd0026091809b0072017400380af00460a1c20f84f9013e010c63881e50e7e31b2003c123013602bc1ea805118d600e40038ca5016a2cec03d8022800f00e404d80af07aa15f40038051015a31aa003c0070046026c01c80af046a2cec00e8429001a21b45c440078072141401f81db0df601fc004800700d62d42003c0390a0a00fc0118287015e107c1ea8007003a016c029864308da10a414986a30c921dec166838f070604840b3813b008202c41a280fb01b902c60038009102a1cec08e80bf02b501fe05780b3004500e605880af004600e404f8cbb00fe32e4059c41f050e0b4203fc0b1007202bc1ea809b192601fc028403980ba02cc04d800909f207f401c40b389f2026c0588007001203840fe8c66816302bc1e68022807f001c01f40af80e60374014812301a102ae6398049192101fe00382a300fe069413c82a30a06038a03fc50300fd025602182c3027901ae15180c880a7016c1b78371033e014a011c06b004602dc02ec12300b9008e04a80290092008c03580af09f202aa057c0ad07f502ae03581b118a501ae04a812300d6026c017409f80e60cc204ac00903fa025402e80b7013700a403980dc812b026c004809500520c3204ac0950137017407a409582a600b401480951882300c0db800304de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22401 : (runProg 6 (evenMask 217) (s22401,get4 s22401 0) p22401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6669 := (m.poolC false [51, 60] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h25 h37 h50 h66 h75 h77 h85 h89 h98 h101 h116 h118 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22401 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5083,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z6035,Z1095,Z1095⟩,⟨(R u98 Z2164 98),(R Z7184 u75 75),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z262,Z5255,Z262,Z262⟩,⟨Z1360,Z6373,Z1360,Z1360⟩,⟨(R (R Z2347 u77 77) u101 101),Z7550,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3536⟩,⟨⟨Z498,Z5486,Z498,Z498⟩,⟨(R u32 Z1581 32),Z6741,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u113 Z2615 113),Z3856⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5744,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z6957,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,Z3006,Z4923⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5143,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u118 Z1140 118),(R Z6106 u75 75),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2206,Z7263,Z2206,Z2206⟩,Z3335⟩,⟨⟨Z300,Z5286,Z300,Z300⟩,⟨(R u32 Z1420 32),Z6436,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2387 112),Z7617,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3620⟩,⟨⟨(R Z536 u9 9),Z5573,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1645 96),(R Z6770 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u118 Z2776 118),Z3878⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5788,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z2010,Z7033,Z2010,Z2010⟩,Z3048,Z4942⟩⟩,⟨⟨⟨Z152,Z5184,Z152,Z152⟩,⟨Z1201,Z6179,Z1201,Z1201⟩,⟨(R u48 Z2248 48),(R Z7318 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3412⟩,⟨⟨Z353,Z5317,Z353,Z353⟩,⟨(R u96 Z1458 96),Z6648,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2432 112),(R Z7821 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3699⟩,⟨⟨(R u13 Z634 13),Z5668,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6849,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,Z2819,Z4774⟩,⟨⟨(R Z983 u81 81),Z5842,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u48 Z2050 48),(R Z7064 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3138,Z4999⟩⟩,⟨⟨⟨Z184,Z5212,Z184,Z184⟩,⟨(R u25 Z1255 25),(R Z6258 u75 75),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2295,(R Z7393 u75 75),Z2295,Z2295⟩,Z3454⟩,⟨⟨Z470,Z5397,Z470,Z470⟩,⟨(R u96 Z1546 96),Z6713,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2477 112),Z3761⟩,⟨⟨(R Z720 u77 77),Z5706,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1814 u97 97),Z6903,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2933 113),Z4878⟩,⟨⟨Z1027,Z5954,Z1027,Z1027⟩,⟨Z2112,Z7138,Z2112,Z2112⟩,Z3222,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5107,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1121 u54 54),Z6048,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u122 Z2172 122),Z7208,(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3317⟩,⟨⟨(R Z270 u5 5),Z5261,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1379,(R Z6380 u116 116),Z1379,Z1379⟩,⟨(R u48 Z2351 48),(R Z7556 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3559⟩,⟨⟨(R Z507 u66 66),Z5508,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u96 Z1601 96),Z6747,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u50 Z2639 50),Z3862⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5748,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z6965 u116 116),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R (R Z3023 u51 51) u57 57),Z4927⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5147,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 Z1175 85),Z6118,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2214,Z7276,Z2214,Z2214⟩,Z3352⟩,⟨⟨Z310,Z5292,Z310,Z310⟩,⟨(R u32 Z1430 32),Z6574,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2401,Z7628,Z2401,Z2401⟩,Z3649⟩,⟨⟨Z588,Z5583,Z588,Z588⟩,⟨(R u96 Z1649 96),(R Z6778 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z3882⟩,⟨⟨Z941,Z5824,Z941,Z941⟩,⟨(R Z2024 u101 101),Z7040,(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R Z3074 u58 58),Z4966⟩⟩,⟨⟨⟨Z156,Z5191,Z156,Z156⟩,⟨(R u32 Z1218 32),Z6200,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2259 48),(R (R Z7326 u75 75) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3430⟩,⟨⟨Z374,Z5357,Z374,Z374⟩,⟨(R u85 Z1507 85),(R Z6660 u116 116),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2436 112),(R Z7842 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3706⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),Z5682,(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,⟨Z1770,(R Z6863 u116 116),Z1770,Z1770⟩,(R Z2834 u117 117),Z4779⟩,⟨⟨(R Z988 u81 81),Z5856,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u112 Z2067 112),Z7086,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3153 u117 117),Z5013⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5224,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1307,(R (R Z6270 u75 75) u116 116),Z1307,Z1307⟩,⟨(R u37 (R u13 Z2310 13) 37),Z7494,(R u37 (R u13 Z2310 13) 37),(R u37 (R u13 Z2310 13) 37)⟩,Z3467⟩,⟨⟨Z474,Z5411,Z474,Z474⟩,⟨(R u96 Z1556 96),Z6718,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2481 112),Z3820⟩,⟨⟨(R u13 Z735 13),Z5714,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨Z1828,(R Z6911 u116 116),Z1828,Z1828⟩,(R u122 Z2982 122),Z4897⟩,⟨⟨(R Z1039 u116 116),(R Z5968 u75 75),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z2130 u97 97),Z7144,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3248,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5122,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1126 85),Z6076,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u122 (R u98 Z2182 98) 122),Z7218,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,Z3323⟩,⟨⟨Z287,Z5266,Z287,Z287⟩,⟨(R (R Z1407 u75 75) u89 89),Z6398,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2361 48),Z7598,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3566⟩,⟨⟨Z517,Z5530,Z517,Z517⟩,⟨(R u96 Z1605 96),Z6755,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u50 Z2643 50),Z3869⟩,⟨⟨Z883,Z5777,Z883,Z883⟩,⟨(R u37 Z1980 37),(R Z7003 u116 116),(R u37 Z1980 37),(R u37 Z1980 37)⟩,Z3033,Z4931⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5167,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1186 85),(R Z6146 u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2232,Z7288,Z2232,Z2232⟩,Z3384⟩,⟨⟨(R Z323 u5 5),Z5301,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1444 96),Z6588,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2406 48),Z7778,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3661⟩,⟨⟨(R Z612 u75 75),Z5649,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1653 96),(R Z6800 u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2795,Z4745⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5828,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u48 Z2032 48),Z7049,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3103 u116 116),Z4973⟩⟩,⟨⟨⟨Z161,Z5196,Z161,Z161⟩,⟨(R u96 Z1235 96),Z6218,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2274 112),(R Z7363 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3437⟩,⟨⟨Z380,Z5363,Z380,Z380⟩,⟨(R u32 Z1522 32),(R Z6668 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2463 48),Z3713⟩,⟨⟨(R u13 Z678 13),Z5694,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6873 u116 116),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,(R Z2866 u54 54),Z4821⟩,⟨⟨Z993,Z5865,Z993,Z993⟩,⟨(R u112 Z2074 112),Z7093,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3158,Z5036⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5230,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1333 u58 58),(R Z6288 u75 75),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u37 (R u13 Z2315 13) 37),Z7500,(R u37 (R u13 Z2315 13) 37),(R u37 (R u13 Z2315 13) 37)⟩,Z3503⟩,⟨⟨Z479,Z5416,Z479,Z479⟩,⟨(R u96 Z1560 96),Z6727,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2485 112),Z3825⟩,⟨⟨(R u13 Z740 13),Z5727,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u98 Z1846 98),(R Z6918 u75 75),(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u122 Z2991 122),Z4907⟩,⟨⟨(R u85 Z1071 85),Z5994,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z2136,Z7157,Z2136,Z2136⟩,Z3260,Z5067⟩⟩⟩,⟨⟨⟨⟨Z88,Z5137,Z88,Z88⟩,⟨(R u118 (R u85 Z1130 85) 118),Z6088,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z2202,Z7225,Z2202,Z2202⟩,Z3327⟩,⟨⟨(R Z295 u66 66),Z5271,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1413,Z6422,Z1413,Z1413⟩,⟨(R u112 Z2375 112),Z7604,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3616⟩,⟨⟨Z529,Z5563,Z529,Z529⟩,⟨(R u32 Z1636 32),Z6762,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2647,Z3874⟩,⟨⟨(R u50 Z903 50),Z5782,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u37 Z1991 37),Z7018,(R u37 Z1991 37),(R u37 Z1991 37)⟩,Z3044,Z4935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5178,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z6168,Z1191,Z1191⟩,⟨(R Z2240 u75 75),(R Z7311 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3394⟩,⟨⟨Z349,Z5305,Z349,Z349⟩,⟨(R u96 Z1451 96),(R Z6629 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2428 112),(R Z7785 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3668⟩,⟨⟨Z617,Z5660,Z617,Z617⟩,⟨(R u96 Z1657 96),Z6811,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2808 u51 51) u53 53),Z4761⟩,⟨⟨Z972,Z5832,Z972,Z972⟩,⟨(R u48 Z2044 48),(R Z7055 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3115,Z4994⟩⟩,⟨⟨⟨Z174,Z5201,Z174,Z174⟩,⟨(R u96 Z1242 96),(R Z6238 u75 75),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2281 112),(R Z7381 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3446⟩,⟨⟨Z405,Z5371,Z405,Z405⟩,⟨(R u32 Z1532 32),Z6694,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2473 112),Z3756⟩,⟨⟨Z714,Z5699,Z714,Z714⟩,⟨Z1797,Z6894,Z1797,Z1797⟩,(R u122 (R u113 Z2921 113) 122),Z4847⟩,⟨⟨Z1016,Z5869,Z1016,Z1016⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7101 u116 116),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3182 u54 54),Z5046⟩⟩,⟨⟨⟨Z247,Z5250,Z247,Z247⟩,⟨(R u122 Z1351 122),Z6365,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R (R Z2343 u77 77) u101 101),Z7537,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3528⟩,⟨⟨Z491,Z5452,Z491,Z491⟩,⟨(R u32 Z1575 32),(R Z6732 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u50 (R u49 Z2526 49) 50),Z3830⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5738,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z6950,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,(R u122 (R Z2997 u114 114) 122),Z4915⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z6014,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z2159 u58 58),Z7169,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u48 (R u32 Z3274 32) 48),Z5071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z5087,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1116 u21 21),Z6036,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u98 Z2167 98),(R Z7186 u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z263,Z5257,Z263,Z263⟩,⟨(R u25 Z1374 25),Z6374,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2348,Z7551,Z2348,Z2348⟩,Z3553⟩,⟨⟨Z501,Z5488,Z501,Z501⟩,⟨(R u32 Z1582 32),(R Z6742 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2616 113),Z3859⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5745,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,Z6958,Z1924,Z1924⟩,Z3009,Z4924⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5144,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1148,(R Z6108 u75 75),Z1148,Z1148⟩,⟨Z2208,Z7264,Z2208,Z2208⟩,Z3337⟩,⟨⟨Z305,Z5287,Z305,Z305⟩,⟨(R u32 Z1424 32),Z6442,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2388 112),(R Z7619 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3644⟩,⟨⟨(R Z538 u9 9),Z5574,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1646 96),(R (R Z6773 u75 75) u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u118 Z2780 118),Z3879⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5816,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2020,Z7036,Z2020,Z2020⟩,Z3050,Z4944⟩⟩,⟨⟨⟨Z153,Z5185,Z153,Z153⟩,⟨(R u32 Z1203 32),Z6180,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2253 48),(R Z7319 u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3424⟩,⟨⟨Z354,Z5339,Z354,Z354⟩,⟨Z1466,Z6650,Z1466,Z1466⟩,⟨(R u112 Z2433 112),(R Z7822 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3701⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),Z5669,(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z6850 u116 116),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,Z2820,Z4775⟩,⟨⟨(R Z984 u81 81),Z5849,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u112 Z2058 112),(R Z7066 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3141,Z5001⟩⟩,⟨⟨⟨Z185,Z5217,Z185,Z185⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R Z6260 u75 75),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u37 (R u13 Z2304 13) 37),(R Z7394 u75 75),(R u37 (R u13 Z2304 13) 37),(R u37 (R u13 Z2304 13) 37)⟩,Z3455⟩,⟨⟨Z471,Z5406,Z471,Z471⟩,⟨(R u96 Z1547 96),Z6714,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2478 112),Z3762⟩,⟨⟨(R Z721 u77 77),Z5707,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1815 u97 97),Z6904,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2936 113),Z4889⟩,⟨⟨Z1029,Z5960,Z1029,Z1029⟩,⟨Z2113,(R Z7139 u116 116),Z2113,Z2113⟩,Z3234,Z5060⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5109,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u85 Z1122 85),Z6050,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u122 (R u98 Z2176 98) 122),Z7211,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,Z3319⟩,⟨⟨(R Z272 u5 5),Z5263,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1380,Z6388,Z1380,Z1380⟩,⟨(R u48 Z2352 48),Z7562,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3560⟩,⟨⟨(R Z509 u66 66),Z5524,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u96 Z1602 96),(R Z6748 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u50 Z2640 50),Z3863⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5750,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 Z1968 98),Z6969,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R (R Z3025 u51 51) u57 57),Z4928⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5151,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1178 85),Z6134,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2217,(R Z7279 u116 116),Z2217,Z2217⟩,Z3359⟩,⟨⟨Z318,Z5293,Z318,Z318⟩,⟨(R u32 Z1431 32),(R Z6578 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2402 48),Z7629,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3651⟩,⟨⟨Z590,Z5585,Z590,Z590⟩,⟨(R u96 Z1650 96),Z6793,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z3886⟩,⟨⟨Z944,Z5825,Z944,Z944⟩,⟨(R Z2025 u101 101),Z7044,(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R Z3075 u58 58),Z4967⟩⟩,⟨⟨⟨Z158,Z5192,Z158,Z158⟩,⟨(R u32 Z1221 32),Z6206,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2261 48),(R Z7328 u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3433⟩,⟨⟨Z377,Z5359,Z377,Z377⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z6665 u116 116),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2457 48),Z7851,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3707⟩,⟨⟨Z671,Z5684,Z671,Z671⟩,⟨Z1772,Z6865,Z1772,Z1772⟩,(R Z2835 u117 117),Z4787⟩,⟨⟨Z989,Z5859,Z989,Z989⟩,⟨(R u112 Z2070 112),Z7088,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3155 u117 117),Z5015⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5225,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u25 Z1309 25),(R (R Z6272 u75 75) u116 116),(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨(R u37 Z2312 37),(R Z7495 u116 116),(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3488⟩,⟨⟨Z475,Z5412,Z475,Z475⟩,⟨(R u96 Z1557 96),Z6722,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2482 112),Z3821⟩,⟨⟨(R u13 Z737 13),Z5715,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R Z1840 u34 34),Z6913,(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R u122 Z2984 122),Z4900⟩,⟨⟨(R Z1040 u116 116),Z5974,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2133 u97 97),(R Z7152 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3249,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5132,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1127 85),(R Z6078 u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2189,Z7220,Z2189,Z2189⟩,Z3324⟩,⟨⟨Z289,Z5267,Z289,Z289⟩,⟨(R Z1408 u89 89),Z6400,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2362 48),(R Z7599 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3613⟩,⟨⟨Z518,Z5550,Z518,Z518⟩,⟨(R u96 Z1606 96),Z6757,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u50 Z2644 50),Z3870⟩,⟨⟨Z897,Z5779,Z897,Z897⟩,⟨(R u37 Z1988 37),Z7007,(R u37 Z1988 37),(R u37 Z1988 37)⟩,Z3034,Z4932⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5170,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1187 85),(R Z6148 u116 116),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2236,Z7289,Z2236,Z2236⟩,Z3385⟩,⟨⟨(R Z326 u5 5),Z5302,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1445 96),Z6594,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2407 48),Z7780,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3663⟩,⟨⟨(R Z613 u75 75),Z5652,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1654 96),Z6802,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2796,Z4751⟩,⟨⟨Z967,Z5829,Z967,Z967⟩,⟨(R u48 Z2035 48),Z7051,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3105,Z4974⟩⟩,⟨⟨⟨Z164,Z5197,Z164,Z164⟩,⟨(R u96 Z1236 96),Z6226,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2275 112),(R (R Z7364 u75 75) u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3441⟩,⟨⟨Z401,Z5368,Z401,Z401⟩,⟨(R u32 Z1523 32),(R Z6669 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2465 48),Z3715⟩,⟨⟨(R u13 Z680 13),Z5695,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R (R Z1789 u33 33) u51 51),Z6884,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,(R u118 Z2869 118),Z4839⟩,⟨⟨Z996,Z5866,Z996,Z996⟩,⟨(R u112 Z2076 112),Z7094,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3179 u54 54) u58 58),Z5042⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1347,(R Z6290 u75 75),Z1347,Z1347⟩,⟨Z2327,Z7532,Z2327,Z2327⟩,Z3505⟩,⟨⟨(R Z484 u9 9),Z5417,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1561 96),Z6729,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2487 112),Z3827⟩,⟨⟨Z749,Z5730,Z749,Z749⟩,⟨(R u98 Z1848 98),(R Z6928 u75 75),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u122 (R Z2993 u114 114) 122),Z4909⟩,⟨⟨(R u85 Z1076 85),Z6002,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z2140,(R Z7159 u116 116),Z2140,Z2140⟩,Z3261,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5138,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z6094,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z2203,Z7226,Z2203,Z2203⟩,Z3328⟩,⟨⟨(R Z296 u66 66),Z5274,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1414 32),Z6424,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2376 112),(R Z7612 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3617⟩,⟨⟨Z531,Z5564,Z531,Z531⟩,⟨(R u32 Z1642 32),Z6763,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2648,Z3875⟩,⟨⟨(R Z904 u17 17),Z5784,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u37 Z1993 37),Z7020,(R u37 Z1993 37),(R u37 Z1993 37)⟩,Z3045,Z4936⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5181,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1192,(R Z6170 u75 75),Z1192,Z1192⟩,⟨Z2242,(R Z7313 u75 75),Z2242,Z2242⟩,Z3395⟩,⟨⟨Z350,Z5306,Z350,Z350⟩,⟨(R u96 Z1452 96),(R Z6632 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2429 112),(R Z7786 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3670⟩,⟨⟨(R u13 Z621 13),Z5661,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1658 96),(R Z6812 u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2810 u51 51) u53 53),Z4763⟩,⟨⟨Z979,Z5834,Z979,Z979⟩,⟨(R u48 Z2045 48),(R Z7059 u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3121,Z4996⟩⟩,⟨⟨⟨Z175,Z5202,Z175,Z175⟩,⟨(R u96 Z1244 96),(R Z6240 u75 75),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2285 112),(R (R Z7384 u75 75) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3447⟩,⟨⟨(R u65 Z441 65),Z5372,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1533 32),Z6696,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2474 112),Z3758⟩,⟨⟨Z715,Z5700,Z715,Z715⟩,⟨Z1798,(R Z6895 u116 116),Z1798,Z1798⟩,(R u122 (R u113 Z2924 113) 122),Z4848⟩,⟨⟨Z1017,Z5870,Z1017,Z1017⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7103,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3184 u54 54) u58 58),Z5053⟩⟩,⟨⟨⟨Z258,Z5252,Z258,Z258⟩,⟨(R u122 Z1352 122),Z6366,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R Z2344 u77 77),Z7538,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3530⟩,⟨⟨Z492,Z5459,Z492,Z492⟩,⟨(R u32 Z1576 32),Z6734,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2612 113),Z3852⟩,⟨⟨(R Z774 u77 77),Z5741,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u37 (R (R Z1893 u5 5) u33 33) 37),Z6952,(R u37 (R (R Z1893 u5 5) u33 33) 37),(R u37 (R (R Z1893 u5 5) u33 33) 37)⟩,(R u122 (R Z2998 u114 114) 122),Z4916⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z6022,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R (R Z2160 u34 34) u58 58),(R Z7174 u75 75),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,(R u48 (R u32 Z3280 32) 48),Z5072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5096,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1119 u21 21) u54 54),(R Z6038 u75 75),(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z7202,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z265,Z5259,Z265,Z265⟩,⟨(R u25 Z1375 25),Z6376,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u48 Z2349 48),(R Z7553 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3555⟩,⟨⟨Z504,Z5497,Z504,Z504⟩,⟨(R u96 Z1599 96),Z6744,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2617 113),Z3860⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5746,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6962,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z3018,Z4925⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5145,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z6114,Z1167,Z1167⟩,⟨Z2209,(R Z7272 u116 116),Z2209,Z2209⟩,Z3339⟩,⟨⟨Z308,Z5288,Z308,Z308⟩,⟨(R u32 Z1425 32),Z6444,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2389 112),(R Z7621 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3645⟩,⟨⟨Z565,Z5576,Z565,Z565⟩,⟨(R u96 Z1647 96),(R Z6775 u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z3880⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5817,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2021,(R Z7037 u75 75),Z2021,Z2021⟩,Z3051,Z4946⟩⟩,⟨⟨⟨Z154,Z5186,Z154,Z154⟩,⟨(R u32 Z1209 32),Z6182,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2254 48),(R Z7323 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3427⟩,⟨⟨Z359,Z5353,Z359,Z359⟩,⟨(R u25 (R u13 Z1485 13) 25),Z6652,(R u25 (R u13 Z1485 13) 25),(R u25 (R u13 Z1485 13) 25)⟩,⟨(R u112 Z2434 112),Z7828,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3703⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z5671,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6854,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,Z2823,Z4776⟩,⟨⟨(R Z985 u81 81),Z5852,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u112 Z2061 112),(R Z7067 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3147,Z5004⟩⟩,⟨⟨⟨Z186,Z5220,Z186,Z186⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z6266 u75 75),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u37 Z2306 37),(R Z7397 u75 75),(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3456⟩,⟨⟨Z472,Z5408,Z472,Z472⟩,⟨(R u96 Z1548 96),(R Z6715 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2479 112),Z3763⟩,⟨⟨Z723,Z5712,Z723,Z723⟩,⟨(R Z1817 u97 97),Z6908,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u122 Z2978 122),Z4892⟩,⟨⟨(R Z1037 u116 116),Z5962,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2116,Z7141,Z2116,Z2116⟩,Z3235,Z5061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5113,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1124 85),Z6066,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u122 (R u98 Z2179 98) 122),Z7213,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,Z3320⟩,⟨⟨Z281,Z5264,Z281,Z281⟩,⟨Z1395,Z6396,Z1395,Z1395⟩,⟨(R u48 Z2359 48),Z7563,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3561⟩,⟨⟨(R Z510 u66 66),Z5526,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u96 Z1603 96),Z6750,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u50 Z2641 50),Z3866⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5751,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6970,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,Z3030,Z4929⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5160,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,Z6136,Z1181,Z1181⟩,⟨Z2226,(R Z7281 u116 116),Z2226,Z2226⟩,Z3372⟩,⟨⟨Z320,Z5298,Z320,Z320⟩,⟨(R u32 Z1432 32),(R Z6580 u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2404 48),Z7632,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3653⟩,⟨⟨Z591,Z5597,Z591,Z591⟩,⟨(R u96 Z1651 96),Z6797,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u118 (R Z2786 u114 114) 118),Z4734⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5826,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R Z2027 u101 101),Z7046,(R Z2027 u101 101),(R Z2027 u101 101)⟩,(R Z3078 u58 58),Z4968⟩⟩,⟨⟨⟨Z159,Z5193,Z159,Z159⟩,⟨(R u96 Z1229 96),Z6208,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2269 112),(R Z7330 u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3434⟩,⟨⟨Z378,Z5360,Z378,Z378⟩,⟨(R u32 Z1520 32),(R Z6666 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2461 48),Z3708⟩,⟨⟨(R u13 Z676 13),Z5687,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1783,(R Z6870 u116 116),Z1783,Z1783⟩,(R Z2837 u117 117),Z4789⟩,⟨⟨Z990,Z5862,Z990,Z990⟩,⟨(R u112 Z2071 112),(R Z7089 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3156 u117 117),Z5030⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5227,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u25 Z1312 25),(R Z6278 u75 75),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u37 (R u13 Z2313 13) 37),Z7497,(R u37 (R u13 Z2313 13) 37),(R u37 (R u13 Z2313 13) 37)⟩,Z3500⟩,⟨⟨Z476,Z5413,Z476,Z476⟩,⟨(R u96 Z1558 96),Z6724,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2483 112),Z3823⟩,⟨⟨(R u13 Z738 13),Z5716,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R Z1844 u34 34),Z6915,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u122 Z2985 122),Z4903⟩,⟨⟨(R Z1041 u116 116),Z5978,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2134 u97 97),Z7154,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3250,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5133,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z6080 u116 116),(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2193,(R Z7221 u116 116),Z2193,Z2193⟩,Z3325⟩,⟨⟨Z293,Z5268,Z293,Z293⟩,⟨(R (R Z1409 u75 75) u89 89),Z6414,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2363 48),Z7601,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3614⟩,⟨⟨Z519,Z5560,Z519,Z519⟩,⟨Z1624,(R Z6758 u116 116),Z1624,Z1624⟩,Z2645,Z3871⟩,⟨⟨(R u50 Z898 50),Z5780,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u37 Z1989 37),Z7008,(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z3035,Z4933⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5172,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1189 85),Z6156,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2237 u75 75),Z7292,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3388⟩,⟨⟨Z347,Z5303,Z347,Z347⟩,⟨(R u96 Z1446 96),Z6596,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2409 48),Z7781,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3665⟩,⟨⟨(R Z614 u75 75),Z5658,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1655 96),Z6804,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2797,Z4757⟩,⟨⟨Z968,Z5830,Z968,Z968⟩,⟨(R u48 Z2039 48),Z7052,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3108,Z4983⟩⟩,⟨⟨⟨Z165,Z5198,Z165,Z165⟩,⟨(R u96 Z1238 96),Z6230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2279 112),(R Z7369 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3443⟩,⟨⟨Z403,Z5369,Z403,Z403⟩,⟨(R u32 Z1530 32),(R Z6670 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u48 Z2471 48),Z3716⟩,⟨⟨(R u13 Z681 13),Z5697,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨(R (R Z1791 u33 33) u51 51),Z6887,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,(R u118 Z2870 118),Z4841⟩,⟨⟨Z999,Z5867,Z999,Z999⟩,⟨Z2083,Z7098,Z2083,Z2083⟩,(R (R Z3180 u54 54) u58 58),Z5043⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5237,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u122 Z1348 122),(R Z6292 u75 75),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2333,(R Z7533 u116 116),Z2333,Z2333⟩,Z3506⟩,⟨⟨Z488,Z5425,Z488,Z488⟩,⟨Z1572,Z6730,Z1572,Z1572⟩,(R u113 Z2512 113),Z3828⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5731,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u98 Z1857 98),(R Z6930 u75 75),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u122 (R Z2994 u114 114) 122),Z4910⟩,⟨⟨(R u85 Z1082 85),(R Z6006 u116 116),(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2143,(R Z7161 u116 116),Z2143,Z2143⟩,Z3262,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5139,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u118 Z1134 118),Z6098,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2204,Z7258,Z2204,Z2204⟩,Z3331⟩,⟨⟨(R Z298 u66 66),Z5275,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1418 32),(R Z6426 u116 116),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2378 112),Z7614,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3618⟩,⟨⟨(R Z533 u9 9),Z5565,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1643 96),(R Z6765 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u118 Z2774 118),Z3876⟩,⟨⟨Z920,Z5785,Z920,Z920⟩,⟨Z1996,(R Z7023 u116 116),Z1996,Z1996⟩,Z3046,Z4938⟩⟩,⟨⟨⟨Z141,Z5182,Z141,Z141⟩,⟨Z1193,Z6177,Z1193,Z1193⟩,⟨(R u48 Z2243 48),(R (R Z7314 u75 75) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3397⟩,⟨⟨Z351,Z5309,Z351,Z351⟩,⟨(R u96 Z1456 96),Z6640,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2430 112),Z7793,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3675⟩,⟨⟨(R u13 Z622 13),Z5666,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u98 Z1749 98),Z6816,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R (R Z2813 u51 51) u53 53),Z4772⟩,⟨⟨Z980,Z5836,Z980,Z980⟩,⟨(R u48 Z2047 48),(R Z7061 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3130 u53 53) u57 57),Z4997⟩⟩,⟨⟨⟨Z176,Z5205,Z176,Z176⟩,⟨(R u96 Z1245 96),(R Z6242 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2286 112),(R (R Z7386 u75 75) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3449⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z5381,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u32 Z1534 32),Z6700,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2475 112),Z3759⟩,⟨⟨(R Z718 u77 77),Z5702,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1799,Z6899,Z1799,Z1799⟩,(R u122 (R u113 Z2927 113) 122),Z4851⟩,⟨⟨Z1018,Z5871,Z1018,Z1018⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7105,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u122 (R u118 Z3189 118) 122),Z5056⟩⟩,⟨⟨⟨Z260,Z5253,Z260,Z260⟩,⟨(R u122 Z1353 122),Z6367,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z7546 u116 116),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3531⟩,⟨⟨Z495,Z5482,Z495,Z495⟩,⟨(R u32 Z1579 32),Z6735,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2613 113),Z3854⟩,⟨⟨(R Z775 u75 75),Z5742,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R Z6953 u116 116),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,Z2999,Z4921⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z6030,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z7181 u75 75),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,(R u48 (R u32 Z3283 32) 48),Z5078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1120 u21 21) u54 54),Z6046,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u98 Z2171 98),Z7206,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R Z269 u5 5),Z5260,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u25 Z1376 25),(R Z6378 u116 116),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨(R u48 Z2350 48),(R Z7555 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3557⟩,⟨⟨(R Z506 u66 66),Z5505,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1600 96),Z6746,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2626 u116 116),Z3861⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5747,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6964,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,(R (R Z3021 u51 51) u57 57),Z4926⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5146,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1170 u21 21),Z6116,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2212,Z7274,Z2212,Z2212⟩,Z3341⟩,⟨⟨Z309,Z5291,Z309,Z309⟩,⟨(R u32 Z1426 32),Z6448,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2390 112),(R Z7622 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3647⟩,⟨⟨Z567,Z5580,Z567,Z567⟩,⟨(R u96 Z1648 96),(R Z6777 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z3881⟩,⟨⟨Z936,Z5823,Z936,Z936⟩,⟨Z2022,Z7039,Z2022,Z2022⟩,Z3052,Z4960⟩⟩,⟨⟨⟨Z155,Z5189,Z155,Z155⟩,⟨(R u32 Z1215 32),Z6198,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2255 48),(R Z7325 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3428⟩,⟨⟨Z360,Z5355,Z360,Z360⟩,⟨(R u85 Z1501 85),(R Z6658 u116 116),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2435 112),(R Z7839 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3704⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z5681,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,⟨Z1765,Z6855,Z1765,Z1765⟩,Z2832,Z4778⟩,⟨⟨(R Z986 u81 81),Z5855,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u112 Z2064 112),Z7082,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3152 u117 117),Z5007⟩⟩,⟨⟨⟨Z187,Z5223,Z187,Z187⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R Z6269 u75 75) u116 116),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u13 Z2308 13),Z7492,(R u13 Z2308 13),(R u13 Z2308 13)⟩,Z3458⟩,⟨⟨Z473,Z5410,Z473,Z473⟩,⟨(R u96 Z1549 96),Z6717,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2480 112),Z3764⟩,⟨⟨Z724,Z5713,Z724,Z724⟩,⟨Z1818,Z6910,Z1818,Z1818⟩,(R u122 Z2979 122),Z4893⟩,⟨⟨(R Z1038 u116 116),(R Z5966 u75 75),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z2121,Z7143,Z2121,Z2121⟩,Z3236,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z6074,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u98 Z2180 98),Z7214,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3321⟩,⟨⟨Z282,Z5265,Z282,Z282⟩,⟨Z1404,Z6397,Z1404,Z1404⟩,⟨(R u48 Z2360 48),Z7566,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3564⟩,⟨⟨(R Z511 u66 66),Z5529,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u96 Z1604 96),Z6751,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u50 Z2642 50),Z3868⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5768,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1977,Z7002,Z1977,Z1977⟩,Z3032,Z4930⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5166,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1185 85),Z6142,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2229,(R Z7282 u116 116),Z2229,Z2229⟩,Z3380⟩,⟨⟨(R Z322 u5 5),Z5299,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1440 96),Z6586,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2405 48),(R Z7776 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3656⟩,⟨⟨Z605,Z5603,Z605,Z605⟩,⟨(R u96 Z1652 96),Z6799,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2787,Z4739⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5827,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z2028,(R Z7047 u116 116),Z2028,Z2028⟩,(R u122 Z3081 122),Z4969⟩⟩,⟨⟨⟨Z160,Z5195,Z160,Z160⟩,⟨(R u96 Z1232 96),(R Z6212 u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2273 112),(R Z7331 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3436⟩,⟨⟨Z379,Z5362,Z379,Z379⟩,⟨(R u32 Z1521 32),(R Z6667 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2462 48),Z3710⟩,⟨⟨(R u13 Z677 13),Z5692,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6872 u116 116),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,(R Z2839 u117 117),Z4814⟩,⟨⟨Z992,Z5864,Z992,Z992⟩,⟨(R u112 Z2073 112),Z7091,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3157 u117 117),Z5031⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5229,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u25 Z1315 25),(R Z6280 u75 75),(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u13 Z2314 13),Z7499,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3501⟩,⟨⟨Z478,Z5414,Z478,Z478⟩,⟨(R u96 Z1559 96),(R Z6725 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2484 112),Z3824⟩,⟨⟨(R u13 Z739 13),Z5720,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u98 Z1845 98),Z6916,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u122 Z2988 122),Z4904⟩,⟨⟨(R u85 Z1070 85),Z5980,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2135 u97 97),Z7156,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3251,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5136,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1129 85),Z6086,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2201,Z7223,Z2201,Z2201⟩,Z3326⟩,⟨⟨(R Z294 u66 66),Z5270,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1411 u75 75),Z6416,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u48 Z2364 48),Z7603,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3615⟩,⟨⟨Z522,Z5561,Z522,Z522⟩,⟨(R u32 Z1635 32),Z6760,(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2646,Z3873⟩,⟨⟨(R u50 Z899 50),Z5781,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u37 Z1990 37),(R Z7016 u116 116),(R u37 Z1990 37),(R u37 Z1990 37)⟩,Z3041,Z4934⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5173,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1190 85),Z6164,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2238 u75 75),(R Z7307 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3393⟩,⟨⟨Z348,Z5304,Z348,Z348⟩,⟨(R u96 Z1450 96),Z6600,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2411 48),(R Z7783 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3666⟩,⟨⟨(R Z616 u75 75),Z5659,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1656 96),Z6805,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2807,Z4760⟩,⟨⟨Z970,Z5831,Z970,Z970⟩,⟨(R u48 Z2041 48),(R Z7054 u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3109,Z4992⟩⟩,⟨⟨⟨Z173,Z5199,Z173,Z173⟩,⟨(R u96 Z1241 96),Z6232,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2280 112),(R (R Z7377 u75 75) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3445⟩,⟨⟨Z404,Z5370,Z404,Z404⟩,⟨(R u32 Z1531 32),(R Z6672 u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2472 112),Z3719⟩,⟨⟨Z697,Z5698,Z697,Z697⟩,⟨Z1796,Z6892,Z1796,Z1796⟩,(R Z2891 u116 116),Z4843⟩,⟨⟨Z1005,Z5868,Z1005,Z1005⟩,⟨Z2084,Z7100,Z2084,Z2084⟩,(R Z3181 u58 58),Z5045⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5248,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u122 Z1349 122),Z6350,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R Z2342 u101 101),Z7535,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3527⟩,⟨⟨Z489,Z5429,Z489,Z489⟩,⟨(R u32 Z1573 32),Z6731,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z3829⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5733,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R Z1869 u116 116),Z6946,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u122 (R Z2996 u114 114) 122),Z4913⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R Z6008 u116 116),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R Z2158 u34 34),(R Z7162 u116 116),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3264,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5141,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u118 Z1139 118),Z6102,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2205,(R Z7259 u116 116),Z2205,Z2205⟩,Z3333⟩,⟨⟨(R Z299 u66 66),Z5280,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1419 32),(R Z6428 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2385 112),Z7616,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3619⟩,⟨⟨(R Z534 u9 9),Z5566,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1644 96),(R Z6766 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u118 Z2775 118),Z3877⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5787,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z2009,(R Z7026 u116 116),Z2009,Z2009⟩,Z3047,Z4940⟩⟩,⟨⟨⟨Z147,Z5183,Z147,Z147⟩,⟨Z1199,Z6178,Z1199,Z1199⟩,⟨(R u48 Z2247 48),(R Z7316 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3399⟩,⟨⟨Z352,Z5312,Z352,Z352⟩,⟨(R u96 Z1457 96),Z6646,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2431 112),(R Z7819 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3677⟩,⟨⟨(R u13 Z628 13),Z5667,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6817,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2818,Z4773⟩,⟨⟨Z981,Z5841,Z981,Z981⟩,⟨(R u48 Z2048 48),(R (R Z7062 u75 75) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3131 u53 53) u57 57),Z4998⟩⟩,⟨⟨⟨Z177,Z5211,Z177,Z177⟩,⟨(R u96 Z1247 96),(R Z6244 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2287 112),(R (R Z7387 u75 75) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3452⟩,⟨⟨Z459,Z5391,Z459,Z459⟩,⟨(R u32 Z1535 32),Z6712,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2476 112),Z3760⟩,⟨⟨(R Z719 u77 77),Z5704,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1801,(R Z6901 u75 75),Z1801,Z1801⟩,(R u113 Z2930 113),Z4854⟩,⟨⟨Z1021,Z5872,Z1021,Z1021⟩,⟨Z2110,Z7106,Z2110,Z2110⟩,Z3211,Z5057⟩⟩,⟨⟨⟨Z261,Z5254,Z261,Z261⟩,⟨(R Z1354 u89 89),Z6368,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7548,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3533⟩,⟨⟨Z497,Z5483,Z497,Z497⟩,⟨(R u32 Z1580 32),Z6739,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u113 Z2614 113),Z3855⟩,⟨⟨Z777,Z5743,Z777,Z777⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z6955,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,Z3005,Z4922⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z6034,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z7182 u75 75) u116 116),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,(R u48 (R u32 Z3284 32) 48),Z5082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22401 ok22401)
