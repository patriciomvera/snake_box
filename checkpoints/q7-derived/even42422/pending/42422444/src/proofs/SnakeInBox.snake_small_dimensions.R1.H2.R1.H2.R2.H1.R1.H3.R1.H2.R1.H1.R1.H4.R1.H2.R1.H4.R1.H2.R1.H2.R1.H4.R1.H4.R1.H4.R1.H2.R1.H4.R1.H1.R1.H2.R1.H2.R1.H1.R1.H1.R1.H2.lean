import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26195 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 1116982327450206224) (lf 2113540) (lf 2113540)) (node (lf 100067236438178) (lf 6198817661073102192664) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027432077) (lf 76969169731596) (lf 14027432077) (lf 14027432077)) (lf 68727329169461)) (node (node (lf 112710479126669) (lf 1144003926154002462) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071961176731410574) (lf 9298086850338686091310) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 8781559984283183562766) (lf 1744981) (lf 1744981)) (lf 2105597)) (node (node (lf 10182981059645284720644) (lf 837769597188259894) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639449) (lf 90163309215777) (lf 3825639449) (lf 3825639449)) (node (lf 14832853195) (lf 1098960780235522070) (lf 14832853195) (lf 14832853195)) (lf 3244331)) (node (node (lf 85835946946058649289785356) (lf 1135039058432458864) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325167) (lf 630578715964833800) (lf 17114325167) (lf 17114325167)) (node (lf 1810649) (lf 130849266090026) (lf 1810649) (lf 1810649)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 900809545872900120) (lf 2483134469) (lf 2483134469)) (node (lf 11879653541) (lf 7600833261072361553944) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 78068681179150) (lf 114912858300559) (lf 114912858300559)) (lf 16644751542)) (node (node (lf 1216014782356914191) (lf 1134999476013858856) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16174686383) (lf 10805673996) (lf 16174686383) (lf 16174686383)) (node (lf 12617996333166656897046) (lf 1071946878649925652) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3514795)) (node (node (lf 963857191877664914) (lf 981886984287633466) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 34638576115755) (lf 11141390374) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 111061009776666) (lf 6241820701) (lf 6241820701)) (lf 3359031)) (node (node (lf 86441664234464075638292494) (lf 8043465042451602014224) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1548449) (lf 74769609424904) (lf 1548449) (lf 1548449)) (node (lf 16711753897) (lf 1098987168514752562) (lf 16711753897) (lf 16711753897)) (lf 3252619))) (node (node (node (lf 110510650499205) (lf 837759151358033948) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124898341) (lf 9371657643955939688476) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465229) (lf 7305604285601620901902) (lf 5436465229) (lf 5436465229)) (lf 17047716058)) (node (node (lf 927837191354310794) (lf 1135001675037114412) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64324987412517) (lf 909805195020738574) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 13288128532) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 1269787) (lf 981896879892283468) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 115459526115370) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 945846087204618276) (lf 8523604059) (lf 8523604059)) (lf 3293511)) (node (node (lf 270367) (lf 6862900443329807499280) (lf 270367) (lf 270367)) (node (lf 963883583378350274) (lf 9127149576) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 69826572574767) (lf 9003083075740035301450) (lf 69826572574767) (lf 69826572574767)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 878297595452440606) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 8043555122140730982430) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432081) (lf 78068681359374) (lf 14027432081) (lf 14027432081)) (lf 16980549821)) (node (node (lf 7674566190327676371080) (lf 1135002774548742190) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 88520752709654) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368537) (lf 90170020102166) (lf 14564368537) (lf 14564368537)) (lf 3490077)) (node (node (lf 120407060603019) (lf 1080980469741125716) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341791) (lf 17248927854) (lf 4228341791) (lf 4228341791)) (node (lf 14966972575) (lf 11140481062) (lf 14966972575) (lf 14966972575)) (lf 3440975)) (node (node (lf 3020201989) (lf 7896161305839299887120) (lf 3020201989) (lf 3020201989)) (node (lf 181424653697099) (lf 8781289767206029213708) (lf 181424653697099) (lf 181424653697099)) (lf 13577380161132323012656) (lf 878296495001272336)))) (node (node (node (node (lf 1597573) (lf 878287699444989976) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 6862900447727854010392) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 1071933684510507020) (lf 44535523139655) (lf 44535523139655)) (lf 139104664330421)) (node (node (lf 6346382602072256233604) (lf 819747502097350696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719401) (lf 725156514947497992) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206611) (lf 747680004065902612) (lf 134705007206611) (lf 134705007206611)) (lf 3195139)) (node (node (lf 47830836387863) (lf 954863187500105782) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 17248321572) (lf 12416639145) (lf 12416639145)) (node (lf 14967070875) (lf 130851950936086) (lf 14967070875) (lf 14967070875)) (lf 3391789)) (node (node (lf 103914386186381) (lf 1144052854756982908) (lf 103914386186381) (lf 103914386186381)) (node (lf 516129) (lf 76974940848136) (lf 516129) (lf 516129)) (node (lf 1777873) (lf 15972810794) (lf 1777873) (lf 1777873)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 981874339165716504) (lf 11074117765) (lf 11074117765)) (node (lf 11879653513) (lf 9150359763266782461976) (lf 11879653513) (lf 11879653513)) (node (lf 122609439695047) (lf 6051207674188580175886) (lf 122609439695047) (lf 122609439695047)) (lf 13872528070710125068344)) (node (node (lf 96216999387275) (lf 819749701120606252) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879653521) (lf 1071945231396356108) (lf 11879653521) (lf 11879653521)) (node (lf 14564384979) (lf 945847186716147732) (lf 14564384979) (lf 14564384979)) (lf 3211529)) (node (node (lf 1253401) (lf 1144016570873266234) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 909818389160312865) (lf 12685107355) (lf 12685107355)) (node (lf 14832853205) (lf 8781559990880253329434) (lf 14832853205) (lf 14832853205)) (lf 3522875)) (node (node (lf 87421577519247) (lf 6420169578360718196752) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105529) (lf 6124994647185017716744) (lf 2105529) (lf 2105529)) (node (lf 16644636840) (lf 1099009158747635762) (lf 16644636840) (lf 16644636840)) (lf 3449251))) (node (node (node (lf 110511187435657) (lf 927848736091652124) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 7822338307344378200092) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436448841) (lf 738668407033200654) (lf 5436448841) (lf 5436448841)) (lf 17047437498)) (node (node (lf 82209907429036952849072136) (lf 819750800632234030) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93091568025198314593222676) (lf 1071945231530573838) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385289) (lf 16375513108) (lf 5973385289) (lf 5973385289)) (lf 3375385)) (node (node (lf 50031738740763) (lf 1144026466477916236) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 1318962) (lf 12685107357) (lf 12685107357)) (node (lf 6376054815) (lf 115459727441956) (lf 6376054815) (lf 6376054815)) (lf 3490121)) (node (node (lf 1319071) (lf 7895918111459421437968) (lf 1319071) (lf 1319071)) (node (lf 1646665) (lf 1071931485487251464) (lf 1646665) (lf 1646665)) (lf 1648386740299874350) (lf 3441023))) (node (node (node (lf 42333143965709) (lf 878304192522305566) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169870) (lf 9297942726354516951070) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855378520966094717072) (lf 9529868302) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 14093889002892771967038)) (node (node (lf 10403111059) (lf 900818892459933748) (lf 10403111059) (lf 10403111059)) (node (lf 12416639127) (lf 891795194289332246) (lf 12416639127) (lf 12416639127)) (node (lf 9150562459341049888920) (lf 91269531746326) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3473695)) (node (node (lf 102815008776331) (lf 1144030864524427348) (lf 102815008776331) (lf 102815008776331)) (node (lf 8523341879) (lf 909835981346619425) (lf 8523341879) (lf 8523341879)) (node (lf 778321) (lf 1098969576328544294) (lf 778321) (lf 778321)) (lf 3227987)) (node (node (lf 6641602578041397330052) (lf 6420169582758764707864) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8043708269824413548682) (lf 76969169551372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194289) (lf 819744752043212816)))) (node (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 8043492068447412797464) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232104534031) (lf 115458116829196) (lf 52232104534031) (lf 52232104534031)) (lf 138554908508340)) (node (node (lf 7527046286980775231620) (lf 927833893154439208) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 909815644542287880) (lf 3288702993) (lf 3288702993)) (node (lf 134154915848402) (lf 10334978068) (lf 134154915848402) (lf 134154915848402)) (lf 3260675)) (node (node (lf 1252047979033067543) (lf 1080963977066709046) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622745) (lf 945846087204503585) (lf 12416622745) (lf 12416622745)) (node (lf 8191345281055680184474) (lf 9002749782979330211866) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522863)) (node (node (lf 846764701413228684) (lf 6346364587667236257808) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96718788214909369626001440) (lf 639585916695986184) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 1099009158747635754) (lf 1712289) (lf 1712289)) (lf 3309935))) (node (node (node (lf 40133852274697) (lf 1144003925751349272) (lf 40133852274697) (lf 40133852274697)) (node (lf 1342104577880981547) (lf 6346391615862070296604) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 131406606491791) (lf 7305586271203111387150) (lf 131406606491791) (lf 131406606491791)) (lf 2040025)) (node (node (lf 113811198713999) (lf 927836092177694764) (lf 113811198713999) (lf 113811198713999)) (node (lf 32439284441139) (lf 1157516373229092878) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564384919) (lf 344084) (lf 14564384919) (lf 14564384919)) (lf 3260687)) (node (node (lf 84628054252200188107194376) (lf 963880282359513160) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 1071947981584711718) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 7453232293481722200100) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 122606218076303) (lf 7895909104260166680592) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630403) (lf 8781325793804024987656) (lf 1630403) (lf 1630403)) (node (lf 16980222125) (lf 134153707094086) (lf 16980222125) (lf 16980222125)) (lf 3187075))) (node (node (node (lf 900803498022609028) (lf 1080953531236483100) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11611185293) (lf 6862945487022662680606) (lf 11611185293) (lf 11611185293)) (node (lf 5436416017) (lf 8781388847497343172622) (lf 5436416017) (lf 5436416017)) (lf 14020102025498824769596)) (node (node (lf 114908697059469) (lf 927837191689322542) (lf 114908697059469) (lf 114908697059469)) (node (lf 1098981675520925860) (lf 90162369667092) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973286937) (lf 1099009158747635732) (lf 5973286937) (lf 5973286937)) (lf 3522841)) (node (node (lf 1270064576834289691) (lf 981897981551394894) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 130850541649970) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 7748524313849688014884) (lf 14967070935) (lf 14967070935)) (lf 3260747)) (node (node (lf 1351843) (lf 7822176171160722800656) (lf 1351843) (lf 1351843)) (node (lf 14564270279) (lf 115457848393736) (lf 14564270279) (lf 14564270279)) (lf 140203773255855) (lf 734170311808974864))) (node (node (node (lf 9887797121270329483268) (lf 927848736225869854) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 131403519221903) (lf 7822257243650597011486) (lf 131403519221903) (lf 131403519221903)) (node (lf 185823505580115) (lf 1098956382189010958) (lf 185823505580115) (lf 185823505580115)) (lf 17114718399)) (node (node (lf 15944596496389) (lf 954862087988478004) (lf 15944596496389) (lf 15944596496389)) (node (lf 12282290327) (lf 747686059164614682) (lf 12282290327) (lf 12282290327)) (node (lf 51133398212635) (lf 8781397859094644441110) (lf 51133398212635) (lf 51133398212635)) (lf 3211559)) (node (node (lf 6862900449933387776138) (lf 1117010366271782998) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325111) (lf 1071965573770756166) (lf 12819325111) (lf 12819325111)) (node (lf 729121) (lf 130853024677926) (lf 729121) (lf 729121)) (lf 3359063)) (node (node (lf 1368103) (lf 7526974227183351070744) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 82472767504396) (lf 1679437) (lf 1679437)) (lf 16174948529) (lf 918823943845543952)))) (node (node (node (node (lf 872488965) (lf 810737553325326360) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 9371657641756916432920) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 7748524300655548481548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16711868599)) (node (node (lf 43432789811215) (lf 963862690173468712) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 76974471151628) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587207) (lf 90163309215764) (lf 48934106587207) (lf 48934106587207)) (lf 3326211)) (node (node (lf 118209782161559) (lf 918836589504331834) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 141298384584742) (lf 16711622809) (lf 16711622809)) (node (lf 8389369947) (lf 10335109146) (lf 8389369947) (lf 8389369947)) (lf 3277107)) (node (node (lf 990895282853224588) (lf 7526956208386795044880) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564833) (lf 9002650693891923230728) (lf 1564833) (lf 1564833)) (node (lf 958501) (lf 15972810802) (lf 958501) (lf 958501)) (lf 3457393))) (node (node (node (lf 9740205143287027277828) (lf 774708756574732316) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 163831125229611) (lf 7895918118056491204636) (lf 163831125229611) (lf 163831125229611)) (node (lf 8781650092566125297806) (lf 6125012664882062114830) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114833115)) (node (node (lf 113811198828687) (lf 963864889196724268) (lf 113811198828687) (lf 113811198828687)) (node (lf 1482805) (lf 9529729038) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 108856349179924) (lf 122609976533143) (lf 122609976533143)) (lf 3457297)) (node (node (lf 828750302635278472) (lf 1135017068199903304) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074925) (lf 1318954) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 1071946878649974820) (lf 16980353181) (lf 16980353181)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 6198817656675055681552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47834058006599) (lf 90169080578056) (lf 47834058006599) (lf 47834058006599)) (node (lf 16913105068) (lf 130855977467986) (lf 16913105068) (lf 16913105068)) (lf 3416479))) (node (node (node (lf 9597722763) (lf 756694358199435294) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 7527046288075924013086) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948559) (lf 7305658328797149446158) (lf 16174948559) (lf 16174948559)) (lf 2072797)) (node (node (lf 97316510998665) (lf 963865988708352046) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 111055640731668) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 8781343815899115896854) (lf 16711885015) (lf 16711885015)) (lf 3375389)) (node (node (lf 120407194837147) (lf 1135020368882270286) (lf 120407194837147) (lf 120407194837147)) (node (lf 9298010295745849426076) (lf 13557309514) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14967038159) (lf 9002956954059747770404) (lf 14967038159) (lf 14967038159)) (lf 3391821)) (node (node (lf 3020234789) (lf 7600842263873569800208) (lf 3020234789) (lf 3020234789)) (node (lf 972891882211819656) (lf 8781559980984648679432) (lf 972891882211819656) (lf 972891882211819656)) (lf 1144046262788145326) (lf 734173610343907344))) (node (node (node (lf 95118293049483) (lf 981874339568369694) (lf 95118293049483) (lf 95118293049483)) (node (lf 131404458745999) (lf 6862999537914772619308) (lf 131404458745999) (lf 131404458745999)) (node (lf 8043744303020015894674) (lf 130851414065166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1056893)) (node (node (lf 46730922074117) (lf 1080962877555081268) (lf 46730922074117) (lf 46730922074117)) (node (lf 3825655849) (lf 891801247240732698) (lf 3825655849) (lf 3825655849)) (node (lf 12765570287955625000986) (lf 945838390623158294) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3424553)) (node (node (lf 8043618171440365453450) (lf 1117012565295038554) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819292335) (lf 1071967772794011722) (lf 12819292335) (lf 12819292335)) (node (lf 1827033) (lf 9002920926362240368678) (lf 1827033) (lf 1827033)) (lf 3440987)) (node (node (lf 161631833538599) (lf 8855139800492854706200) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027432139) (lf 9002749775282748817420) (lf 14027432139) (lf 14027432139)) (lf 68727597867061) (lf 954870333050617872))))) (node (node (node (node (node (lf 1138821) (lf 1134996725959720976) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 6346391613663047041048) (lf 1384489) (lf 1384489)) (node (lf 14832738445) (lf 9395585036) (lf 14832738445) (lf 14832738445)) (lf 139104933028053)) (node (node (lf 112711552868493) (lf 774711505823563816) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664227982) (lf 9297996781644673400884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369429) (lf 8781596013080202592270) (lf 48933972369429) (lf 48933972369429)) (lf 2105593)) (node (node (lf 10182981059645553156100) (lf 900819991971561526) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 8120639541) (lf 11006148641) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 108861718052886) (lf 14832853147) (lf 14832853147)) (lf 3260715)) (node (node (lf 85837127663781805736280084) (lf 1144046257687216240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325151) (lf 6051162634893771505672) (lf 17114325151) (lf 17114325151)) (node (lf 1810641) (lf 13288128554) (lf 1810641) (lf 1810641)) (lf 3440993))) (node (node (node (lf 2483200005) (lf 927831143637172248) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 7822194189957278826520) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967751) (lf 9529622542) (lf 131405666967751) (lf 131405666967751)) (lf 17047404726)) (node (node (lf 1216014783430656015) (lf 1144006675268616232) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879686313) (lf 891789696731193356) (lf 11879686313) (lf 11879686313)) (node (lf 12617969311018801217558) (lf 91262820859924) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3547567)) (node (node (lf 963870386017198226) (lf 1080966176089964602) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 32439015923739) (lf 11141128230) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369933) (lf 115459056353306) (lf 8389369933) (lf 8389369933)) (lf 3359035)) (node (node (lf 86441664369572614550798358) (lf 9297843639466133225488) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105533) (lf 74770146295816) (lf 2105533) (lf 2105533)) (node (lf 16644964552) (lf 1071967769371164722) (lf 16644964552) (lf 16644964552)) (lf 3375481))) (node (node (node (lf 92919001325701) (lf 900809546141335580) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465225) (lf 7453178238191565750286) (lf 5436465225) (lf 5436465225)) (lf 17047716026)) (node (node (lf 1187857) (lf 1144008874291871788) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 909815644944941070) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401685) (lf 13556596756) (lf 5973401685) (lf 5973401685)) (lf 3211543)) (node (node (lf 32437673631771) (lf 1080976071694614604) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 130852689133610) (lf 8389107741) (lf 8389107741)) (node (lf 6376087583) (lf 1071946878650040356) (lf 6376087583) (lf 6376087583)) (lf 3342663)) (node (node (lf 270365) (lf 7526983229984559317008) (lf 270365) (lf 270365)) (node (lf 113263121064130) (lf 9127215112) (lf 113263121064130) (lf 113263121064130)) (lf 62129856700463) (lf 3359103))) (node (node (node (lf 13624369291) (lf 810737553727979550) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 6641611579735509680158) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948553) (lf 9529802766) (lf 16174948553) (lf 16174948553)) (lf 1720445434923434078)) (node (node (lf 7674638256168252850316) (lf 1144009973803499566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437260579666835849238) (lf 10066599958) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16711885001) (lf 8781388851895389683734) (lf 16711885001) (lf 16711885001)) (lf 3359007)) (node (node (lf 120409073885339) (lf 1080980471888609364) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 16375513121) (lf 8523341883) (lf 8523341883)) (node (lf 17114587295) (lf 909818389160411174) (lf 17114587295) (lf 17114587295)) (lf 3457359)) (node (node (lf 3557072901) (lf 5829873772398985314328) (lf 3557072901) (lf 3557072901)) (node (lf 181425459003467) (lf 9002650696090946486284) (lf 181425459003467) (lf 181425459003467)) (lf 1657395039200477232) (lf 783715955024183312)))) (node (node (node (node (lf 1204363) (lf 734173610880778264) (lf 1204363) (lf 1204363)) (node (lf 89462576903014139050622984) (lf 7526983234382605828120) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 61028331806791) (lf 1098955282677383180) (lf 61028331806791) (lf 61028331806791)) (lf 138555110105300)) (node (node (lf 7526974222789667537028) (lf 837761900606865448) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719377) (lf 630578723279699976) (lf 3288719377) (lf 3288719377)) (node (lf 1098999269854716114) (lf 10066509844) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3219847)) (node (node (lf 47832447000599) (lf 954870335600754742) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 891802890870751265) (lf 12416639129) (lf 12416639129)) (node (lf 14698569931) (lf 134150485868566) (lf 14698569931) (lf 14698569931)) (lf 3506477)) (node (node (lf 121506572230797) (lf 5756068777307456864272) (lf 121506572230797) (lf 121506572230797)) (node (lf 499745) (lf 5534662808028219293704) (lf 499745) (lf 499745)) (node (lf 2105561) (lf 16375513130) (lf 2105561) (lf 2105561)) (lf 3539297))) (node (node (node (lf 1122313) (lf 1080953530968047640) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 7600842268271616311320) (lf 12416524425) (lf 12416524425)) (node (lf 113813078204559) (lf 6124994650483552600078) (lf 113813078204559) (lf 113813078204559)) (lf 1693423836756377656)) (node (node (lf 113809185431691) (lf 837764099630121004) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686377) (lf 693632416597884942) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 1071947978161569812) (lf 119311441748119) (lf 119311441748119)) (lf 3244301)) (node (node (lf 13745439023113) (lf 918844286085726280) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325083) (lf 909818394999078950) (lf 12819325083) (lf 12819325083)) (node (lf 14832853197) (lf 9002956948562189631514) (lf 14832853197) (lf 14832853197)) (lf 3350935)) (node (node (lf 105014032031895) (lf 7379400270195359711248) (lf 105014032031895) (lf 105014032031895)) (node (lf 1450145) (lf 82472499068936) (lf 1450145) (lf 1450145)) (node (lf 16980517069) (lf 111063962566726) (lf 16980517069) (lf 16980517069)) (lf 3473785))) (node (node (node (lf 110512261177481) (lf 954852741669879836) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686309) (lf 9298077833243826683932) (lf 11879686309) (lf 11879686309)) (node (lf 7583965261) (lf 738668407570071566) (lf 7583965261) (lf 7583965261)) (lf 1711438235534524508)) (node (node (lf 82209907429036952849055752) (lf 837765199141748782) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 134702591025317) (lf 1071934785297694734) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901717) (lf 1098987168514752532) (lf 8120901717) (lf 8120901717)) (lf 3408153)) (node (node (lf 1270046982769180699) (lf 954876381639639118) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091067) (lf 108856349179937) (lf 16980091067) (lf 16980091067)) (node (lf 8523604047) (lf 130852890460196) (lf 8523604047) (lf 8523604047)) (lf 3539273)) (node (node (lf 1319069) (lf 8043492064049366286352) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095304) (lf 1098953083654127624) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 140203907735759) (lf 3473791))) (node (node (node (lf 42334217707533) (lf 900809546275553310) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 6862999530218191224862) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1728595) (lf 891790796242960398) (lf 1728595) (lf 1728595)) (lf 2089199)) (node (node (lf 14161207443) (lf 918833290969448500) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 909809593067249686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7305658333195195957270) (lf 1794139) (lf 1794139)) (lf 3490079)) (node (node (lf 120407194820747) (lf 1144030866671910996) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228243487) (lf 909835987185123398) (lf 4228243487) (lf 4228243487)) (node (lf 778273) (lf 108862791794726) (lf 778273) (lf 778273)) (lf 3277139)) (node (node (lf 774711505958748292) (lf 6641530511643681980440) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 927853687049044106) (lf 9395404812) (lf 927853687049044106) (lf 927853687049044106)) (lf 16175194321) (lf 837759150552727568)))) (node (node (node (node (lf 1597587) (lf 878296495538143256) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 8855148807692109463576) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556239) (lf 130851279847436) (lf 61028197556239) (lf 61028197556239)) (lf 1135043461982617780)) (node (node (lf 7527046286980976582788) (lf 927848736896958504) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 639588115115261964) (lf 7583703085) (lf 7583703085)) (node (lf 134155184283858) (lf 1098962979258581012) (lf 134155184283858) (lf 134155184283858)) (lf 3285391)) (node (node (lf 100615582834835) (lf 1116992774085738550) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622837) (lf 1071946878649925665) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 91269800181786) (lf 1810525) (lf 1810525)) (lf 3162419)) (node (node (lf 990879889489084556) (lf 6420151563962208682000) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564861) (lf 639585917232857096) (lf 1564861) (lf 1564861)) (node (lf 9445732885817342951584) (lf 13288128562) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3342703))) (node (node (node (lf 40134926016521) (lf 734173611149213724) (lf 40134926016521) (lf 40134926016521)) (node (lf 1342104577880981547) (lf 6420178592157042720796) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8781650092566125297862) (lf 7453160223793056235534) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2039993)) (node (node (lf 96217938911371) (lf 927848737165393964) (lf 96217938911371) (lf 96217938911371)) (node (lf 168228903354419) (lf 88520215838734) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609976631495) (lf 130849266024468) (lf 122609976631495) (lf 122609976631495)) (lf 3375377)) (node (node (lf 101715094462601) (lf 981894680869027912) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124077) (lf 1157555957258895398) (lf 4094124077) (lf 4094124077)) (node (lf 16980353237) (lf 8781397866791225835556) (lf 16980353237) (lf 16980353237)) (lf 3473729)) (node (node (lf 105014031999119) (lf 8043483056850111528976) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 84671522357256) (lf 1663171) (lf 1663171)) (node (lf 16913400012) (lf 115462277578826) (lf 16913400012) (lf 16913400012)) (lf 3219847))) (node (node (node (lf 900812294115631236) (lf 1116982328255512604) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12684992653) (lf 6420241643651337650206) (lf 12684992653) (lf 12684992653)) (node (lf 7583965201) (lf 9002749776382260445198) (lf 7583965201) (lf 7583965201)) (lf 2072821)) (node (node (lf 97316511015049) (lf 927848737299611694) (lf 97316511015049) (lf 97316511015049)) (node (lf 134153036562613) (lf 270356) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901657) (lf 6125012669280108625942) (lf 8120901657) (lf 8120901657)) (lf 3244315)) (node (node (lf 87421711769747) (lf 1080977171206242382) (lf 87421711769747) (lf 87421711769747)) (node (lf 12684992669) (lf 13288128545) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 8781541981979301953572) (lf 14967070927) (lf 14967070927)) (lf 3293515)) (node (node (lf 1368227) (lf 6641602564839673528336) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 130851011411976) (lf 13490512009) (lf 13490512009)) (lf 139654084813006) (lf 878285499884830736))) (node (node (node (lf 86321394720907) (lf 954852741804097566) (lf 86321394720907) (lf 86321394720907)) (node (lf 105015105872015) (lf 9297996769550045495326) (lf 105015105872015) (lf 105015105872015)) (node (lf 185823505596499) (lf 108861181181966) (lf 185823505596499) (lf 185823505596499)) (lf 17114718431)) (node (node (lf 29139004497941) (lf 954870335466537012) (lf 29139004497941) (lf 29139004497941)) (node (lf 855785096552431766) (lf 10335035418) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 52232909905995) (lf 9002758787979561713686) (lf 52232909905995) (lf 52232909905995)) (lf 3309863)) (node (node (lf 8043492070650799079562) (lf 1135024764781297750) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 1157555959406379078) (lf 12819325103) (lf 12819325103)) (node (lf 663585) (lf 134151559610406) (lf 663585) (lf 663585)) (lf 3424599)) (node (node (lf 30239724216359) (lf 7600761203478323494936) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495245659191222346) (lf 84671790792716) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 16174948529) (lf 927831143100301328)))) (node (node (node (node (lf 1409359877) (lf 819744752580083736) (lf 1409359877) (lf 1409359877)) (node (lf 12416524455) (lf 6641602569237720039448) (lf 12416524455) (lf 12416524455)) (node (lf 100949364644900102929432590) (lf 8781541968785162420236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114521783)) (node (node (lf 43433863553039) (lf 981877088682983464) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 747686058225090572) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470535) (lf 11006148628) (lf 52232641470535) (lf 52232641470535)) (lf 3350935)) (node (node (lf 100615985488019) (lf 927843788759089210) (lf 100615985488019) (lf 100615985488019)) (node (lf 9150418326558640242840) (lf 91262820859937) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241869853) (lf 10335174682) (lf 6241869853) (lf 6241869853)) (lf 3309875)) (node (node (lf 1302559) (lf 7600743184681767469072) (lf 1302559) (lf 1302559)) (node (lf 2105535) (lf 675614712372822024) (lf 2105535) (lf 2105535)) (node (lf 16712081609) (lf 16375513138) (lf 16712081609) (lf 16712081609)) (lf 3482023))) (node (node (node (lf 9740205152083120300036) (lf 783715955829489692) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1417261) (lf 8043492070646436053020) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 693632410759413774) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114833083)) (node (node (lf 783713206245908618) (lf 981879287706239020) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 31339638579237) (lf 10805690382) (lf 31339638579237) (lf 31339638579237)) (node (lf 14967038103) (lf 115454224252948) (lf 14967038103) (lf 14967038103)) (lf 3490065)) (node (node (lf 972878685320454294) (lf 1144024267454660680) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4094074909) (lf 1056810) (lf 4094074909) (lf 4094074909)) (node (lf 9298154428528259072156) (lf 1098968476816850980) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3211591)) (node (node (lf 8191210140627843104910) (lf 6346391609265000529936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179225630408775) (lf 9002749773083725561864) (lf 179225630408775) (lf 179225630408775)) (node (lf 138554572898476) (lf 134154512400466) (lf 138554572898476) (lf 138554572898476)) (lf 3441021))) (node (node (node (lf 10403029131) (lf 774708756708950046) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 7600833264370896437278) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448465) (lf 7453232281387094294542) (lf 14027448465) (lf 14027448465)) (lf 2072765)) (node (node (lf 114908697043081) (lf 981880387217866798) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 111061479538708) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564384921) (lf 6125057705276382412822) (lf 14564384921) (lf 14564384921)) (lf 3391773)) (node (node (lf 102814874558611) (lf 1144027565989544014) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 14093533217) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 9003083054849314373668) (lf 17114587351) (lf 17114587351)) (lf 3457357)) (node (node (lf 3557105701) (lf 7822230214356251344912) (lf 3557105701) (lf 3557105701)) (node (lf 1663051) (lf 6051171644292049518604) (lf 1663051) (lf 1663051)) (lf 139654017433774) (lf 878288798419763216))) (node (node (node (lf 112710479093899) (lf 1080953531370700830) (lf 112710479093899) (lf 112710479093899)) (node (lf 855780697969049742) (lf 7822230229749414133804) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 963886882651390098) (lf 134149948997646) (lf 963886882651390098) (lf 963886882651390098)) (lf 1056889)) (node (node (lf 46732801155093) (lf 1116991674574110772) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 891797397272313882) (lf 3825655833) (lf 3825655833)) (node (lf 12765570287955624935450) (lf 1098960780235456534) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3506473)) (node (node (lf 8043618172539877081226) (lf 1135026963804553306) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819292319) (lf 1157555959674814538) (lf 12819292319) (lf 12819292319)) (node (lf 1827025) (lf 9003083055948826001446) (lf 1827025) (lf 1827025)) (lf 3490139)) (node (node (lf 100617059377319) (lf 9150287705672744402968) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082829) (lf 747674507313201164) (lf 114912724082829) (lf 114912724082829)) (lf 8121131061) (lf 963859940119330832))))) (node (node (node (node (node (lf 1204357) (lf 1144003925214478352) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 6420178589958019465240) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989769868) (lf 9395650572) (lf 990906280989769868) (lf 990906280989769868)) (lf 139104933028021)) (node (node (lf 95118293049477) (lf 783718705078321192) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 9298113875234985246772) (lf 1450033) (lf 1450033)) (node (lf 64327135158293) (lf 9003083042754686468110) (lf 64327135158293) (lf 64327135158293)) (lf 2105585)) (node (node (lf 1237015) (lf 918834390481076278) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 11007172644) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 111060741341206) (lf 14967070931) (lf 14967070931)) (lf 3309867)) (node (node (lf 85837127663781805736280076) (lf 1135043456478969976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9371806279240076607646) (lf 6124949611188743929864) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2105565) (lf 13556596778) (lf 2105565) (lf 2105565)) (lf 3473761))) (node (node (node (lf 9463472261) (lf 954852741401444376) (lf 9463472261) (lf 9463472261)) (node (lf 12416524453) (lf 7895981166252251250712) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 1071934784021889038) (lf 114912858267791) (lf 114912858267791)) (lf 1693423836756607064)) (node (node (lf 1216014783430770703) (lf 783720904101576748) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879686289) (lf 891801246301208588) (lf 11879686289) (lf 11879686289)) (node (lf 12617996333166656798742) (lf 11140382740) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3383707)) (node (node (lf 963870386419859607) (lf 1116994973108994106) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11584834534455804051482) (lf 17248337958) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241755165) (lf 130852219371546) (lf 6241755165) (lf 6241755165)) (lf 3391803)) (node (node (lf 86441664369572614550798350) (lf 5829873768000938803216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 9126969352) (lf 1515697) (lf 1515697)) (node (lf 16644964520) (lf 1098989367538040882) (lf 16644964520) (lf 16644964520)) (lf 3408249))) (node (node (node (lf 110511187370117) (lf 918823944650850332) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538124898317) (lf 7600842270470639566876) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965263) (lf 8781343811501069385742) (lf 7583965263) (lf 7583965263)) (lf 139654889947322)) (node (node (lf 9346855575561) (lf 810743601377476654) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 1157536164438687758) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 14093533204) (lf 5973401673) (lf 5973401673)) (lf 3227927)) (node (node (lf 50029859676187) (lf 1117004868713644108) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 141303216980010) (lf 12685107381) (lf 12685107381)) (node (lf 6376054863) (lf 108862657576996) (lf 6376054863) (lf 6376054863)) (lf 3424585)) (node (node (lf 270361) (lf 7600770206279531741200) (lf 270361) (lf 270361)) (node (lf 117661167575234) (lf 891787497708077064) (lf 117661167575234) (lf 117661167575234)) (lf 69826438094895) (lf 3383707))) (node (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 7527055295275178770462) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027399313) (lf 1071934784022069262) (lf 14027399313) (lf 14027399313)) (lf 1720445434923434046)) (node (node (lf 7674638256168252850312) (lf 819754099167117364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101717107859607) (lf 10805755926) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564270233) (lf 9002749780780306956310) (lf 14564270233) (lf 14564270233)) (lf 3408159)) (node (node (lf 102815008776339) (lf 1117009266760155220) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309039) (lf 16375881844) (lf 4228309039) (lf 4228309039)) (node (lf 9371950412022486253726) (lf 945847186716246054) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3539279)) (node (node (lf 10773132750418941878276) (lf 6198808653873847435288) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 181425459019851) (lf 738667307118788620) (lf 181425459019851) (lf 181425459019851)) (lf 1974511) (lf 878297594512916496)))) (node (node (node (node (lf 1335435) (lf 878288798956634136) (lf 1335435) (lf 1335435)) (node (lf 10920724719606218145800) (lf 7600770210677578252312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 61028197556295) (lf 108861046964236) (lf 61028197556295) (lf 61028197556295)) (lf 138555110105268)) (node (node (lf 7527046280383705464964) (lf 900812295390167080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703087) (lf 88519813185544) (lf 7583703087) (lf 7583703087)) (node (lf 120960776315090) (lf 1071939182068416532) (lf 120960776315090) (lf 120960776315090)) (lf 3227907)) (node (node (lf 47832447049751) (lf 963870386754863158) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 891802896977936420) (lf 16711622839) (lf 16711622839)) (node (lf 14698569883) (lf 9003083047152732979222) (lf 14698569883) (lf 14698569883)) (lf 3522861)) (node (node (lf 121508719730843) (lf 5829855753602429288464) (lf 121508719730843) (lf 121508719730843)) (node (lf 466977) (lf 5682236760618164142088) (lf 466977) (lf 466977)) (node (lf 1777825) (lf 1098987168514752554) (lf 1777825) (lf 1777825)) (lf 3211631))) (node (node (node (lf 40134925950981) (lf 1116982327987077144) (lf 40134925950981) (lf 40134925950981)) (node (lf 6789194545579406164104) (lf 7822230218754297856024) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609439662223) (lf 675618012249899022) (lf 122609439662223) (lf 122609439662223)) (lf 13872528070710125068344)) (node (node (lf 96217938927759) (lf 900814494413422636) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 738668412871671822) (lf 16174686353) (lf 16174686353)) (node (lf 14564384967) (lf 1098969576328445972) (lf 14564384967) (lf 14564384967)) (lf 3211535)) (node (node (lf 84628054252200188107210772) (lf 927851485340483656) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 104466222637210) (lf 945847192018108454) (lf 104466222637210) (lf 104466222637210)) (node (lf 16980353243) (lf 747687701452734500) (lf 16980353243) (lf 16980353243)) (lf 3375425)) (node (node (lf 122606218076311) (lf 7600761199080276983824) (lf 122606218076311) (lf 122606218076311)) (node (lf 2105521) (lf 7305586267904576503816) (lf 2105521) (lf 2105521)) (node (lf 16980517037) (lf 115462009143366) (lf 16980517037) (lf 16980517037)) (lf 3506553))) (node (node (node (lf 110512261243017) (lf 963859940924637212) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686285) (lf 9298113862040845713436) (lf 11879686285) (lf 11879686285)) (node (lf 5436448785) (lf 90169483231246) (lf 5436448785) (lf 5436448785)) (lf 1711438235534524476)) (node (node (lf 79724190736521) (lf 900815593925050414) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 1157555955648282638) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385241) (lf 1098989367538040852) (lf 5973385241) (lf 5973385241)) (lf 3424537)) (node (node (lf 1270064574955225115) (lf 963883580894396494) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058221) (lf 111055640870945) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 134151425392676) (lf 6375989279) (lf 6375989279)) (lf 3195211)) (node (node (lf 1319065) (lf 9297870661063897497616) (lf 1319065) (lf 1319065)) (node (lf 1477229061658451976) (lf 108860778528776) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 140203907735727) (lf 3506559))) (node (node (node (lf 42334217805837) (lf 918823944785068062) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 7822230222052832739358) (lf 97318524477583) (lf 97318524477583)) (node (lf 50033618231379) (lf 909805195020877838) (lf 50033618231379) (lf 50033618231379)) (lf 2089183)) (node (node (lf 14161240211) (lf 927840490224205876) (lf 14161240211) (lf 14161240211)) (node (lf 12819292327) (lf 945838390623084566) (lf 12819292327) (lf 12819292327)) (node (lf 51133398278219) (lf 7453232285785140805654) (lf 51133398278219) (lf 51133398278219)) (lf 3522847)) (node (node (lf 120409073901723) (lf 981902377450422358) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 1157536168196784198) (lf 8523341871) (lf 8523341871)) (node (lf 761889) (lf 111061815083046) (lf 761889) (lf 761889)) (lf 3293523)) (node (node (lf 810740302977712260) (lf 6862891440528599253016) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 981896882577490058) (lf 891789696731086860) (lf 981896882577490058) (lf 981896882577490058)) (lf 1974481) (lf 878304191582781456)))) (node (node (node (node (lf 873787397950750852) (lf 783715955561054232) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 97318121824393) (lf 9150296712871999160344) (lf 97318121824393) (lf 97318121824393)) (node (lf 61029271330887) (lf 134149814779916) (lf 61029271330887) (lf 61029271330887)) (lf 17114800343)) (node (node (lf 1171471) (lf 954855490918711336) (lf 1171471) (lf 1171471)) (node (lf 3288670225) (lf 725157614727577612) (lf 3288670225) (lf 3288670225)) (node (lf 134155184308437) (lf 747687700647411732) (lf 134155184308437) (lf 134155184308437)) (lf 3293443)) (node (node (lf 100615985504407) (lf 1135007172595253302) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416524441) (lf 1098968476816801825) (lf 12416524441) (lf 12416524441)) (node (lf 6241869909) (lf 9002758790178584969242) (lf 6241869909) (lf 6241869909)) (lf 3195187)) (node (node (lf 990895282853224602) (lf 6641512492847125954576) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564857) (lf 78074452492296) (lf 1564857) (lf 1564857)) (node (lf 1597603) (lf 13556596786) (lf 1597603) (lf 1597603)) (lf 3375473))) (node (node (node (lf 40134926082057) (lf 878288799225069596) (lf 40134926082057) (lf 40134926082057)) (node (lf 163830319906859) (lf 7379409283991684235292) (lf 163830319906859) (lf 163830319906859)) (node (lf 8191291231262545068174) (lf 8781325797102559870990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114393)) (node (node (lf 113810124955787) (lf 954857689941966892) (lf 113810124955787) (lf 113810124955787)) (node (lf 168229171789875) (lf 141296773971982) (lf 168229171789875) (lf 168229171789875)) (node (lf 14430134423) (lf 134148203560980) (lf 14430134423) (lf 14430134423)) (lf 3408145)) (node (node (lf 119307280507017) (lf 1080973872671359048) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 10804936746) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 11006197796) (lf 14832803997) (lf 14832803997)) (lf 3506497)) (node (node (lf 7010483411371519295630) (lf 9150287701274697891856) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1728707) (lf 6125057697579801018376) (lf 1728707) (lf 1728707)) (node (lf 16913399980) (lf 130855440597066) (lf 16913399980) (lf 16913399980)) (lf 3375485))) (node (node (node (lf 900812294652502148) (lf 1134996726765027356) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 6862963501421172195358) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448525) (lf 747675606824828942) (lf 14027448525) (lf 14027448525)) (lf 16980549853)) (node (node (lf 114908697059465) (lf 954858789453594670) (lf 114908697059465) (lf 114908697059465)) (node (lf 134152768102564) (lf 1318932) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384981) (lf 693636808805924886) (lf 14564384981) (lf 14564384981)) (lf 3277083)) (node (node (lf 87421711769739) (lf 1117005968225271886) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091053) (lf 13288874054) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 9002902910864219226148) (lf 17114587355) (lf 17114587355)) (lf 3342667)) (node (node (lf 1351717) (lf 7822194185559232315408) (lf 1351717) (lf 1351717)) (node (lf 14027399305) (lf 134149546344456) (lf 14027399305) (lf 14027399305)) (lf 139654084812974) (lf 734172510832263184))) (node (node (node (lf 95117487743115) (lf 954870333990141982) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458746023) (lf 8043735266125826129950) (lf 131404458746023) (lf 131404458746023)) (node (lf 120410953392339) (lf 111060204470286) (lf 120410953392339) (lf 120410953392339)) (lf 17114718399)) (node (node (lf 46731190542357) (lf 963869287243235380) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 10805788698) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 82466727870486) (lf 52232909840411) (lf 52232909840411)) (lf 3326247)) (node (node (lf 8043618172539944263826) (lf 1144031964036055126) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325087) (lf 945866977925742625) (lf 12819325087) (lf 12819325087)) (node (lf 106390194915959185433296928) (lf 8781541983078813581350) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359067)) (node (node (lf 161631296618535) (lf 7895909108658213191704) (lf 161631296618535) (lf 161631296618535)) (node (lf 12249052440094493458444) (lf 7305604284502109274124) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2007157) (lf 927848735286345744)))) (node (node (node (node (lf 2483101701) (lf 837759151089598488) (lf 2483101701) (lf 2483101701)) (node (lf 11342766217) (lf 7379472332187444281368) (lf 11342766217) (lf 11342766217)) (node (lf 114912858300615) (lf 9002902897670079692812) (lf 114912858300615) (lf 114912858300615)) (lf 17047683286)) (node (node (lf 43433863667727) (lf 1080956280485314600) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 88520081621004) (lf 11879702697) (lf 11879702697)) (node (lf 47834326425623) (lf 891802890870751252) (lf 47834326425623) (lf 47834326425623)) (lf 3449251)) (node (node (lf 118209782210711) (lf 954865386523361338) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 91268122558502) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 1098962979258777626) (lf 6241820749) (lf 6241820749)) (lf 3326259)) (node (node (lf 17044242358287) (lf 7822104113566684741648) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 738665108095533064) (lf 1548473) (lf 1548473)) (node (lf 16712081577) (lf 909835981346619442) (lf 16712081577) (lf 16712081577)) (lf 3506545))) (node (node (node (lf 84122371432581) (lf 810737553593761820) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131685) (lf 8855148809891132719132) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 693632411296284686) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16980336827)) (node (node (lf 927828394321764490) (lf 1080958479508570156) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 33538661834789) (lf 891790796242821134) (lf 33538661834789) (lf 33538661834789)) (node (lf 14430036119) (lf 130849266090004) (lf 14430036119) (lf 14430036119)) (lf 3178773)) (node (node (lf 7969822190145161576584) (lf 927853684363739212) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 108862456250410) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 11006263332) (lf 6376087639) (lf 6376087639)) (lf 3227975)) (node (node (lf 8191210140627843072142) (lf 6420178585559972954128) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167279687) (lf 91268592222216) (lf 179226167279687) (lf 179226167279687)) (node (lf 1957999) (lf 134156391448686) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 13624254603) (lf 878296495940796446) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 7822194193255813709854) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432137) (lf 8781397854696597929998) (lf 14027432137) (lf 14027432137)) (lf 16980353213)) (node (node (lf 114910844559501) (lf 1080959579020197934) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638307680295) (lf 115454224113684) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 738672805079711766) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 120407060603027) (lf 963886879429279828) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228341815) (lf 14094180434) (lf 4228341815) (lf 4228341815)) (node (lf 14967038111) (lf 11140415526) (lf 14967038111) (lf 14967038111)) (lf 3490125)) (node (node (lf 2751766533) (lf 7822320286348798918672) (lf 2751766533) (lf 2751766533)) (node (lf 50033081294923) (lf 639588116256112652) (lf 50033081294923) (lf 50033081294923)) (lf 1974385) (lf 756694357259911184))) (node (node (node (lf 112711552835723) (lf 1116982328389730334) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071961176731410598) (lf 9297969755648862617644) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 981901281160872082) (lf 8781541969884674048014) (lf 981901281160872082) (lf 981901281160872082)) (lf 1056881)) (node (node (lf 46732801187861) (lf 1135006073083625524) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 909811792090505242) (lf 8120639543) (lf 8120639543)) (node (lf 14832853203) (lf 10066739222) (lf 14832853203) (lf 14832853203)) (lf 3522857)) (node (node (lf 1286173) (lf 1144034163059310682) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 1098989367538040865) (lf 17114325175) (lf 17114325175)) (node (lf 2105567) (lf 409642) (lf 2105567) (lf 2105567)) (lf 3318163)) (node (node (lf 95668787273890) (lf 9297861658262689251352) (lf 95668787273890) (lf 95668787273890)) (node (lf 121509793849485) (lf 91268860657676) (lf 121509793849485) (lf 121509793849485)) (lf 66528305913909) (lf 981874338628845584))))) (node (node (node (node (node (lf 1335429) (lf 734172511369134104) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 6641539518842936737816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 891789696731332620) (lf 1695823) (lf 1695823)) (lf 136905641074869)) (node (node (lf 112711552835717) (lf 810740302842593320) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719405) (lf 9298113888429124780108) (lf 3288719405) (lf 3288719405)) (node (lf 134704738771155) (lf 738672804676943892) (lf 134704738771155) (lf 134704738771155)) (lf 3162371)) (node (node (lf 30238650343447) (lf 927841589735833654) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 11006910500) (lf 12416639157) (lf 12416639157)) (node (lf 14967070923) (lf 115458787917846) (lf 14967070923) (lf 14967070923)) (lf 3326251)) (node (node (lf 85837127663781805736230924) (lf 1135043458626453624) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516157) (lf 630578717978099720) (lf 516157) (lf 516157)) (node (lf 1810593) (lf 14093533226) (lf 1810593) (lf 1810593)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 963859940656201752) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 8043555118842196099096) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967695) (lf 1098956382188765198) (lf 131405666967695) (lf 131405666967695)) (lf 1693423836756607032)) (node (node (lf 87420906365067) (lf 810742501865848876) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686381) (lf 1071933684510367756) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 909818389160312852) (lf 119311441748167) (lf 119311441748167)) (lf 3178761)) (node (node (lf 963870386419851410) (lf 1135009371618508858) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11584834534455803985946) (lf 891803990382395425) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8389369885) (lf 134150754304026) (lf 8389369885) (lf 8389369885)) (lf 3506491)) (node (node (lf 86441664369572614550765582) (lf 6198808649475800924176) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1515681) (lf 1098953083653881864) (lf 1515681) (lf 1515681)) (node (lf 16107765928) (lf 1098993765584617522) (lf 16107765928) (lf 16107765928)) (lf 3424633))) (node (node (node (lf 92919001391241) (lf 927831143905607708) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068316686594672508940) (lf 7822230220953321111580) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436465169) (lf 6125057700878335901710) (lf 5436465169) (lf 5436465169)) (lf 16913219770)) (node (node (lf 82209907429036952849072140) (lf 878300895061114926) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 1071934784021995534) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 15972810772) (lf 8120901719) (lf 8120901719)) (lf 3277079)) (node (node (lf 50031738724379) (lf 1135019267223158860) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 409633) (lf 12685107373) (lf 12685107373)) (node (lf 8523604055) (lf 111061680865316) (lf 8523604055) (lf 8523604055)) (lf 3457353)) (node (node (lf 270353) (lf 7822131135164449013776) (lf 270353) (lf 270353)) (node (lf 117661570228418) (lf 909801896485994504) (lf 117661570228418) (lf 117661570228418)) (lf 1648379043718479918) (lf 3408255))) (node (node (node (lf 24740957921293) (lf 837759151492251678) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 7822203200455068467230) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948497) (lf 1098956382188945422) (lf 16174948497) (lf 16174948497)) (lf 1720445434923302974)) (node (node (lf 7674638256168252833928) (lf 837768497676632116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 10067386390) (lf 12416639143) (lf 12416639143)) (node (lf 16711884953) (lf 747680004871340054) (lf 16711884953) (lf 16711884953)) (lf 3440927)) (node (node (lf 120407194820755) (lf 1135023665269669972) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228309023) (lf 17248977012) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 1071947978161668134) (lf 778333) (lf 778333)) (lf 3195219)) (node (node (lf 99517413531813) (lf 6346382606463792283672) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410416455883) (lf 747674506507747340) (lf 120410416455883) (lf 120410416455883)) (lf 16175194321) (lf 810737552788455440)))) (node (node (node (node (lf 1597579) (lf 756694357796782104) (lf 1597579) (lf 1597579)) (node (lf 10920724719606218129416) (lf 7822131139562495524888) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 43435743043599) (lf 111060070252556) (lf 43435743043599) (lf 43435743043599)) (lf 136355885252788)) (node (node (lf 7527046286980976582794) (lf 918826693899681832) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288703017) (lf 10805641224) (lf 3288703017) (lf 3288703017)) (node (lf 1098999269854716114) (lf 1098960780235292692) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3252619)) (node (node (lf 1252030385236410391) (lf 981884785264377910) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622761) (lf 909817289648668705) (lf 12416622761) (lf 12416622761)) (node (lf 14698504347) (lf 90170288537626) (lf 14698504347) (lf 14698504347)) (lf 3457327)) (node (node (lf 121508719730829) (lf 6198790635077291409424) (lf 121508719730829) (lf 121508719730829)) (node (lf 401441) (lf 6051171642093026263048) (lf 401441) (lf 401441)) (node (lf 2105553) (lf 1071967769371164714) (lf 2105553) (lf 2105553)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 1134996726496591896) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747504683) (lf 6198817663272125448220) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 82472901722126) (lf 131405532684431) (lf 131405532684431)) (lf 2040053)) (node (node (lf 113810124972175) (lf 918828892922937388) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855234388183685070992) (lf 747686058359308302) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 3355787284) (lf 119311441649815) (lf 119311441649815)) (lf 3244303)) (node (node (lf 84628054252200188107210760) (lf 954873083104755784) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 1071947978161569825) (lf 1548349) (lf 1548349)) (node (lf 14832853149) (lf 91270471270436) (lf 14832853149) (lf 14832853149)) (lf 3408193)) (node (node (lf 105014032031887) (lf 7822122127965194256400) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445588753034933305504) (lf 7453160220494521352200) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16174915757) (lf 130855172161606) (lf 16174915757) (lf 16174915757)) (lf 3539321))) (node (node (node (lf 756688309946753156) (lf 981874339434151964) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 12684992677) (lf 6420223629252828135454) (lf 12684992677) (lf 12684992677)) (node (lf 7583965257) (lf 7453223274187839537166) (lf 7583965257) (lf 7583965257)) (lf 1711438235534327868)) (node (node (lf 97316511015053) (lf 918829992434565166) (lf 97316511015053) (lf 97316511015053)) (node (lf 103366442524836) (lf 1098956383061966862) (lf 103366442524836) (lf 103366442524836)) (node (lf 8120901705) (lf 1098993765584617492) (lf 8120901705) (lf 8120901705)) (lf 3490073)) (node (node (lf 1270064576834273307) (lf 981897979403911246) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 130849266090017) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 7453376408669798318116) (lf 8523603999) (lf 8523603999)) (lf 3244363)) (node (node (lf 1319057) (lf 6346436645261274316816) (lf 1319057) (lf 1319057)) (node (lf 14027399367) (lf 111059801817096) (lf 14027399367) (lf 14027399367)) (lf 132507191861423) (lf 3539327))) (node (node (node (lf 9887652997286160605188) (lf 927831144039825438) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403519221927) (lf 7527109338470707314718) (lf 131403519221927) (lf 131403519221927)) (node (lf 185823237144659) (lf 1071934784022134798) (lf 185823237144659) (lf 185823237144659)) (lf 2089151)) (node (node (lf 115459056910483) (lf 927848737702264884) (lf 115459056910483) (lf 115459056910483)) (node (lf 12819292311) (lf 738675003700289562) (lf 12819292311) (lf 12819292311)) (node (lf 51133398278171) (lf 7748380190965030502422) (lf 51133398278171) (lf 51133398278171)) (lf 3309861)) (node (node (lf 120409073868947) (lf 1080981569252753494) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341855) (lf 945864784204152902) (lf 8523341855) (lf 8523341855)) (node (lf 729169) (lf 115459861659686) (lf 729169) (lf 729169)) (lf 3342675)) (node (node (lf 810742502000967812) (lf 7379400274593406222360) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 981897982089117834) (lf 1098955282677137420) (lf 981897982089117834) (lf 981897982089117834)) (lf 1974449) (lf 900809545336029200)))) (node (node (node (node (lf 1089541) (lf 878297595049787416) (lf 1089541) (lf 1089541)) (node (lf 11879653543) (lf 9297870665461944008728) (lf 11879653543) (lf 11879653543)) (node (lf 61028197523471) (lf 7453376395475658784780) (lf 61028197523471) (lf 61028197523471)) (lf 17114800311)) (node (node (lf 25840603766799) (lf 954870334661230632) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703081) (lf 76968028700684) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 90162772344852) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 118208171548823) (lf 900822190994817082) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 91270269976614) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 84665751126042) (lf 6241869901) (lf 6241869901)) (lf 3227955)) (node (node (lf 8117414157133615939724) (lf 6862873421732043227152) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564849) (lf 8781289765007005958152) (lf 1564849) (lf 1564849)) (node (lf 1589410) (lf 14093533234) (lf 1589410) (lf 1589410)) (lf 3441009))) (node (node (node (lf 9740061028098951421956) (lf 756694358065217564) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 163831125213227) (lf 7600770212876601507868) (lf 163831125213227) (lf 163831125213227)) (node (lf 8781587041621250719886) (lf 6051225688587089690638) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16712114361)) (node (node (lf 113811198697611) (lf 954870334929666092) (lf 113811198697611) (lf 113811198697611)) (node (lf 168229171806259) (lf 78073983025166) (lf 168229171806259) (lf 168229171806259)) (node (lf 14967038151) (lf 409620) (lf 14967038151) (lf 14967038151)) (lf 3440913)) (node (node (lf 119309428007063) (lf 1117002669690388552) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107771) (lf 344097) (lf 8389107771) (lf 8389107771)) (node (lf 14832738461) (lf 891802890870800420) (lf 14832738461) (lf 14832738461)) (lf 3522881)) (node (node (lf 8191075032088930599054) (lf 9371648630159615164432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 738665109035188232) (lf 1630279) (lf 1630279)) (node (lf 16107798700) (lf 134153975529546) (lf 16107798700) (lf 16107798700)) (lf 3391869))) (node (node (node (lf 900812294652559497) (lf 1144003926019784732) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1433647) (lf 7379472335485979164702) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 91268994875406) (lf 14027448521) (lf 14027448521)) (lf 16980549821)) (node (node (lf 114910844559503) (lf 954870335063883822) (lf 114910844559503) (lf 114910844559503)) (node (lf 134153036538020) (lf 108862456250388) (lf 134153036538020) (lf 134153036538020)) (node (lf 14564384969) (lf 84672461881366) (lf 14564384969) (lf 14564384969)) (lf 3293467)) (node (node (lf 102815008792731) (lf 1135020366734786638) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091037) (lf 17248600134) (lf 16980091037) (lf 16980091037)) (node (lf 14967070879) (lf 8781559996377811468324) (lf 14967070879) (lf 14967070879)) (lf 3375437)) (node (node (lf 29140078370853) (lf 9150359758868735950864) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270217) (lf 8781541966586139164680) (lf 14564270217) (lf 14564270217)) (lf 131957436039342) (lf 878287698908119056))) (node (node (node (lf 112709673787531) (lf 963859941058854942) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 9372062974519473537064) (lf 131403384938639) (lf 131403384938639)) (node (lf 981902380739748034) (lf 115458251046926) (lf 981902380739748034) (lf 981902380739748034)) (lf 1056895)) (node (node (lf 29138736029701) (lf 981883685752750132) (lf 29138736029701) (lf 29138736029701)) (node (lf 3825655861) (lf 891797393312587802) (lf 3825655861) (lf 3825655861)) (node (lf 50033349713947) (lf 10066673686) (lf 50033349713947) (lf 50033349713947)) (lf 3408169)) (node (node (lf 8043618172539944263818) (lf 1080983768276009050) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325179) (lf 1071967769371164705) (lf 17114325179) (lf 17114325179)) (node (lf 1827037) (lf 8781559997477323096102) (lf 1827037) (lf 1827037)) (lf 3391835)) (node (node (lf 161631833489447) (lf 8043483061248158040088) (lf 161631833489447) (lf 161631833489447)) (node (lf 1495245659191222284) (lf 90169349013516) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 68727597867093) (lf 954852740864573456)))) (node (node (node (node (lf 1409392645) (lf 878304192119652376) (lf 1409392645) (lf 1409392645)) (node (lf 97318121808009) (lf 7527046284777389129752) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967755) (lf 8781559983183671934988) (lf 131405666967755) (lf 131405666967755)) (lf 17047683254)) (node (node (lf 1215997190170869775) (lf 1116985077504344104) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 11879702673) (lf 9395511308) (lf 11879702673) (lf 11879702673)) (node (lf 52232641372183) (lf 945846087204503572) (lf 52232641372183) (lf 52232641372183)) (lf 3482023)) (node (node (lf 819742003801809042) (lf 963872585778118714) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 33539064487979) (lf 11140382753) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369941) (lf 108861986488346) (lf 8389369941) (lf 8389369941)) (lf 3424565)) (node (node (lf 86440483642843358226989070) (lf 7895891089861657165840) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1548465) (lf 747672307484491784) (lf 1548465) (lf 1548465)) (node (lf 16174882985) (lf 1071965570347876402) (lf 16174882985) (lf 16174882985)) (lf 3539313))) (node (node (node (lf 92918464454789) (lf 819744752848519196) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055131661) (lf 9150296715071022415900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 84671925010446) (lf 1712209) (lf 1712209)) (lf 17114554555)) (node (node (lf 927837190414786698) (lf 1116987276527599660) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 29140480991253) (lf 891801246435426318) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191327264458147414166) (lf 134148203626516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157)) (node (node (lf 972878685320454280) (lf 954875282128011340) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 111061479538730) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 891802890870865956) (lf 6376087631) (lf 6376087631)) (lf 3260743)) (node (node (lf 1318945) (lf 6641539514444890226704) (lf 1318945) (lf 1318945)) (node (lf 179226167328839) (lf 74770146476040) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826572574799) (lf 9002920943954426413126) (lf 69826572574799) (lf 69826572574799)) (lf 3506557))) (node (node (node (lf 10403045515) (lf 783715955963707422) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743847) (lf 7895981169550786134046) (lf 34637770743847) (lf 34637770743847)) (node (lf 16174948557) (lf 9002758783581515202574) (lf 16174948557) (lf 16174948557)) (lf 16980549853)) (node (node (lf 114910844559497) (lf 1116988376039227438) (lf 114910844559497) (lf 114910844559497)) (node (lf 30239992635415) (lf 738672804677034006) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885013) (lf 738672805616582678) (lf 16711885013) (lf 16711885013)) (lf 3473693)) (node (node (lf 102814874558603) (lf 981901277938794580) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341807) (lf 15973228654) (lf 4228341807) (lf 4228341807)) (node (lf 17114587343) (lf 891803990382428198) (lf 17114587343) (lf 17114587343)) (lf 3359055)) (node (node (lf 3557138469) (lf 7822347307946563190800) (lf 3557138469) (lf 3557138469)) (node (lf 1486237360290627659) (lf 7305550241306580729868) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 1657395039200722992) (lf 774708755769425936))) (node (node (node (lf 95118293082253) (lf 1134996726899245086) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071953480082833550) (lf 9298113870836938735660) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 981902380672499858) (lf 7748542316153569624078) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105599)) (node (node (lf 46732801122309) (lf 1144013272338382900) (lf 46732801122309) (lf 46732801122309)) (node (lf 3825639465) (lf 1098966830100152346) (lf 3825639465) (lf 3825639465)) (node (lf 121510733439131) (lf 1071939182068645910) (lf 121510733439131) (lf 121510733439131)) (lf 3195179)) (node (node (lf 15944730714125) (lf 1117024659922944112) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 1098993765584617505) (lf 12819226783) (lf 12819226783)) (node (lf 1826977) (lf 108856349179946) (lf 1826977) (lf 1826977)) (lf 3375457)) (node (node (lf 100066833784994) (lf 9371648634557661675544) (lf 100066833784994) (lf 100066833784994)) (node (lf 13758980237) (lf 9002758782482003574796) (lf 13758980237) (lf 13758980237)) (lf 8389566517) (lf 1080953530431176720))))))
set_option maxRecDepth 524288 in
private def p26195 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4439886f98f521be26fcc2b70e0608da39bc3910aea37e439b472d8e5a0e42775c3910e721cda38cc2b704721c0e38187189dd306a405e4ed580b203340464e0d81d206a47064d5f890213ac238443d80be3b5221bc26704ca357a141c43d0af610da13fc27f072e0a0a773c2d9056d39f634286830b1e162c2d18e7d07b12b165a2840d15891a4634880009dcb0c746ff4e8f818a028a5bdcdd50e292db616c84971da11a363468000968b2db45bd8b7296332c64130826716892c667478b1896db104c20b8b6c96f7103c5bd4ee39bde0f92770c6950de53b7e00082391ba61a3276ec49d1dad3b6e07481a9024d3b6624b8ed7877e1cee000873b0f661a220bbc7b302ed3b560d480c08f1b1ecc3c64ed3880e0f92768ce0f03f13a9e24b83be9bdb0674357c0a5000237b435746d19d4e1b42767c0310522019c35b4ecd86a63af2734c67d1cd106662c68581069e0662765c2a501c51e462e383e10ea61e42764cdcd04653b1e23382ad01c9392e22a8e4a9d8b00940c94ec388ba14ac2c945e18cfa1782760c1cd022e06f275fc46501c53af60e581989d770d0c3274eb982320c2c7544eb789ae156422b85929d6b166c2ce80529d6711241fb4e838aea3a0c0d34eb1838e01a429281869d5f070c19f8067030d3ab633c851f0c02194265cc2c1058e32e235cc5750d7204b2755c05d07d13aa626d813a8deb1bd40fb4e9d84aa3a72753c7390e953a960768e4e9cff03d42908e7e8d771e743c486ba9d470a6422980c69d2308b47484e858a4e3a1474f86508c5b071418284d3025a3a343164ea18a4e0d0c32881831d3f1efc370c7890dc11bb61d885968d471a8c3764e9d880a16ea708ce110bc51b6e0e186da9d37132c0e1830501ea1b6e09886db03053a6618181c309a603cc0964e7f838a39fa74bc0e91c9d1b363d486cc9d2b1cc41c84e7b9cf60ea41d182ce885f10bc2e943c7878e0e42749c58b0b1e0f62748c6850d06169235bc1c50262032c36687a90d6d3a3e1328b328e431f143904e8d8f5a1b3e3c486ce9d170a342f14e8980c20052743c11902793a161a181869cdf17e47374e838dc61dfa35cc6cd0f521e0a34fc69f0d713a063ca86e38f8a1b8a73fc1310db6061a6fec46f1bfa0aca0f6c1d103d939f63428683043a169273dc6830d02183273cc6850d06084c2d246db8db61ee436547998d3e1e6273bc7ab0e8f1e6c3a34e758e8a1ea43cb46fd8d461bf2739c063002939c614c84530bc539be19e86509cdb0d0c293862d0ca21e943dbc7b90f6d39ae35186d09cd30a5c2f14e0d80be05ea3d8c4730ed700043b5878f0d211a9e3d886a69bcb1a0433f86410a1a379237ac6f51c1a0ef2378c2df0de1399e076805f0029399633f855f0b25398e1ba8169037539167218e4483cf0a8c0f3822c878f1a74398415f87620f1a0adc15f02b60052730c05b0119397e1a781958396065272ec5750cd238f43bf4e5b869e072c0ae81949cb30ed425f4e5786f2395a3d3c3910f4e1cc272bc29d03f609ea72ac1cb06920dc41d74e5388f614426e2c3a5072a3712728c09b01322812727c05b002905de39d83bc82eb05dc00581749c9b14c42024e4b87ce10d2724ca0d012e28aa397c72f0721391e00d8c909c8b08041164e4383a2074c1164e418b42187a719c05b011137e6351878a94ef07ec17947c38cee19ec53b46c39bf21b0a3d3c62b0d3b1a743d347878aea1b6c3dc8780830338cc0c047098f721c22350c6a10f0e15d2352c5750efe1a943e186668e170d04385475d8af210d2385c52304920fdc38587890eb938fe1c886690e5a38f63e287c29c770f9c2884e398f661b0a369c7a10da52c265848b05075d38de337861e942b285c2fc8a148e3f1ea438f4e35869a0b4209cc1cd027106d60e481b49c671b841c886a10e6938c600d8ca49c5f19c42ea4e2d962e2c641d74e2b86e20cb2714c01b1985381670286c28e071e3c3814e2787e20f8a09ec1cd027938962078dac9c470f8c710c74f0ed11cf639e8e1f8f421aba345c3bb0e761a2c3a683e09c3b006c65847238f8a1c8a70dc62f0c413866335862287830ec41e046698cee19a270bc7b90db5385633e8e138bc238461c887990f361cca349c1510daa1a4c3a883e48ee31f143b84dd98f2a1d7e3e2875e956b09846ec82348d8f1e3c363470784c6099c55a469b8d361c1a34bc7050d2b000434b86949bc70f946f182389c1f1bd41df8e0d8d361d0a356c7b30d591bc637881f88e831a1434185a30b4a0f2410183bb03ea1d043be86f29c171d341f24e09877e11cc703c73b1c0b1ecc3b3474f8f421d3a5b3cb670b322c22380c2550b691a3e380868f0ed211c235ec7b10d79380e15a8dfd08e11db63be876c9c03098c11a4de58d0219fc6f24dff88e60adc6fec76d0efa1c6a6fdc26703f137e63d987149bcb379432146f18de21a2c38a82b69bef0acc38a868b0de207da6fac2c1056937ce3c787189be30f8c6f7c0010e9e37b63d0868c9bd703346f4c059017d379e3a983e49bcb0e8c1cd832c9bc71c143a9c77d0ea537862068ddf87ca37761df8dd50e99376e11d82349bb31bfc34586f103e9375e02c80149bab1ecc39d4dd38f421c026e8c2631b92373e0fc8dcd8dfe372e3d986f09b93098c11c4dc784c607e26e2c1d304f5370e22782970bc1) (q (ReplayFast.packedGroup 6 0x19040b686428d3703340284685830a3a8c341c69f0dbd1a0612b87188cff0f241dd458f832a022a2c5c05f1dd116160128ed4875b103c345439b804e0e6a1d4c1a30d4615d21cdc21103d505be0b78257075a0e6c1d48e7d04fa16142038e7d16ae1d0459243a9875239e45b383a91cf239ea2c2c6850cfe174a2bec2031e8510be34d83e0875305bc342867f075a0e6c13e842f04f50e8e0ce80a482df05bc2c583b10d0a1a042cb85b307fe1c020b7c3ad07522ccc5b98e910cfe1a0432186410b0a15f46f2851102da2ccc74e805b16e61a0c2c583b11ed61a142c7802502de16cc2da8083017610e41d188d11bcf238c2df88dc96e7162c5b0c3b1168b074c2cb416f82de393a599c58b16330ec47244acd8f6e1cd2558ce710d763a8a383cde70e090e8e1d683a907460e6c3838ab11c591a0e7b58b608b173db4341858a8f433b840fb46838f423dac7b68b731cfa2ccc58c8acd0d061a142d1858f0afa10cc6f58e9296332d1458c47a19eda1e842c54b1996321d02558c26504c62ac22c5c6830d0a16942d1858f0b160f641138e9c8f431a0c34285a50b463db42c78f6b0afa10cc74982271bd63dd438387a116ad3dd673e8b248f431a0c34285a5075a0ea40f88741045a37ac3d04f7380321a527b8c7990f951c063428681075a0e8c0e887009d3b1a14340858f0b0a0eb41d18e9c9edf01741ff83ea9edb1a1434186810b1e162c1d683a30b4616d42d985a507b20ffc11382549ed71a1433f85d49ed30dfc0dd4f67809a0c5409f4f658a1a03b423e473b8e760eea7b1c3c90b4d3d8620683e08e07095c3814f5f8abe10ca7aec11f09b604fa7adc7b70e5d3d6611782b49eaf1a5c11b46ab8d561a327aac37506593d4e28680ed08fd3c1611d8f049ea30d141964ea5876a3a92733c3b51ccd3d3e34886d502993d3628686489e970d3414d83ae9e93106c6ec85e09c5f09d471746098c12191a7a3c69704691c0e16c81ed03d60ae411d82b30e0608d27a2c4e102753d0e15c81ec9e831a743144f3f842607f2165c225059607b279ec7050e3639ba34dc69b0ea93cee19187189e7300940714f379be61a42049cbb90036326a047c0930006023a253c47d08f6129c2824f35804a0152799c2371e631c0c15a4e2789d6389a797c4eb092e11fa796c0f302611d1e1e687470f01141627e85050b253cae0118ca49e5335bc1308c769e4f033c0444f25843607f2791c18902e13c8671084709e3f09bc10bc21703f93c760b981cb0316164a78dc48508dd3c6671083e49e2f1dac237469b8d3608d278ac26504693c4e00e86949e231bac1c84f0f880e066c0604f0d89d60f92785c69d0f913c2637587268ec71d8c3c04f0784c208d2782c20303d53c0e10881e89e033bb47794ddd881e37741f04eff877a381e703846e9dfb1b1c3484efb8d2a1c6c1594ef98d321d541f04ef780361a6277ac1a901753bb61948eec9de7192432386710cae0eba778c2b301f611ba777c46101c93bb619583ae9da714e4767c3571d793b363d28ebb8f6e1942759c01b0d29388e27b8e230f893a8613b81fc9d3712141618dfc9d17095c11a4e858caa191a73fc21503f901c606280190d1a1aac0384e6f86460ad411b8e6d857208ec0f74e5180be03a400a417782ee1a22724c1d10b2d03e607f80f905661b0c0884ac589ee0c8c1f282b70e3a1d5253bc5db09d63b4a3e2c4f708e506060e181808f73114476747b383863a123d4c6791cd91e862de8ac48f37133473f478f8a423a6a3c5c1c31d411e267288e488c5b19ec31647858a3a3aca3c1c6791d751df633d8e6e8ef719f47454739861229da315c67b0c55189e33d86268c4b19ec3124185838606120c1c1c30305061e0e181868ccf19dc33346638cee198a332c6770cc918a633d86288c9b19e432640cb838e032a063c1c7018d177e33e85de8bc719f42f14131838a04c2096c1c5025904be0e2812e8ca319e4328464b8cf2192a327c6790c9d1ca639c87288e231ce4388470d8e721c323a4c7890ef51cae3c487488dd71e2437546998e561a6238ec72b0e391b5e3be86d68ec71e6c3b1475b8f361d6a387c79b0e1d1dce3d487728e8b1ea43a247778f721dda3acc7b90eb11c963dc87248eeb1f143ba46d58f1e1b52360c78f0d811aae3d086aa8d531ecc35445758f1615d23c0c7850ae91dfe3c185748e6b1e042ba47338efe15d21c8c73507211a1e399839080031a1c00046998d320002344c689000106860e081a0834707040d141a5838206920cfc1c1033d03260e380c8834f07040d34e69889e39a2760c55d1d813b160e58ec4810b02147664e4b8aa6392a765c1cf1d953afe0e78ebe9d5307347544eab87663aaa756c33d1d593a8e0e38ea29ce319f47384e638392398a0f3c30f03cd039e0e780e681c3073c07040e5839e0392071c1cf01c5064e0e581928323072c0c841978396065a1f5c3b307d506f60e481bc837307240dc447b876a11ea23cc3b508f111de1da84769b8719f46e143c587620f121e1c3b1078511f61da847c88ff0ed423f43ef87660fba09fc1cd027d04ee0e6813a83fb074c0fe43e987660fa21f6c3b307d907fe0e981fe8403074c10041eb83a207aa0f4c1d103d107be0e881ee836f07240db41bb839206ea763c1cf1d8d3ae60e68eb89cb714bc72d4731841a) (ReplayFast.packedGroup 6 0xfec1d7841d07d510a621483fa9ddf02247778090a13f072c0e78088a1270d3c1a69093073e0d3c1a680e50111427626a8494a1370d141684e5b9cb6024284cc40101b6023213ac2ed04ea080284bc025043a036c84ac3d500a5424e048846101110ff61b882d687f70fec1fe50919f120232845c3712115423e1a48194a11b0c8c15a4f9587de401c7ca4faf85ca3ebc0ff508b86e60802844c5770af21252843c5830b121252842c66b0c81310e10c81fe9883310c622840d1881420e185813aa1030dfc0de4c71853e0392610cc21184e0afc63843d187a20f1283fc18905ad094e129824d05ad308616082c7184141f627b83231c0541ee335861ea0f313dc1f14e059c0a044283bc3d1095e0f1283ac5290a620fb2839c05d083e0fec1f54e7b877e39ec2394f978a163e447cb83eea0e313dc6f84493897a0f12248c4930b021242837c2d9092e3862836c2d90c4141ae318861c87fb0ff41d750699f4e0fba833c49d1e2d41963b58470a04307148104e11838e38423d3c1c50f4d3d0e2708f428d4b07043524e9b80b63a6a826c35d209940e601390389f070cc47c14e9d90923a723dcc4d10f711ece1a187b2a0870a64821504b851a412a7ebc3091fad418e0128e969f030d047c0469b804a1a6a3c5c6790f1540ee269903a9fd3149c7f4495189a625427bec30b1ef91e0e29387828e730de439c501186f640427f8c0611fe13f3e2af8fce90e30e0c4384fc19f363f027bac4671ee93dae18c8f6a9ecf13947b340858a6a0212830c3150275417e22d80e2a0bb17942d2505b879a1cac37d5059872e0e9417950578a3a0fd2821c453018e1aec821505585e20802829c29b04f54146014825103d5413e14685e0a09b0cc417b8686a097170c2f05049874a0e7c167503b860a18aa424d0051091384614c84531c212d7e28c864a961313dc3d84849874e0e841d5839910922d942cc8b0890930744324866b207607240e585910b2e2d7c1d983b116b23d7c5aa840d1091411e1d985968e531ca43e050458bca175281fc1cf039240fa821c2990bc1410674f8184a07f003c05e503d80ba0ffc1f6503b8392072c0ba8af4a073073c0e68227009d1a0e34180caa06f089c0f550358c5e168a819c62f0b49381e70383bea063104c132842e8f4f0c1426987a6a05f1edc327502d9bca19a25b9c54f16e540ae7668628a05317d431450278efe40963b984a0a0471a7c34342e38e5a1c841715021820e0bec78881a6a03b40746a6501f8a5e3e2280ec485193528d60e181c7038226940248a34a037154425f406f8386071c03750198622138409f501784ca171a767c5331d9d40560ac90138a5e065a808c11d0aba06e279ac0e31e6a0392807c2a501cd40361e2845702bd402e1a682cea0130d5414d8254a00f0fb422a83eea00b194c3234f9788aa3bcc23f8f9708f9400e0128dd6a003154c1f64f0986c20c9c78481a49fff09f405d4a438396073450d80f514853ff60e481cd097a04827fdc66b0ba53fe624e82df1bfd3fde1e48ff5840616a27f9c1cf039202f27f8c1cf039210ac05e4fef879201427f6c62f0c191b660c181a30dc61b627f5c6cd1d293fa61a186509513073c0e68203005e015c54446a98d521a227dfc45b1f7d3f9e187830703fd3f96014825103dd1d0629485510e813f8e02f81a91c1a03a47f0c1711fbf14bc75e4fdd87a60f0a7edc04f00aa11947654fd9881e3b5a7ebc30703d93f5602a804f09ae11941d74fd3853a0a842d24fd18532114c2f04fcf87620ecc2e5845908653f361d883b308ae10d24a8c3050c5121c62b181bc909321c44a8814510913f2e26e84d50789093e127824b05ad3f26030842b07d51bde3db86f69f8f0bac1004fc5893a11ba7e1c4650b4d3f0610880271e7e07b41cd8da383fe0de4183816e98d731ac6d18413082e36726d1cda3081e367a636c3830ac606ea635cc6f18d610346364fbf853e02c40714fbd854216d27d3c5511f4d3da62ae8f689f7714dc75e4223804e088c0f54fb9804e088c0f64fb784ee08027dac1eb069a07b27d9c21303fd3ec622a84389e07009c7814faf862a047a7d6c4810c1d3eae285847e9f5308740fe4fa789ae3a427d2c41307c93e8e1bd811d1f4315740de4f9f8ac2158c2ed4f9d85460d1c16b4f9b839e07340138211009d382624e8e089f3315740db4f9789aa3e562ac83ae9f2719ac30e4f918a160fb27c7c3750aae05b40dc4f8d85be1e827c5c059019a00942c2808b1f130d4c0ca4f8780c20fb27c2c0eb096a11ea7c1c35d05ee1cba7c0c52700da3dfe0c28e9f0c9d3df608a813a9ef70c0c2fc86289ef30a4c2f04f7789ce0c6409f4f75855a039a7b6c4d709ca048a7b5c4e702753d2e0128ebc9e8704ec248849501d612d4294847e9e3b179478083810ba53c062f285d69de714ac298847c9ddb17942db4ed584363b0e17381fe82df05bc7a54eb782de3c0274ec16f1de53a6e0b78f1c894f05bc253450582de1412749c16f1dd93a460b78ec29cab05bc75b459382de39521d7c16f0b250b5e0b783ae85ab0b5c1ce82d49cfb009409a869a9cf713ac20383ee9cf31db423842339e0a08ca738cf37056d37967b885e08d4b153c1b786a496e70dbc3344b6785b2125c74d4b579c7a19a2599c2d303dd2c96076850d02e51d0623a85108e03))) (q (ReplayFast.packedGroup 6 0x26f472b89b90616284c1a789bf03d22bba509c3f1037e45cc8da819480f3280418581c703820d4c50987d90fb606440128079032a16048d3813a940307140e381c1131a2804509c35300fe45e42c181969403071c0e081c5131a2cdc2b9838f071a0e242b581bf0056280c8cb8a09045e281472b8379053e0a0413d8a010b7a07c48db82d7069e281c0eb820b0df21f243cb86691ef228642e68a12a36f07040e28a03166e0c1c1cd8a0715df075c5778323160145e603f8eca84932cdc0e281c104921e7e1178a048e1b02048bc4249966e1c340e381c1038a263414f8fbf00ca0922386c1c7038207144c6845b07260e7c1a9834906ae038c5018a09010208bc50282810b9e16ea124c573071e0e2c0e281bf0382395c1bc828104f6173c50082d70b7a3f9c5098a071ef2075c3cf870d049146d629c85baa36715dc0c94f39819a036479c519b86f605642ab852f03723b148cd51b1809e0c248ca51af8c2611e45b1899c9e730dec0da81bb023615ec79c80149e833d043dd4fb9860e3ee28d6c1fd05e545d62339174a357071c0e0852f139646a62368b5aa34f044c00a51a5822604e28d1c0ed08f5468675c830b03261604297813b022611e25b1cb5b15a612145b1519f8c1e0d44305519d869e0b3a8cdc11b002946561a982d7054646528ccc157232f0d247155195854a013a77ecefd226d464e1a98079032138e671c810e942b07140e08a15140d46461a78ebca31f07140e181c70382278c01e89a49d0f0c2c743518d86d606928c5c01f0d110ff618383fc9e630c8c7988e7aa0d341a43d8518984c607d28c3c653200a190c2aa85290a21461619187050e3639ec0efc1df0569460e00c8f06a3030bc40ff46c385661b0c087517f8a5215541d7517d81be08a41ea8056a2f735bc6b984851949438e05d90e3017d45de1989176a2f314dc0cb517785fe1cb28bac2ad01c545ce1bc82a105ad45c6095801b0201386e16c8e1aa2df14a426a8551075d45968b2860aa2db115c22c85a2a2d7117c22e85a2826f04d409b91698b52459e2d182ab1c8545961a882cea17f1834310834f217d458e1798622a2c3074c6ae4f379e6e0ad28afc55b0c91457618783130b51456e47488ed077223d28accd8904ce35728abc1d30029360613082671b013a3e70f8e8e9f1b3e342be9100a0430d9c8104e118cfa3842352c6770d49426601290988f6719e43d9504b888a412a87bc06321ed430603190c0a2ab00940668052a2a70c441685151814a13ac18e819b02f5375e1d88dd68de30984378514f868e0cb28a6c6530c81452e1099050a24f0b7c893514987662d128a3c21d03fd45162038f00a287089c01381ec9b4700246d14e8983a60ecc744442b80c210aa890d1211d91450632985b8a27f17942d1513d87ae39f272dc0050016396a89dc6530b693d8e09481249d9337546e583bb1ec607d2119c6530c1907be0f782b9056a1c5438b8dcb1ba608cc0fa41ef83da07bc101823b1d9207d289cc2ed04e6080289bc1c1038a043a885c2df221544d612b9044a1d7080c2d3476b8ed643aa899c62f0c1544c61139050a25f194c2d9512d89ee0f9272dd03d07fe094472d8fe4a2573bdc3b7512984763d5a7b1c2031ec5290e5218a7aa24f3f9482882b9040637da892c3f11e41448e1918e70a24317742e34dfb9dc237ea88fc51110913c8627b8f2120f139c616f8e70a23b099411c511b8ee2129288cc4f71dc5445e00980110b2d03be17880eea22b18bc73751139ba608ec73d511184ca3b7a887c669034e1f3e35187cea20f098c34a86f30e0a441a886c62f0c1d1c763b4871d0edd442e0fb857d056544261319107846a3c140fa51058c5e1872737c60f0c1a19542464da39e7e084c0f68da303d505be7f3816e8e3b374c38e8e6e9ba30c8c16f8dd09b930d4c0c846978d2e37226aac2c31aa9440e1728c42a2030b7c77d50ff85860aca850c349032139de3158e77079510b620090a0884b10b421283aea1fb143c81e50fb8806022a864d0c9056d3a2e11d8e8aa1f305f408150f78a1e0fb2783c6951e0d10a6066808a87f710a4283850107f51cc617f8730a0d3043415b442987de10a41f64fc986f209ea215cff11f9210ac1e1906902bd43d62888648a1e7121423850f1881e3b8a877c375037143b6010802317d5377e2078dde9e1f095c78750eb893a1f12874d03b21cf3a3409750e5a1be2fda871c56103713a9e2038ea6a1c319ac32450df8042007c64d50dd8a6e064a866d0cd0c9d1c4e35e8712a17b1a5419190bca1b7007c65850d997e2007c64550d7809e3afc02a47498e921efa735ce6b0f81435615f8beea1a712147e250d1841a1bf43cf50cf85820afc65a50cd8f6a1dd427d40a18d5a0282865c023198943260a886d70e354236161908ca18f008c65b50c59992008c6a650c38c6242e2860c50f07dd42fe18382cea17b1c1411b4f078e0a3c1a85dc0cd011139ee19182368d030b64340479b89d637fa3a1c7430ede39ea19ac3350f3542e62588f92a16f04a408050b585860402859c4f720c941868308052a16315dc2c18432a15f04e402750ad853e0b5a855c01d00462e921dfc49d077d42a624e83bc827304e409d84e500a5429e26a848ca14b15dc2c084bea147022404685370329428620183ae883b3c841f143fb80ba) (q (ReplayFast.packedGroup 6 0x53406c919900e601fc012837b038a09240a9815b073600540ae82e704f50e6e6e2816084930364012837b166e07140da811b05ca3f240ad815d1e720586408822f10290576409822f102d056e40e881f00290536012807906f62cdc0e281bf038e46c402789911cae264c1179199132d04ee0e28a271442289450f8a1d07ba0ee45b4407b83ae058203cc1c500f607040e3898d02760204505807f14060364066807903120094406880b166e06fc0ae815b142228241178249140a2834755837901fe09ec1ee830707362b645a68a07057e2c3a09dc1c70382071403d898d101a202c03c813b004e3f5c0a68a0306a60a942c986f703da057480282d28def089c09d414d8276009c0e081c500f620344058079166e1bdc0ad8a09029a1e7a37bc23b02761b4e01381ea829b395c728873882772cdc03d81c1038a053409d85bb86a609520b0c3b9161505360e381c1038a01ec4c68b37054a04ee1648a0281ff0de485640b788c2101203dc07b1da603fc023803d00f601e40a68161027607b405b413b86160704270853502763af4089839f06a6294402f847781c645d40c6c4610b7502de0a680ff007a01ec03c8eb90382063475e835310b621740ae8477016d063675c830b0b0214bc0c6813b022611e405b86c5854a095205bc1c1016e297a0b0c0ff008e00f403d830b00f20d3c8c881990b0604ec0b082ce8d870ab42dd4161837e07ac8bc824f06e23f8a0a6c0ff008e00f403d8b37047607ac16440ff80f63ae41858079166e071c0e089c901fe26f40a6818d06a60d5c1a789bb02c213847a9848c8417075c10586f70c9d05860e081c7137e27343ed87d9028215b41c589c70c021b0c0ae89cb03d21d24328415d82c2057400a46c3804e0b220f4c56d0ad6063e23684f8829b0de40df8ebd1f7645cc16b8539053616ea07fc07b1d720c2c59b81c70382053475e85810276044c07f414d86a60d244dd822f138103fe0e081c713923af47ef8535138e11e48d5407b80f20c2c75c807b031e009459b81c7038203fc3ec87db1d2e056c09c89c10e7208bc4de40ff80f20c2c75c807b031e062459b81bf0382033402380d90b260b5c1bc80ff10d208bc43040ff83822cdc02d802506160b6407f814d09c204ec0899063149e08bc42f40ff83822ae40f4885f1d2e03fa0f4c26103fa2c7a07fc1c503822b8c5698b471dfa03fc361418f80b600940e0885b10ba297c8318ea5002a05747a280b794c246a452e407b80f23ae418581c7038201fc3ec87db1392418c09d84e509c2468c5718b5b093a0f145a94079838e070403c807b016e07a43628025019a02ec4dd825705360d4c0c746c580f602dc0f4830b038e07040c8819306a616044dd885b10ba04ec01e91a683d302dc0e281c703822634501807f1b9102de03c823b016e0d3c0ca81910a6e161205bc07b00f207140e381c1016e0094066898d017607a418581130e7204e205bc0b7032507a60e381c10fb21f6c00a40b78a6a02dc59b81c703823ae48d081e9138e46ac4e441e9847600f402381e887e721d44398014816f01ec03c8b37038a071c0e0898d140e034c8508a09045e28141bc8fbf016e064c29a8537141e282c0e081c506ae285c75687bd0eb6064c0e081c5141a15cc2b6852f14220f741f940b78382071450681c7131a06fc3869013032e0b5c50583e9142214d429c830d07ba184c50a8b7c80f701e459b81c5038e070402c807b016e26340548a05045e428450440b780f608ec03c805900062cdc05b804703220d3c0f4c1e905932a7c1218b02829b29c41178a66816f01e402c81c7038202dc86e89c2816f07040e3807900f62cdc02c81910692270411789bd016e27140308eb90326272429a852f138e46844e5846d07ba2dd2077c7bb0e3e0b2203dc07900b2071c0e0807b1b9226ea03dd19300f202ac0698059038a0704501830b008e01242c990dd0382295452b8a5b038a280c03c806100b2000c59b82d914b22bcc191807b15c6046452f83c107722d2a03dc1c114b6070c77e807b226e1b14369814d07ba07ac587407b8042008c54b4079940201ec023803d00f20c2c59b81c11372019403980d90102164c077870b072606542c0813b0226293c1178a5190b6217400a4a4f90ce21a400a470b84ae0c2c2c98573071e06fc0e082d706ae0d3c527822f14de2944539870b14d5293e18581c110b6217400a8113235903be03d89b901b201cc500803d00f20c2c0e0818f07260d5c1a780ef10b62174529801504f6044c7a28a5d0c222bbc5b140ef80f626e4500803d00e60364077818f861606fc0e0819505ae16041bc813b10c2217c8d340ef940201ec023803d1372020406c807300ca15cc1c781c107260d5c0c780ef14ca293c5318a690e17075c38540ef861609ec0e980ef09c204ec0898015076a1232077c1c10c222bbc5b1887501de455a577c1d314330ed42cb49b98322064c1cf858301c501ee03c8a0106162cdc0e381c1137601ec75c8191032627241c9839f06920d5c1a785350a5e27044e689bf138e46844e5822f0c0211b44de8b7f1d3a0a0203dc1c7038226e44e1807b0a6e009403c89bb0fb628041858b372146423c1c9839f138208bc4de8e5704f646948ab49b9838e07044dc91971381284e1a4832c937301e40128a01166e07040e389bb045e) (ReplayFast.packedGroup 6 0x1140e181c113c601bc1bd8041036a2cdc01f8871037a15ec2b0804b00b6071c4c580d913fe0e3c1c683890ad601d44f4827b050207c42de86690f921be472b802b041a279203ac03f038a070c40381c113c6202411789ed02ca0052025c1c3038a27cc4ff81c7131645d40718ecb13f20aa414f89e70b7e1764553824303d62c4a020c04500de070c0e281c113c63e8c4fa803f06f6201c0e3898b1012046c00a804113ce0a9403a80e320be3afc2bd846113e60f044f781bb13e20ee4031816b16d20f744fb4041838a070c0228807101207044f1811b166e01bc01f8015038e262c02084650096038c1cf829f13d208bc4f681691c55012e0e181c5038e01144c580410096201c40481c113c6046c59b806f007e00541bd82d920c601dc02e81bb13e2155c2b089f713e60f745608afd00f23cec5a6407984ae09840fe8b28808307140e18045100e20240e089e302362cdc0378fa313ea00fc00a81c7131627bc02a82a91cae27a411789ed1cc615ec2ab856101c627dc4f983c100ee01741dc89f107ba2da201fc1c3038a071c4c58025007e01048ba85a680df070c0e28045100e071c4c581c113c6202459b80cd015e029c4f980790236047400a89f5002e009c02089ef07820ee45518b0b04861aac03740798386071402281c7131607044f180ad13d22cdc03c89e7045e27b41bd80d3037e01ec16b834b1f1e029c4038809235a00fc00a81650372158c320407b8386071402281c7131607044f180ad13d22cdc03c89e7045e27b4053880710120e741868307061227ac4f281d71c56059400a802715a22c041618233162901e60e181c5038e01144c580cd00f20e7403d40798386071402281c113c60dec0e3898b01a606fc16b834d13d60d544fe85710ada0e2c1c4856b0c9e1ed43dd8e3d0d3a199c7bd89ff0c2e27ea039c5570ac61922022c07906f601cc022811b02a61c32022c04500e601e41bd8b37038a06fc0428307069e0b5c8cc813b054a034c0a681550e9201e41bd8085069e06fc18382d702760ab415280731e963eec8da414d837615dc0cb413b8276011403c834f038a071c59b919906f606fc18382d70e3e46540a6413b869e0c1c01382ce810b01142b6838f071a0e2c0e281c70056021416481f103220d5c17281e905ca082c0c88349073a01e41bd80ad235a04740d4813a85cb082c0c88349059202140228079166e07140e381fb029a029c01f8160841706441ab8349073e021416481f1008a01cc03c837b166e07140e3820b1cae0534071803f0af605840aa81ba84170114039856d071e0e341c581c5038e00ac23b81e9932a26444c7820b1345064604282c9008a01cc03c837b166e07140df90150c2606440aa839b1f4607a416b82150e923d2c29a84790f3e0ab402085a683d30dec1d2830905ca07a21cdc073032201e4164837b037e06a417382d7042a09b48d642c980e601e41bd839b0d860b240c881a905e50b26361839b010a011403c837b166e07140e3834905e604740d4813b0fa61f440a680b323360054762853508f21e7a09dc085008a01cc03c8b37038a02b405780a702c2001c00480271d8a010429b83c10592466c1f4813a8d8702140228073166e07140e386c3073e0d241ab8fc908ee0532361c0791f460e6c042804500e60dec59b81c5037e4054309819105ae05543a48f4b1f7614d429c84790d861e7e0e281c7133a40145b1474982b6057414f871f853a013a1cdc085008a01cc03c8b37038a071c16c83a5073a0c34184901507363e8c86b8f4b0b0614d429c80e3235d0e6e0c8861303520e6a309c15703210e6e80a839b015a02bc05381c50c2605860ad815d82ba058400a4613838a009c7a58fbb0a6a14e41f486130592289c50d8a211452287c51183dd0bfa36da1cdc1c5038e26544c78991009e075c00b80271dfa2b7a0f4c1bd0aee15ec7a580e3009d05364c98991045e265a042c04500e601e41bd81bf06a601ec8ca81bf00f20dec039804506a601ec0a69015038a071c16b82a5134215b41c580851e9606444ce85390282268c179864f023a1ed44cf877503d105361a982d7053639fa03dc3a51f720952022c07906f606fc185811505e601141a982d7042a0a6c8d6404580f20dec1858115029a1c7c039807b05e607c40aa81bf073615c41c7838d038e00ac02289d30fc2455c0218f7d1ed6273c27089d713aa17f43148199841a1bf43d7404580e63b4c039807900f60dec1858115029a1c7c1798f0302b205540df839b0e72011203dc1991ef901161bd830b022a1bdc0e380150086011475c8f7d1ed646b41e2857909c2184c0de847916c602e44f089dd13a2276c03d89de8e730ecc2da85b90a6e117c202471f80f201cc1bd81150e1b46cc0dc470b815a46b21cdc047022a0c2c1bd839b01fe46b21cdc11506160dec1cf91ad1efa02b42c480e280e701e41bd81bf00e60c2c08a86f70736033406c907f03691bde0e982f2873701e4039814d022a0c2c012837b166e06fc0e3839b037206f40ab818920061fb416b813905460a743f0822f0fc90e6e03c8073049304542bc9082829b04541bd81531efa15e40dc4073804a01e41bd81c5038e01cc06680590fa6013c3e880150236054c0dc85610e7237aa039c07906f606fc0a6807f01b2020403982d706ae16e2039cb3700f2)))) (q (q (ReplayFast.packedGroup 6 0x125c6fe416995aa05a45ae8b6501d205ae0e481cd023e2d9c090416987420e9c16985870b1a123c5ae81cb039a05a457f82c3090a291c51680f107420e64196884909d641920b4cb5d02d20b0c5b2416987420e9c16985870b1a123c0b4848516c905a60e481cb148e29b40a281431c0505962c683a703920e840e6811f02420b641788619092e12f45968b6f0272009c1678e6e8273073c0e6804f00a2080c1e486f4821f411c0df407d80fa043c0c8816902ca04e20b4c1910afe164421a81690bca3fea0b4c3ab073215fc2c88191086605ac140816882d701f481f8e4882d301f479f810f821e003c0b54165801e3922087c1cf0392059408780bb1fe6101c12b81b503220e9c0e583a107560e640e6820d02d204ec08f812102e205cc16c8497063a13ac6f18e2d1da22cf2087cb2103222d540b281b5021e08ec0e781c9017602f412b85cf080e07a41058849063a2ce41188ec90dfd082e2bf858704161444106c3b502d5082e27581c9039605c418e8de315c2066418e84eb16823fe459a41e9802605aa0dac165039e07240da8257017506d65958b3f1bb61bfc3828dcb03ea080c56d81cf039a3acc34a8a91002e013a0b3c3c90e7505960c8857f0b2210d41cc90531e02043e0c8807d0afe0e9c0e781cb074216441d58399039a10cc13e8ff304a2043c59f8b431c5a2cf45598a9d02ca099c52289d9018a01a454683ad004e3fba087c07d04a215fc2c8819108663fcc1d5839904fa08ec0e781cb036a043c0b38b7116622b24554840f04c207a20b3c10f07560e6413e81cf039605940b38aaf152a098c0f4ca4500d227620b3c3ab073209f40e781cb039a059c11a8a451456276437f80691baa372c54d8aa503ea19fc54441b58afe164421981b516f1043e0878abf20622dc20dfc0eb02d106d60e581cd16d62cac561841704ce3c1c5228a2b01e22b6a09dc57f0742161c1cc813a833307240e58b2483230ec40b5ce4900f905a62bf83a10b0e0e64074813a82cf0e9c1d083ab073209941338e2c82cb10342098abe82ab1c1c11a414d845a169a03ec07d07560e8412a814d02a700340078596829b073c0e5808b0237001c0048596810f16645b2407d87560e8412a807d010e0fc408d8a8f16b2073c0e6805107920f4c5aa83ad0d162aec2038ff282372c1400e823b07e22d6459c86990d2a1d54382811a82770cb488f41398afe073c0e48591017602f413b843282370f8c11b811389d60c74424410f821e2b245578263081a10ba087c40f206210bc1308b3081cf07fc14e820081a7085413681fc816b136c270847a81670aa407340ab98b631742068c588153135429983ae814f0e541c982ce80f7152c33b82990b7e38fa025c123037101161d98e7280830f7428b803f8e6a1ddc27d403d807e0c2c025837b022a0bcc01f804b022a0dec020830b007a011c385403d807e012c08a830b038e070c1c6838f0ae201140f8803d0272011401f804b022a0c2c0e381c3071a0e3c2b881f106f600f437b804100f6029c00a8f45135e0b640fd8211017e15840dc8e6702ce3ae44d989b108da2bb456e8b1100463bf2053c1f1007e012c08a837b0082025418580450ae60e3c1c4856b0386071c05980b500be029c4d491ad135a40440dc89b1009a158c4d589b70772171420d826b0e221d9201ec02b008600f47b589a7136a0664315407b8fae011c05681fc8097010401f80450386071c0e0802b134a463c41a8a351066011c02480cd00963efc0548a37002a01ec0f881c3038228bc2b98571071e0e342d4820d0c321bec51c872b010b0ee41e5407b82260de418582f280df0ee420d404b8382070c022802b007e01048c78a35038e269441988350ae615c41c6804b146e02ac00a83cd02261cac3d6807a809702143b0804503860704519803f038e26940238a2f008228d404a8b370ae615c41c7838d0ad600ac037874b0dfa0834131804b083502160e081c3008a00ac01f8041231e28d42b985710e8a02140378a36810b070c0e08833106a071c4d280ab002a044c34e81c3038215c41c6807b8c563dac51f406f8796012e18583b9147204647544041807e011459b8573071e070c0e381c10056010402589a5146a011c8ba8a2f147a01bc51b905f1f7e0a945198a3100f61be43cb85e280f70e3c1c6820d041e09841218a9280df071c0e081c3134a15cc2b8806f14820df403d904b1b8628cc2de829f050101ee3ce872b07960ee430d8a3880df15cc2b8838f0b7e1784037879c80f315cc1c783890ad616fc81640759ee219a2020c03f008201d41bd81150ac206f203ac1c3008a070401f81c7134a011c06c8049146a2cdc015807503e23f24519826104c62b1c03bc5e50b4d01d60e181c1145e15cc2b8838f071a416c106406f8e560f32020c06f03860704022803f00823ae451c406f892e057c01f8045038607040258a35146e0ee455e8b37007e071c02281c103862694023806f106620d416c809f0d621b1c36a807520c62bdc5a58323029501d60e281c1021e2ba2037c25704c207f4593404b807e01061bd8115049206f201fc045166e07140e181c70382278c4c5837b00de3e8c4fa803f008206f443881b50af6155c2b089f713e6012c03a89e7010627c475583dd15d601dc0af8b6880ef07140e18807093a3a945ba4075838a) (q (ReplayFast.packedGroup 6 0x41d429885291aca358c2dc85b309ee0a9c427897b11ee0cec0bf82c501e619445fd88290f6a1f040458f6b1eee0c643908105019a094c1ad8eeb05c20a244878fc911b5197e0e986111959184e2cc81d3001a120483a85310b7208ec6568ca7091232a473d84f70d1d181e16088e68bb3074c65245bf868e11da2b8c8a10f1620da0adc57102b644cc28545919d3e3fa22c6c1d12339161e2fb902a8aff025c41d4573924e24942fb891c8ae3074432f82d48adb0134721450580ce01a4457447783a214120adc1d10a6214cc0ad806508ee0d34282c5b3054e09520adc5290a6a14cc298800d20ea001c0e8850b0b7216cc2fa860720160d34153839505ea0c4412a808b02b6213c42a880710a6134c7a08b5e82b717d42c185770a26004400681c302b615b44a3897b130a19ec2698e85065a05040b985050c8115b62fa8513068619443df86e1030a05041968e8482b70044003800d105220bc1a186510f7e1b840c28141028e0cb40ad450b83a20b52282c4a712ae140605785cb0871129e29f84798882010223bc5330a6216e2217c1d1209110b61ba8f50884b074c6478cad05be32fa1fed03d08710fee14c80c887d30e7c1d282d287bf057c806855303310f360d48120879745c40958e390d7d086638a87671de1085610a821902d50f0629c835703290ebe1d78bb717760b0c5ce43af875e2f2c1638ba2875f0b0415f8ba6875b197c308415d82ba056c316892482bb0eb40ae822f0c5a22fa1d6c8150c5a237a1d5ce0f03e90e9e22b84631ff505be839850103310026004816e81ff002407f40a9801202a21d0c00922e50e6e0048f94873300248bf438f801245ba1c6c00907f90e260048da285cb002421642d780121092164c00907f509ae0048f9684a70024129424f8012093a124c0091fa908c60048fa6842300247ce420d80123ada105c009094d073e0048504839b002474941cb80123a420e4c0091ca906fe0048e64833300241d7416b80120b5a09cc5af0b4d044e207873a821f009472740f183523b6c090830b027d021e3e587991fa101f620783e080c71d4c7b04009810e16442c38009002e018c202807d213e082c02c80f11575018e004813903322a82004c06309d6043c20380092182021c2c6857f039e07240e585910b0e101403e8e9b000a38ca004c0870b22161c089840500fa05ac004859682272bd4087840700c613ac1f7805d00c2044c550410f8b0e164404381bf080a0ecc03184eb10920c740878b491ce22d1459041bf837e04e45ac41bf810e06761f88ef880c7018c550808707fe067404383f11be22d620cecad50036008c5479039160903c656a80950392072c1d58399039a006c0118a8f160a3e6c59c827b1642098451980f11409018e2c38591010e0194202819d00c62d720cec19d033206742c38591010e0194202820d07ce06fa106c10f08d6212418e8211041a2d220dfc10f0f62125c24e815f16a9044e0898aba833b16342bf81c90b222a8411881bf049201f41058005033a3a6c57a420b821e073c0e58e33213e2bd402c820a833b2a8408781bf0492067455d805904622d6404383f1039e072400b80bd080e37bc1ef41bf8b0e021c1188b59154211ac1f8857f0392072c288805b169209ac0b8831d00fa0f8c84f8751005237cc0df82b484d7073c0e5800500fa38ca124c46b042108c609c8aa08423072c0e48a3b039a28442c6858715aa123407a8a74841b1a5438d906882730ffc043c10f039e072c04390f715ea083455d81391542017404583eb002e101c6f68b3904c245245904139841a2aec04390f702722bd2106c087021e01847f8820d1f0e3e445aa840709d638245ae41398332044e09c8112810f01f4043413982fe2b52089c10f0d221b54089408784222a840438231027245045b24139969216342c385f502722b5424a82c3148508c659c83a70742090c58291411665052e036814e810f0844550807d02962c148a0808682972d2408783a7039e0e840e68027151e2b54095814b22822d9416982c3143601ac4ca4211839e072c03e808e83d300bc04f414b839607344f881cf039a287c0338998822706740a5811303d1083e0139036841b01847f9420b833a2aea0f4c19d1e9d06d6747868c8333007c56a4191848608d20b5c00d000e427a004c00f0012427a09cc5f50271043e0878ae482cf101c0b34169893a1d0a0b2c6a90075054e2038ed882773b840fa410f821e2d22031c3a10732142c424832d00c60662087c10f01d607240e6813a80c70e841cc8063065904ee25a8120821f043c5ae4139874e0e84169410f821e00440748190821f043c0b58ad4821f2d940878b5d03920734074811f0242125c16c81530369043e08781c9039a047c17881cd0392043c0908497023e0b643178169076e16341d08591073204ec19690471092001c27581e907b2059409c8dff15e20c8c58b41e9800e0e9c0e783ab039a014472185a88323411c09d410f8022043a0b4d1170392073408f81e907663ff456b816916ba0e9c0e483a1039a048430c8e49059e2c3415f8fad032107a610582d903d1082e0e481cd023d07a67fe815316ba07240e681e9092e04820f4cb6b0afe161c0da8af90a2213dc7728848837f2b5415f8b04836b07240e5817102e60c743cd41918392073408f812105b2) (ReplayFast.packedGroup 6 0xc548b341878546390a0adc955077224da059c0b30a6214cc0c3815b0b71061e05985330a75056e00680b320ea14d429985310a52061c2c185770a26004400383470b6611dc320806501160ddc196814102e6056c28083f7108e215442283dd0a7e0cf486643f782b602cc2998531030e144c19d81850dbe1b843ad87bf0f06251c4ab83dd08820fd20adc0b30a6a14cc29481870a2625ec427833d1efd02ce32c815b0c22061c05981d11a7a35341618c9a830f061c059815b00220744296853308fa23c432a83ac830f056c0c388f10c2202cc0e883f7030e056c00888f10c2202cc0e8847d07590fde27e83ada03a35220c3c5290c8e056c29a883d0a6214a40c342c59d3e060a059c0b3058a0eb415f8cb0875b02cc6be42c582b60b141fb83ad1b150fde16285830b0200441fb81cf08f90fde0ad82c511e20b866c3848519610b160ad85310a6614d4294883d0c8e061e17085b88167056c2898011001a074405985350a6e14bc29c861108fa0fb42d985b9054e08ec2dd806500fe062c0c388f7058a0fdc6db84f71a4d0fde6d38f311a550b16059853702b6144c29a852f0a7218442dc81d10b660a9c2dd806500fe062c0c388eb0fce11340e9801108fa23c48bd88fd0bee23ec2ce8887040a082406586b50eb21e142cd88e8830f061c16382c1196d061e00683ed002211f416283f7030e369c15f8cce830f13dc0c343f799260afc68e42c5999a0afc6d2418792f625043fe833d0ca211341fb414f8dae053a059c0b30ae219640c385310a5216e416282e1868e19041bb82e0858b196429d81878ae219640ad80b311fa0b140e981d10c2223c427a82a3030e095409883930cd216cc2ce85e511f609f42fb88c51ae6098c6de46698a56191a2b7c4cd060a17dc3d4418782b623c447e85810aee019417285b3030e16742b744f582b602cc47885710cb223f416285b5114e13d42ce82430adf206447d80f50bee1eca098c1d1054604c227ac15b01660b147b388e90b020c5409f80470fce114401588f10ae2196447e83430a2616d4453859d048608f447d80cb0bee3aec35a448983a204c61a382548167196416280b30261061e18a8007001a024404582a3008e390a098c5810aee074424440b38ae21964162815b000e003415580b302620c542b68e431272011c2ce8803130a18342678187057e0b1c07e89670a62251c04580691815061e18188030676144c0c386290f4a385c7588eaf128e16bc46041879006001c00682c10bfa259c2988947011601a45f441318ae2196405982c5055620bc18080f3030e390c015859d130a134c09886cf0f5a166431441878ae202cc32c882f01e60c040ad82c503a60c2418b8915130a18342698599197e32b416f8e991d1a18a2059c679058a0aac2b8833b0cb2056c289859d0b3e183433489370ade1e0c3dd87bd0f7e1b343ad86e10166251429889650b5e03f445f8243030d02ce370833b0386160c28984490d4202cc1fa81850f0a13d44b2852912f102ce0328069100202cc0158047105a0c04796456f8ae20b14289856f099213444b2882d0a620c544a28e43008e20043c1806907ef1ef43ad83f68cd30cec2898007001a1df42fc85bf0f7e133c26984cb0dc2208449783150a62390c495804701161fbc0348eb1057e302a2b8c2c502b6144c41e85710cb221542ce859f10a6210c26785be8c4f03ec09845bf86061df42fc8f408ae30b142c0857703a21964244c5b30b6a14ac17282a309120952162c659058913fe22585e2858b056c16284ff0a6214a42b885bf11fa20f4443834303860814103862702b623f433c851303a6190432783770f7a1f043cc8eeb04be231413e85bd0b9a177c47c462782b620f41cb839f05c30cb40a082e08b7f15c427f85290a620b1428985bf040a081c2dc8513000e00341a3847700ca022c32082a506ee05ac19681410cd20afc16082bd0cfe06143d986dd0d3a18cc31389848cff144c42a864f0f761a74319862710a519a62d9851303a619a442a8679067a193c3db85e504fa20ec131825f169e1cba334c5b303860cec0c286e11c2e1efc3c185e503a609f4470826304be2d4439745bf914220dc19e85bf0b720d1c320864f06ee1efc19686e1028206122dfc065048616fc441457189fe14ee2948646883311041ee841889ff1664162815b09fe14ec443883701fa225229dc15b040a081c29d85710cbf23f407e89668ae3070c0ad85130cf20d0c32887bd0f821e64775835b04be184c0e9857104fa17647de4613918a03f446a45d983a60a6c13e45718b7a17942ef88f901fa258229dc15b0c2220f415f8d9a89ff056c3088cc8858b056c1628887114220dc27f889501fa180432f44ff82b60b1444381d30a760b142cc81d30ae2184c65142c58b320b12170c15b11d623f41a1851306523e043c188a70f7e11dc370806503090b162ec81d3058a0b84298852909fe14ee15f8d6089ff056c28988fd107a0d0c32887bf0dc206140328243114e11dc244c3470c8d0b860ad801103a6184468a8d69057e23c41708ef322f50b860ad861103a614ec27f917a858b17640ad85810aee074c0a082c5057e0c8c41e88e702fe0b8430888f117fe0b9429d84fd22f50b8629885290c820ddc19683470b710b160ad8513000e074c0068b1d1ad22c6c308860d0912))) (q (q (ReplayFast.packedGroup 6 0x252435ac6ab06de1ad23cdc79b1bce17142e18982929b2534437895b098a1a92510c5eb144128ae061845b08ca1c44435893b0e422332514c1d12135289e2cc8dbc944b0fac28843478c3a18cc321862306e20d1c2dc49d183a2228c4b488c313a223fa511c4c9098a2572510c0b303a624ac7fd827b0aa6287e2138198868f0d1c1298476943b19f433d897e9437003421d90010505285e1c083730c8528562ab837502da06ea36fcc890dbe321a508c5c301363092507c1f30b8631722aac6470aaa190a506c4450bc5282e22a89a5037e453220dc3b9083528260cd84970216043440d4a0790ae20ec39088468b0316042c4840493cf14ac288857b08091cd633c84490a461cd4325c7b70c95266e0e384c513cd264e29585510331263632991328f131e244cd898d013a264a502c52b0aa638ea406c545088619e44064a038cd63362500d03b09a63a3409642e785da0b9c0b549ff804a375a4e7c9cf05860b045f2405d80ba00a40e88e5b002927f67958d2e93f7016406690e283f70a741bc81fb04f927e68c48dcd1c0127de1bf8fa093eb35641618d4093df342c4f78d0693e7339466f82c3190d27c63e48773094927be2428c8a93db049409180e903751b263b886c893d727ac53e8333150527ae1a0833d066e29e24f4c9e914fe0ce454249e986820cf453d49e788a21cd2266c4cd1cd63ab236dc33b06021b6a3c5c60101fa1e2a4f2c9e513ce147c2908a4a93cf27945248527150d279628e85230a4a29324f1c3290c8527861d883b3015e10d24efc0ad1ed127760e386a08a67180c299848a93b70afc1638d0093b326a41d7460586a218124ebc8ff11da218c39088c490d31be40eb885b118622c4390c36b10d11c5607980f511e1189e09487150e41133626686268f0b19dc71f475b8a3a13243c0875b0f092756131826718590b861708d8a93a7327c66782c1197527460eb83ac939f2fe486a8c0a939b19dc1b18b5722ed1816189860505a116461b78666830b16440c2450787d6141c386461189ae18424e5c57b0b1212fa4e4c55b2299271e22f81988d070a4434149c58116407c04649c3a0920e324e0c1cd200926fe22b8465017926f60118ba0937741dc0cc49b98ac202e484049b78a6e0662058c45b016126d67fd85db05423f22139c2731f8d023e04785b91cc20f024d9cec701ca26c623085b6935f016479349ad935a2e9400c8bea935b007c00d8b8893572f4400d8cc48ebb16243ae40a1818a0284344472582d60734791432586620ac47c18725064926a68bd8209075921861478339072108461b98210859310ec43084ad00ba0b221c6c3450719269e31c861c934b154c22a819881df180475680fd01dd0e260e883890b2d1c4e159871322e1268e1c9839f04f526860bd817306923eea058c0b118e1267e31982e90c410bae7e382eb06fe047a0c6c467031926760b987d702f126661cf83a505a1265e7128c76932b006434847cf87061f3a322c3c1032a14bc3224991822a06f24c7c2ab061205aa341ceaf00ce1a0a4c5ce4904a924ae33585d4924311443f2406f888601ba35cc1c50a4203d435c4875815e21c2019ce6900664342434c54f013a17148874761a09602741b587608a8311147a4441b888a170c8258dd908350da62a083690cce3c2c31541858a4e0d0c0c248618aa610e242ec2bf05863442427c5b3201216da424c37104211ade22884d100620c0407986b6906b3f4435d83fa903f004c2b085590241205e0078ee88b83169c2d1829d062e05aa225c6770b82112c72e481387ce16e2406c1c30a4e2b343c148098c6206623f6c36103491f9604b828b019118a608382fb025d132e26586288fb7070422380990fb51f86236853d204d1f6e2a68e828973066416b84b902bd04f618c84e702791f5e1ba81bc8fa704543e7c5630371178622585e080df151403743fb88a60fea313c3010c4d1eee2f285d28f670b0447a479f8ab2188a386c4e308ae0662383c7070e1a1f423cecd7b0582359a3cdc8d112a617044ad470b801a0fbc4a7870b18d505860088007001a05823cbc90703e62342366c6cd103512de25b815e8efb0cc419e89268ecb173413e47619d02069a3a8c5eb0b4d1d2e40a802f0fc51d26623859918bd02ae04d80aa8e5f244455887e88e5717ac2eb47218fba001c0278891101e2224008800d023e216405e810701322e2a38ac7dd00622232388c92d08ca1fca386c03310411c2e48788f705622482383c02f006a1fba37ec55b0c811bee26684d1125d0cd644388e9107a23c401a83348df322140eb88a48deb22c41dc88b88217042c486810710ed042e084810b10c91b7e1048b9a8dbb210c42683b9108d1b5e07d80f310951b3640781f310290cd640c833511cd1afe452807f10750c86190854f0d7d1b0e2f581988d7f0c8c35ac1a30f9e199a358c67d052e1cb2355c5490a9e25d2314c5fd060618a2354c1d1059d1a3e16f88c88a77004429d468b857e37da33fc42f03a60744053827c8cd313542558f650371195614e827a8c23136489f45718c7216ca29dc4dd09ae11ea211c0b3078a0f0c2ac8423033111f6008847b0aa211f2259c0110966057c2a9847e8a73082400e813a8a6b090c0108f468a27115404644fd81fa03ec40344f583a20b541889164889b074464d43f789ca) (ReplayFast.packedGroup 6 0x6842db82a304aa061c032802b089616443e387cb0eb21a7c3cc844f20ae23543f287f6889f250c3bd88ce8897260c49d894912d219f43ad436f8d6a0dbc48e814310950dbe1b786a50837130c511893086df148428e884483431aac0e0888b11462264442888d112a22744478361098a1474225416380f2187431986230166074c0b1810505e60dc432485530342116440441a180f21874059862303a618cc0b1810505e60dc432485530e1a43aa0b1c079001a0d1c30e80ef06da058c05d80950406074430286330c4602cc1b781a10c92154c38685a683431aac0e08371065a05ac0a082a50d6a068447f88e31306230c37582ff06d619f4430436f88b60ab4318816b03320dc42a9864886db179449543478d5601e4077861d0c4602cc1db83c509c61c3425985530c920dc419681410d6a25d4471836b03461b9c3b984a5098608164b48603091d058e30e80ef00f2058c10180b3001a0a0c10283ed0a0e169a102c6ab038201e40e8861d01de181431183e70c920dc419681410d6a23fc471898305fe0dac33e81a30dd621842d888c282c711642cd83c50b56286a03cc1d10c3a03bc30286330c4602cc008800d02be01e4324856507de0d2c1b8832d0dee0504082812109ce066410285db0182058c4eb81c10d561ad44ad88e318d60dac04e81a30dc61bac1b688a305fe0d1c2d688c310d22ab4430434785fe256c471809d06d6176c0e8879b068e0af4628436d8bb60dc40b5828503a221244c788c30f360ce4565856918a1058e00680c10bb60dc437b810502d60fbc0af81d110f221dc440886f10c614f442f816318d60db42e288591092263c154885b10f61f6419c81c7013601ec15d8c50840b074c00680ff074202f47fd827e82c721bc440843f050a074c00681d10bb6030442f836d0b8a199c3e5869f0f32058c3ec809b019231440e7c20918b9058e1568a2b1b8621ea03cc1d10c3a03bc30286230022001c0e9800d0c7a01e41ad839706f2176c0608163149e21dc440886f10c6217c2a386670b8a1f2c3cc81cf10b20a244e68b37158e098459741cf8b3a412c43d41638bb618cc35581631c8600ac2d0859d0f3608142c887c90f961f343a287990dd6073c468892d12a6113c82741cf839e236446684c5088602120e7c1cf2096248a102c6ab12ea256c471893b1306027420d41638d5607042ed81d10c0a058c494895b11fe228c4718289013a08148bb86e30fda05040a183c110ad08160e881db1559058e0e081d303a219dc2c887cd1c7a1bac0b1836f013a17140e78c5118ba31bc473888b057a08142b4c2bb0e590dbe46288850ada0a5c14788dd0b5a22920e7c09d0b8a1fb4632832318dd058e48d88ed11222344144917680f303bc31e81d10c3a1814319862303a61bdc082816300f2070435581cf0ad219dc1b785910f9a38f437581a7012a26d413f8a0713ae0d5c0b582850ada1c8448d9177112115b64659177110915a600681d11252256c47f885711460d84198835705fe0d1c2d683a11186238c0608869013a08bc624434792b607040e98ffb13061ac437181a7012a027413f88e2839f01e4077861d0c66188c00683471252256c42b835702d6263c151829d1ff61e6c46188e3018202740e743478d56188c31986f7020a0dbc2c887cb0f9a1e6437581a7012a395c503835702d6263c14282a90f36177c3ff809912a501e60e8861d01de181431986230022001c0068a4f10ee2204419886f10c60d8c2a383570cce05ac71e807910b2263c151829d05523fec42d80c10f36217c3ec809b039f08bc6324079850a19dc1b19177038e01e43ec82ad10f5058e00886230c3a18cc37b8121020a03bc31e8007001a058c0e783470a8e15b42b481d306de16440a187cd12361bac39081a7119602544da827e8adb04141a3854702c60044090861d0c46001c00686b50ad3293c1b186670f961a7c43781d3001a3ddc7b3802b009221643ec80bd088e0a544da827f0192026c42f41cf81de18f4311861d0c661bdc08281631102256c31e892902860d84311861d0c661bdc08289750a92068c37487990c3a18cc32d816b050a166c506898282c7058c4ba88811252256c49d854906c2050c1dc84c5034612943b986e682c715a41a38163122e073c435434790ee247c0e7c1430d69058e0088007001a13140b18a4f10de0d8c1dc89f10ccd058e26286b50b22050c3e4891b0ee60ee425240ef8c3a18cc31180b30022190c32083710dee041409084e7068e26940778163039e15a44a6856d127225cc43f8957098a0ee44f88590929b20cc42685690dba210c2c884c513e1058e0b18a128ad3159c2b4456d81de02cc320861d0022188c319864306e21bdc09084e7068e269429381cf0ada15a62b485470a962534498456d8c3a190c320862306e2004431986f70242139c1a380b3134a073c2938343038603bc33b81050a12164481787c68a1321dc4378a2f10d5073e0e58509229e166c2da40ef8166190430e80110c4618cc32183710dee04842738347134a04144ba88811312256c2a481c10cf228c4196914f073e0cbc1a28349118623fc42b8527145e24ec22e856d039e228c17f81d701de25a4882848a945f13141dc8443145d28c633c80b3134a256c28481630396066442b893b087e149c26283b9145f446c3994a2d90da)) (q (ReplayFast.packedGroup 6 0xac21f89710cf621dc0e081d1063a0d84191831f045e22e480588f506060a5c0b5828501be1a1c3fd869f0fc90a5e47a8971002200340e8835506a625cc30681710bf22174649425983a6096413e40fd90ee01e414b866f0dee243431083df01f9129606a80ba889f3604630444b84c631ba12cc0df000e074c006827f053a26fc02940fd852e01e433786f7121a19ac43b8259123e0d840e981d101fa33d466f8ce719fe098c46c827d0bb20a7414f82a1117222643fd896f04820be470840fd852e01e433786f7121a096448f8877056223d407e81430b1a213207ec29700f219bc37b8259123e243415888f50022003407e8cd50b1a05c207ec259123e074414b80790cde1bdc310890d056223d4302864701fa19ac00881d3001a112c2c681711406098c33f88d8889713ac6698ceb19e23d4c2878cef19da11cc2068f1887bf041c227429790ee096448f8361038201e41ca83a505ea18cc4b883df104e112c47a830f11320a5c2528333066e22e41d08972852f074c144829711b21d944b744a589a619ec0e88eeb0f5e40a416a444b87be209c31989710cf60e941ca887704b2247c1b0807903a60cc41fb83090cd6226413e88d905121e9a1fbc6330c410f7e31983c78616188212cc0790c7625cc12c83c707ee042c413844b0c660c441ef444b84b201e431d8973078e0fdc08588270bea28a447a86011e8a25721e3c44b10ee01e41bb863f12da05142a1863b12e614641e389710c661bdc486836708a623d419e82f704b5114e1a286a8883f05cc19643c78896096443b807906ee18fc4b681450a8618ec4b98519078e2434085836705fa209c229825b065e0cf435488f484b719e40e081d30ca21ed43e086e31dd60694142809504b6107a229c6790382074c188831511ea226419e86510f6a1f043718eeb034a0a24147809511b2414c45c43c78c7625cc33c83770382074c82c82f3061219ac1c6827d05ea0c2c44c88f511b2209c19e836b05120f1c4a8444b84b201e41bb863f12da18ec4b9851903a6112c229897120da243482c82f3071a0bd418588f5104e0cf4269902a88a718cc37b810b089f3dac413444ba2c2096443b807906ee18fc4b681450c7625cc05983f7121a042c16f88271a2e0ca4310866d0c66139c09e816b03320f5411485f30b4d0fde0e990590c2e0e341efc9710bf223d212cc87700f20ddc31f896d028a18ec4b9801108fe0c7400681d104b233e467a8cdd19aa05cc1fb85f507bd0fde0e88cfb07ee243430b90be87ef386c67d425990ee01e41bb863f12da051431d897307ee096448685f5089505160a08145065a0d24426444b86ce150c28c81a30c961b9212cc07910ee0fdc486825903a2337c2cc8d0087ef18fc4b6863b12e614641bb81c103a6416417986170cd60e3413e82f512e223d430688d90bf20cf41b5844b19e509661b382d90c7e25b431d89730a320ddc0e083f705b6096428588f5067a19ac2ff844b8cf2074c3288d0d0f82098c77588d9050a09f212cc54312e6146418e85f504b223d41a2832d0282068c15a86e50e2e1edc6e98651068208da12cc5f512e619e40e081d305720cf430686510c661ed43e086e31dd6069c1428259012a107e0b589a311b10fde31086330c5e07440e98cdb19e628a43d943df858237d447a871b14521db4319846f0bee25c21d0c5ad0b490dbe1b782bf0582332a1b7cd5519390d8e0e889d313ea074415f89d281fb0f1427180fc868f00440e981d10242138409a84e709ea25741fb88f50c1e276444c420588ce174a0d0c0b3211d03fe34a918481fb02cc1ef40ef8b5a175203cc011000e0034311861d0c6603bc03c80fd10ee22042a3867701fe21cc26181a10c7a293c1b186670f9a18c42a980b3134a0664436843f08b614744ee87d88343130c44085470c9221e41a58371065a145423686f7028213e408290250ef103fe03c80ef0c3a02cc008860309be03fc23f848e81ff137c30180b30aa6421c0cc40fd80f203bc30e86330c4602cc2ca801101fa0de437b81050242139c07f81a1040a154c0cc8163068e25a472981410d690d1e00881210c66180c7a142058c46187431980ef00f203f400883790dee048427380ff03420414059864908fe0d2c19681410d6a081207fc3790dee0414059843f0332154c324834b065a03fc1d081410d6a260c22988048343188c30e863301fa0de437b8105038203bc0d0864906960cb41d081410d6a25d44be89830986145433e87e083430044240847b0c3a188c31980fd06f21bdc09084e7020a1aac0e0807901de02cc31e8553134a066422c81630a22050435a8a2d12ea24a44c1851d09860d8433e83a882c7074c20f842104fd03f6355807903a2187407786050c66188c0598011001a058c1c9839f065e0d5c1a586f70c920414090855309ce1c340cc89a5078a10fc22d8a2101760a0c7d5848d06de24a447f885712d20d840a1852101fa1b620b1c6ab00f203bc30e86330c460044006836d02c6068431e8371065a1bdc0b5814102e6041414283470d6a25f447188a306d6263c15481a3130602ec40286e50dd20a0c04b84530eee1a7c1ed80c709f6019428a8ecf12d106860b1861d01de01e41b686ab038218cc0598011001a074432485530e1a0f143188199134a10fc22c845b01760a0c1ed8fab0a66) (ReplayFast.packedGroup 6 0x74c00685a7137e115c22e827f07d604240868145019200bc3a587f30b861ffa064c1d317522eb40648bae828b074c3668789185504360e981d119e2338c1048bb08213074c13f88590fba227444888850b86026461a40ab83a6003422c845f08ce118c14b83eb00de04f42ce80ab0e0e2ea45d68baf1762032620687968157189c407406f88ce001c75a404d80f2048430b866b0cde010407e900d01be042409e802b04b20514055804d008e1674037885f10d61f6443d84c5019221bc2e183b9013631f2064c67d0516071c21f8011000e074c0068455050621b480386390c7e21fc5278523066e193c3de87bf0d3e1e6435080c90bc2127c21b406f887e00340e08549021a232448889030fd219f4262809712421acc34f875f0f0201bc48384550506241480385230c722452037c5c300dd02ae0a2802b087e001c0e5838701560434464891107be014c481845b098a241c0428e7520950f7e23284570fd2241c04b838b8b8620d2055c1d3001a219442f81f30b4e119422b845d0fb221bc1f580aa870f001c233846300a5048602080fd024201e21a3c3b91ced072e444810d10b1048633781208347003405d845b0181048631086f706120c7a020c0fd201a162421f80df00f202cc0088105024e04841be830b0cd6185c0d1847f0082191c0e584530cf218341a3887912f223dc0e08549098e3dec3d686a10a3e123c4af43478b1210fc28c83470716131c26183868717070428c853d0cf202cc3bf87e10d3a0e1c7bd848f11e10e1e059848f12c90d1e43e8863098e16fa020c37d0c7645b48b5800d002205ec803843f000e0a5c060834708ce118c2d6808d008221e44a789330ffa250445d83b9013201ac5ef4041801a03041c3804110fa21b4435886f0fb219ec28b81c7145d01061ef80410cf624940ad814915f50d1e1c3800d002205ec803843f071611941a384c712f221f449288df12aa25144bf814907ba170c6944347943a0034008817b068e0034060804110da21bc43d87d910be0f741d4c5c3013632021c5ca1d001a03041c3801102f60f7c1a3804110da21ac437887b10be145c1ee85c316ee28ba020c1c10082246c49e814906c2145c1d4404183820e2c46588cf029201021efc4c7098a24da1c5c1c106d602747418c4109e213bc63f434790f2253c4bb876111b5072e2c4843f0c8e25ec4c284530a7a19ec263860d0396115422f82970715072e43f81c10166251c28b87e1091e259a0d1c0790022049c1be86170cd6041407e857b01be02cc00686390c7e0d1c1ef81cb034605f40b88511064e0faa0e5c44f0b1215ec21f81cb08aa117c2308297070e28741c5844b10e61f6428f81c70a11112e0e084b3089625842528952896724bc466892d0fde147c1b587da8897070422588d511a2129628f8a2e889707041b5876112961fcc28f80971d050e2e43f895713021d8447041a3889e00440938121061610fc0d1887f12ce21544c289470382152428e858d0cf61dfc47e869d0995068e2278011024e0484185844b0346152443e88330b1a16fc43141a38022049c090830b020a15ec21f80b3001a068c0a0851122da0faa0d1c60b03a2068c71a85b88347112c0d181c1071621f443988631ef617dc766444f898e130c4b243878a92151443741a38cf2112c2ba877f0d421a8c34e87bf034621f47bd88628347068c1c383610ae61942225c51f0a4624fa1efc589016612321a3c0790c7e18e400881270c2e19ac08280fd01be11ac7a98fab1f0a0d1c1ef844b106621540e0854910a619ec21f84a10ee21ccc291916b1089112e0e890bf210d0f7e0598007001a131c2628853126e119422e89c503250d1e082900d087e0d1c1ef854902860d840d186e50dce1edc3b984a1098e26147f485f5210d0f7e0e1843f10fa21fc33d84c70a4e409c2a2886f08aa116422d828310da21ec3ec809500d22ac21a3c1c310ce249449385490cf6131c2939026864f115422c85b2852f074c006829681fb01e407e810a852f09f413f829f0179042e059866d10121882084ca090216202a07ec0df00f202cc00881d306fa03f41d2863306120c1c18581210cda19ac0cc827d021214ec2d4410983a607442d484dd07ae183c08489ef11e222544f989db0dbd04260e981d1052e0c9c1d6917b05c2098c5e9820910b20424407432790e60424412429790be042440a40fd80f20df4059801103a60bcc090866d0c2e0664272813681bf01e4059801101fa048433680df033202d41a340df80f2004407e812706fa0484185861701be0c7c14b8e42863f16a423185a4852f0e7c4c782a304bb45ac2db425b84b6074c12e40df80f2074c00880fd024e0df4335825911b2037c0a2819f04b609762258c5484b7074c13082651acd067e2279160828b003425240df80f2004407e812706fa0484185866b04b2236430b8971020a21dc0e880df04b6247c0cf8141028621341e089730b1a42fc0a2419fa2c20dac0e8819f11ea0b3c1a782d5065e0d4442685f5064e25cc3948fe8833f0dac33d81c106060cc419387270e461bac396825d033d096e4b881d10c76270c4b9860d028b23d42fc90cf1a75037e43b8079002203f4093837d02420c2c335825911b20dac30b897103a2037c48f863b0c7e270c4b9896d11ea146419e85f90a860514181825a81bf))))) (q (q (q (ReplayFast.packedGroup 6 0x16a2252c5ab0b450fde18483f6893f244c48789050cf6129c483448f8cf6129a225c8fb107a23f44f588f10a42161a20cc63305ea212c4b389650a4e17e4815440189fa1b5c41243df8ac618721d4c39d072a190c320816d065901be2f6806e84b307448a9409b8c860dd404d406f8b2a074c0e883df0c6601bc232846104b2169c154822d01b616dc32d898a84b3096403741c3886e0f0204dc1d3001a190c320816d142a3d5405f839f04f901be020806f07be1064319900d087e00340e881c308aa1174200844b091e16d430286530cb6188c2d3837b0dee045409e816b22fa1e6c05f82850136127c40287ff07521fca24fc4a50dba127c0338c08894b2f5c60d80c518f9127e0e8915b0dba019c4e7409b81361f7a247c5b10c8619041ba816d229d112e22e845500de15ec02080b3001a10dc22580bf03760e4c0ca444b808201bc20c813d0b4d026e3cd88c3117222f445888ad114a151c14c86f5013615020e1c06f0896188a035c06b038622ba225c3df0c660104003837b0dee04542db844b08ae0144227c1870b4d112e020806f07be10641bd85b70bb208ec31981d3201a15ec21f8007001a074423483eb0f3602fc1e481bb086e022c2d986530cb618140b583d5050a0b1e4d682c71902363c6bb8c1f23062f62163c007001a022c0e8844b089e127c2478d4b198e36f416387e6893f25244a183a98a960ea2247c1d100d2352c6638dbd058e20f2227c8470fe601a449e444b97c2044c60d443782b2055c324441983a617542e9842706fe115c13d829d0b4d0f7e037861c827b074c1bf813c8753379433142af860a28020aec89f0fba203c447889b09a60aba0a3c011000e00340ae406f828e185c037916b063e168c1ea8309030e16da192c011001a18e431d8178839720e445380f31021070e03583df1071063e23285a2828f01041c185890af6004400686210c66072c31c863b031e05e4636804b028e035409f414780820e0c2bd8011001a072c31c863b031e05e40258c6d03a21884302863300de19ac2c480070752051c2ec8355017e05ac22b82a300a604fa0a3c3250b6e115442387f312a6246c483894f11da070c148867d028e02aa192c8bd115220e445587df114e22ec33e829906ba070c0a38324875301041c1857b002200340e586390c76063c0bc804b18da1884319866b0b12001c0e98407017e09f414e9095027d01ae0358067083101ae3ea806b1089063e00681cb0c72401c008847f03a21884302863b0c6601bc3358041070640340e9835702d60a14225827f18da0a0c0a0870b083619f40c782a5086e037c63585b1089e114c0e380c9094e0f741d488d909862352229c7e905621faa227c8f50fce23ac47884c3055f071c253418f80de072c31d81d10c421814319804107060d5c0b58285001a18e4803900d0cd6112c1418c6d0282004423f81d304fe1c2c15782a9086e168420d843f031d037e3f981c701bd106e14189531222248c47c82b118d5063e33e85e30f2a1e643ba818f089e23c20c7c5150836114c0e3856b031e1fea229c0df0a7e1e02227c7f7123a24240e3904c855f18cc1c1835702d63f0c157444b8c4218cc020838303960d5c0b580b301ae3af4003840104a6023a21bc5890a65072e33580410706072c0868c6d086e02cc22580d10325112e0598007001a112c0468192889702cc0e9800d08aa02fc13e839f032910de020810d01663e22086c159021910663f883df8a0a01b43ef438b8546169a1c3c545145d072e03781cb08ba16ca0e5c32703950b163ef80311021072e03781cb04b311842d941cb80820e0c335806f04b2003405f8c6d0282010400683830cd601bc12c80bf18da3d4c31086330b1210fc05981d1039600ac1c3816b065e18bc16a848f058a0e2a145c0cb05320a2c46e438b8faa211c428883b01360e2a162c00d017e0b144c0880312ae238432f8a10858b19e43c185270f7a1efc3db87990dc2060c309877b12de1ffc4a982c512690e1e003822900a50b162a2899a84b317642da41cb8c4218cc02083830b1215ec00680bf10e204fc4f6406f8cd601041c185890af6003422c8467024202fc43885f3133e072c31089ed00de04fa0e5c00d08ce11641c1866b024202fc2bd86171322119c003846300a20516721831e8243074c150827c821b055c32340fd85360a8c39584570ea10326482894312320324475404d907e013448a40df920e254c48d88ed019319f4055c35d0649021616e902280f3106428b8762809b3fa429382c480830484319804101fa403406f807903a619bc3358617009a02ac0648085021a04f614e827c821b115400681a3050615c4803410983a60432042c1d3052e068c042886f11a2254c33e828d02121fcc04b810d985a30ac1318c348213241c46883650382074406182a90e2239140b584c50056011c19788230c520bec7f54085852e068c21f81d10212026423282a91c8a05ac0158047065e043404e88c9119a205426280850da218a2086c86510be21ec4058365051a170c0e282fb1c29026604c885f01361f62084c1d3001a30c46158c35077210344ea8c33119a11741f540c981fa4034020812100f219bc3358617009a02ac00380c90212425204cc09d01321f8a084c041024203f480680790cd6185c026866f01563f0a064c13d1f86) (q (ReplayFast.packedGroup 6 0x12e4a887a30f4a1dc43db84a30942456c2b385450efa19444ab404183a20b54413882d1032208441788230bf20ee41b78da0805f01041e3838302160e84039806f01660664008804b0c421f4c63684c107a200bc413882d060607ec8b48821000e00ac02880af1046110c1a341fb905a0ae404a80b309ba209430784cb0bfa1eac27c869f045207ec2cf88151056170c41180af0fa20fec751802b00ca061c0c983c48453137441282b90c1e13bc407402f80820e0c08583a100e601bc0598199048e004402586210fa608a427483d7074201bc05980730332042c1238105008231b4008804b070618843e9822909d2131c15c860f001a07441d784e7080203ec0ca819307820d2401780810c8e02bc51244e78602130409686cf0f5a18ac15c860f12ca13bc44f44c78602130405983d71c86061c1cf82a9032a100409682af0d96385c222c96510a6200445f85211d5d08a6180838301660664008804b0c421f4c63681050982001c26e85a922ce00ac0288e7d045204bc057819302d61b3c32d87ad0c56139a1e8c041078e0e0c08583a100e601bc0598199048e004402586210fa6041426083d1088a137426388fb103223a418290e90a1300ac01a8031110e1f9c1548e42898f01bc059807303321374020838302160e841238011009618843e98c6d020a13040e882cf05aa10bc197834f06a217d42d480071c8600ac02880af09ce189426387a5105e14163db864c89cf25c44aa893710a620344c244c78c4a0c14873444582ae23c21e8c041078e0e0c08583a100e601bc0598199048e004402586210fa60414240815711f613a440c83d10166074c0e883d7055e08b438a839f032a20f21e8c3a100220104039806f0166066408583c70096055c1c186210fa613a430785a50242131a025c38309ce185c0254247821601cc02087cf03720dec3114137848e1752085c0730082042c0d4806f026e0f4421d80b3033218c47c943d1821601bc05980731375042e03780b300e606641e8810a82af07448b282d48217074c1d0804102ae11140d782f300de042c31144f1907e22a448189090fd2114407a852100621a0a222c13700e601bc008800d086a143c4ce43c5900e204403387d082af010421b815702b204dc03780b300e606641e2887120ee13c21e2c06f016601cc0cc83c509c6010421b83830742074c2224501838e14021e2c041086e055c0ac8137078a13c40d481d300820e0c1d082f300de042a280c1c50fa113c6039806f21c210ea09bc06f074201040e98137035e06a4179810b09e113f61ab810c89e3010409b81af218210dc380865b000e01bc059807303320e840b5846d135e16042f785b688db0034152829b017d11160d482f30c41091e2d682a7039a190a0afc65b0c8504de03780b300e6066402083c710e2057c08a813682bf01041e388712182050403780b300e6066426083a10022074c0e881230cd6185c13f815f0a1617d416789c320160cbc32d834f2282160403284450c4a1e943db87090c9a23044708927050e08bc1234445930a061442943f784ce09948b0415f878e010400888710246185c11981d3078e01040088871024619ac13f8617020a43040af8f5300de02cc03981990982074423684dd07ee1114253894b11aa258463585c309f20b041618ca0894f074c13f84a712aa208c46885fd01f613e465a8265184d129e0e88c6b06c60dbc23c84f9090a0b04650447983a2105c2068c21189d111650e88f511f6206447888ed11f20c140e28545088a1ae441e815911ee14543f043f787ae167c26e81d304fe074476383f688db3d4c0088041078e21c4091861700de02cc0398199092213a21e3c06f016601cc8358198835b100438a8818826f00440918f6d09ce04da039c3a10082074c2ab856300e619041ba834b065a06b48b143a18c660f1c1d043f7898e13c401783ae87430e841ce8041072a3d54039899f03710f7e0e9916122f6247445a822f11a90ea647d881911fa23c42b7883c874301bc02080b3094e0e84329898d075213742b181988743074416a84a707ee3d4c0a08633074a0e5403780410166074c1ef819909ba0e8423688a711e213f4170815711ce08bc4628f9304f911b623690fd00de0fdc25380b3008218cc1ef81990742001c26e84c11ea605040068505086e05640868507011a16dc2808479104a259449f894b12be0714247447989822d8c277889f1132226c44784791121141e2d585a4805f209444a802f0fed1416236806f07ee129c05980410c660f7c0cc83a1000e13742608f53001a022428280ad0c3a19ac19284f113d21062282c3a507ae26ca236c06f07ee129c05980410c660f7c0cc83a109ba3d4c0a0839d1d7a13f423684050b720c9430e446d9ea6074426e840113a6143c2828899112a11b444d450589ba100427788b503ae113227ec1d303a223ec40c8887114e23c441e89a9067e1e3a1d0c3a5094e01bc05980410c660fdc1ef819909ba13047a982f5072a074c30e866b04fa131c2788965074204344b3884b0bf21ea227cc1d119a236a427ac2bf1ab513c60e982e122f613bc407889f110a03ec2fe826319a113be0e981d113520f5c1d744c789ba074c0e88887118a23c44d482e122f6098c1eb8bd28967206441288070f1620ba23cc5450cf611e2253c63307ee) (ReplayFast.packedGroup 6 0x6dc65240f380f201bc017855d016600341cb81bb01e60aac15080bf08b20664085c4d90b5103ce03c839f1eaa00bc2ae839703720e94042823b00de16dc01780b30192136430a81990c9212d41fc89e68193001c0289168810b01bc064808505460a9c2d340df8166066422a83270b4644bc07940c980de00bc2ae80cb03a20b5406440cb805e02cc329898d228216d426a89c68193037c3178232810b01bc0038051005e16540e981d1131612241ce865b00f708b432186150b5100ce03c806f000e0144280804b005e15742ca81d303a2206c41087d1100e01ec408808510320bdc19d8033131612241ce865b103a08b4417835d101e19e43c182951eb500ce14282a305360a9c40786cd006620aa042c1d1069a10bc12a407b90421f442288807000e0144280806700f602d4407870705f2021205ac1d303a20c3c217822c80f71f444038067052208ec4108451000e0144280881901961c1c407807b1c860e541ce863303763d544168095103a19ec063869f209901ee1cf829d1eaa058440e82b1180101e6037800700a2012c0e981d100f218cc05a807b10361f44403881905ee0cec064806701961c1c407859d045a0a74415881506ca3842064c06f00f202d4064407b80de01e405a802f009601ec064c0c90e0218bc079c633000e014406f85ad089d037e003805103a222b445382c5075d032630a802e816b00bc0e886050c2a1c0203dc55d016613640cc843f0c66001c028850100f623a4472883d0fce142417d8067010b2a2c042407b8c6605040038051016a01ec42180670fdd01ee2ae80b309b2066411d806b08aa117c19c8301087e14040c284d1019200c4033814502b6211c42882dd0c2a01ec42b40c9867205043ea87ff0fe603cc33e81c308a605b43fe851b0a7e1e1c0c140b586720c04003805103a607440648185019600d401887dd0faa08b407982850169032e0e8814517060afc5c040c986720c040e9890310861fbc0798291016b2a640e18be705ba060203cc14100de001c028804b0b2a074c03c80df0196459c155839d061e262c08580b5126e208448188430fde23a403380f3038606dc5f340b5809601bc0a0807901be032c003805122ce0c3c2ca82ab073a262c08580b5105a200442980c911f60a4435b40b5809601bc0038051028201e406f80cb22ce0bd4187859505560e744c5810b030a140433d84cf025e072c3e883c510320a44055881d02da20a41b48831064a02d42fc882e8397074c0e880310faa1f9c07981c3036e45845f382431929070e0e88be91932090c65741b785be0aba0c2c81b0fd220fc47280f30f7104be0ad8145099e19ec280812f0fa2201c228808482b7074c0e89161176a090c5c2414583a22edc5df8243170d04be16f90e88217001c02881d303a222a445f88ad0396229c40882c5173a2e7c5d182c105be18b2065c00700a2140444f8889111a203c3ee88370cf60c140188451010a042c441408583a60cfc148806701962e140428b86821716b42d788a1111e148c1a1878300d2410206fc06f1fe90326400885300d2019c4a285af117d01e62d1806f805e15740598011001a135c0cc846308ba056c03780790192037c0bc85b702620c7a06fc07900de00bc2ae80b309ae0664231815b001a072422e81d101be3d543248c6d109e02fa06fc55d0166135c0cc839f073a042c0a240c980de026e059819309fa3af203cc02f0166157426b819908ba118c2b8802f0aba02cc26b819908ba118c2db80b3005e07242ae84d70332118c2e9809b00de056c2ca835513160a8c18f406f805e0034059855d09ae066422e8463000e022c2d981c3000e0034017855d0166135c0cc845d011a093423185b301160d4c032815b143a04bc03781170a0210fc0e4804b070618ec31c816b063603240dd8095017e04f42de80df030a410c4bf882b12a601e44a141858a0220043e887f30fe201e6269853f00f1037e3fe904312ed03261c181170a0200341f581d3028206a482985d7097a1c2c20d81ad0192037c1ee8184835b0a3414c87e2830b032406f85170a7e0fd427d87750ead056e037800d016600bc0e4855d09ae066422e83eb000e056c046815d8c6600bc2ae80b304a618541ba81ab096a43d20adc12f005e01bc00680b30392157426b819908ba0fac231843f079216540e981d10b6644bc2db884f0cb6185411d898b0bae02fc3cd84bd07aa0e5c14281bb086e0b1a097c02f0166157426b819908ba118c0e8912f05a901be017855d0166135c0cc845d00de07241cb81bd08da118c2db411d880206b441e410b89ae0f540cc40b5905e06144034073805e15740db88710fae3d32037c02f0aba02cc26b8199039200341d3806f017e06dc43887d70c9214341e789ca80df074c1bf827c809700bc2ae80b303a6003408e8fa306f6416402581c909ae06641d3846504fa02fa025c02f023a074c1bd82f3061218642d4404191221f0c0ae402f816601bc03981990c623e4c03780b300e6066426083a1002207441238105005e11ac7d5847f08f602d429d848709be3f2c16a861d134e10cc31f8041009625c447d815b06de042c6d0404b83a20b54025897311ea247c7bd83370bf214143d2404b860a074416a804b03f623a4284915b025e1b2425141fb83a217e449c895707720dbc085ccb91a7d))) (q (q (ReplayFast.packedGroup 6 0x2ac3ec87e30ffe1f9c0e0836107ee19f406b40ab806602640e380ab06c2025c41d88c511ba0cec17f8e10815700cc01780b310f6218c437867d0392037c0558e8710c902fe06781c7017e21ec42f88630cfa0fdc1af80d785fe0cc470940cf8fb2050c3ea40bf828615fa057c8670fd6025c465406983a216cc1aa80b3032e0e5c8a78181109e02bc05f8bdb1896312419188410fd601a448c40bf83a2266415180b303a602fc104831f0b4e03f462e861503921e6a05fcb9317222e641918606815f074c0e88c39171a082461b409b90b21f74442888f113a221c4458837012e0cc40a1852500d21a12043c007212901be642859918a1012e0e8912f0b2a16cc1aa898b13320a8c1d28033109e060401780b3009604dc2d381c90f3601bc1ea80b30392003405d81d303a20c7c6a58619010e026447687970f39021e0e78b9680df1e6c42c87dd114622740438b72809700cc008800d0c7618e40bd4033805e02cc003855d0066026c0259175015a118403781810b6501be0198007016600bc2ae809b009602b423091750b6d012e04d806f142a00cc017855d0166001c00680bf03321184025809102b206ec63683930c89012e00680af006600bc2ae80b3017e066423083eb08ca119c04d804b1f3205742d1404b806602bc017855d016602fc0cc846507860374037804b0a1a12fc0d580cf0c720d5430f863302d5033e01780bf0aba00cc059819908ca119c0398700817f00bc025809b09b202fc438861e817f12c401740af813601bc50a8033005e15740598007001a116c0cc80ad015e3e644ef81bb18da12ac25783930c860654502843b01de0242057c007016600bc2ae80330136116c056819900de0034287815908721d74257887501e627dc06b85d4815b066426d80be80df026c0578033070600bc76080ad0aba02cc00380cf1d8e0ab4124822b00dd033e057809b10e200cc017855d01661854258818f033102be056802f0aba02cc32480af033200cc2338465019e073407dc6330b45033e23384650552169a05fc0e301c20aa412440af813600bc324855d09621f5a056c09b005e15740dd8c6d06ea192204dc033005e02fc096809b019e02b4040814c815b00bc0258033015e02b405f812d0136136c26b869b019e18ec31c855d070619a41e1800709b2135426080b3001a168c2d4807b0b5a459c3078091073a0f7c0ca8611028206a40b6810501f620940b082e081f7183c00683ef038a03ec086893e81f727bc65b812b01f62f245e38bc5081a23b2086c94b12be123c4b2410585be27bc47882b11239033e01780bf09b2136c26b809b0d3645a40e8802f017e135426c860b05aa033c26d855d025a0e0c33484c1006602b4059839d05ea043408281a9032a0cb408e844b0efa10641d682e1196e0b040a3410d805e02fc26c84db03a2135430582d50096157409683830cd213043e78141021a0474026c04d0751033e01780bf09aa136430580330136033c26d855d025a0e0c33484c1009601fc03c811d02b605ac1d484b10f9e0504026c04d067a0cec42a404d83a6074420c83ad22f632dc4f782c105be01320adc02f017e136c26c809b09ae1a6c05bc39d22d1026e017855d017e04b41c1866909ae136c26c84d50982162401980af009602cc00681d102b6182c04d900f0d8a0a942dd848900560d34323811d0b460ea42d783eb13ca12c4288814109661b6c41f885510a617e4212409b805e02fc26a84d902b6182c0968033015e02cc00681d1030a0b5404d83590c7e0fbc05b85b8830b00bc05f855d000e04b41c1815b09b600cc05985b5055a3dd40b5822b0491060e0e88c9705c2433c478413d827a229a0c0c1d106aa1b120b6c81b038a127a0adc02f017e04b404d814d864a12c43e7413d9022230426688b4825b00bc05f84d90096187a06bc5ad0b56024205fc033005e1574059819908ca119c06b80d5025901ce30a85a280df0044006816b039a13f40bc4033829a00bc2ae80b30066136c0cc811700de00342d1831f08b217ac1e1813d097e02fc039414d805e00cc08b8f6a828b1f9c55888f881e71c04017855d0f9e43bc321407ba2ba45a2019c03300de00bc2ae80b300f610dc04d861521fa03cc0cc86110aba0e0c2c485a9096212b409e81bd1ebe37a2079c5ed0b4501ee01983c1006601bc086807a816b135405a407b800e014401780b303a607440ca908f073e0e7403d403380de001c0068033011602242d7838b01e504be319844e80f3074430582d480670744019807905a902d623a848a80f300cc037800700a202d40e880790c0a16a203cc02f00f200cc216806f000e014405a800d0c86191c2d386150c160e3c3a0845908be0faa079c007025d02160e981d1010900ce01980f3000e01bc097c051025b074c0e885a3010b18cc0a6403380f200bc2ae80b3001a00cc26a819908b2117c1f5848d0e821254042860d0cae3d5432484b50f9d0216017800d0aba02cc26a819908be11641f587410c0618543204033931a00cc042823b009601bc27882fb000e04740e180f300a2074c0e8812d072a0dd41c1822d0c8616ac03589cf066904b603c802f0aba02cc00681bb025a066422c80bf0bce0482096c079005e15740dc8105010a08ec019804b00de13c426c811d05f61bec09686cb1c2e08ec22281c303a6) (ReplayFast.packedGroup 6 0x2f8c2cc8bda8097012c01780790ab601a42d5879a80f3012c03c800d0066030401780b3012e066426c861f005e135c1e184d509b613641bb863b065a12a41a28349023a33041d48479094e252a04bc45f0f3618548b54079805e00341f583ef0c7e01fc3cd845f1325012e006802f009601e41f7863f00fe0fe44c9407f89b2187a03cc04b07e201fc18e800d00660304017849701660044058808708c2025c0348199080a135426d808109b201e404d4097801a03041e180af01620744068834b065a0e545148097010503466a98ddd1aad025e1608dbc81072314476809d10c5012e0068033018200c400385b7034202448ba804a806b3aa401a407f806200cc041839f06960d2404b807e810700bc18e803300620cb41ca83971452020a058c1d100dd020e26b800d0182125c0598011032a01fc1f8845d046212540cc839b08fa020c04380e50092026e08f8035823a00d2041cc451902388c641407f801a030400380911d7e012e043806b17c100d665e81d3195632cc64686f1184900c6019802f0166004400681d1009600c4152808300fe00d40e484d708ca06642a8855b00d219240b985ad06aa0cb489785d3072a0dcc71a80c10f36039402480b10166125204cc865120e02744644035809600c401a80cd01b601fc01780b303a2026c2d385a3008e13640cc85590ab601a404c85d30f361814329849501630474663409b8b5a00bc0258031006a036c05980690332136c26a84d900fe01e404d83a8815f31ac06f88d0813701e408e860f03a2326c65b82c1199100d601a80af030e026c1ca8633227e0482057c04b006200d4058809901a200bc05985a70b5216b426c8069033102660e980af04fd00d60188099009600c403f8033005e02cc00681a3018215640cc84d509b2136c01a85a909b613540e981e70c220474067c1d3194a02fe6638263196100d611d81d30d7e233446a88df102a03d46528ba5196e00d44428187036e0c2446440999d8e026204dc0fb030d01ee1318c628063012c019802f01660044003800d013616242bc84d509b2136c26b80510062095c05d80bf0b52168c03d81870b5e183c1ce83090116065408f90fd1eca10e4043810918f2037c067826305be0b8448440cf83a6315a018c02f0136135c00384db00a2136426a81d3017e16a40c381e70b460e542d6812111c21f8c46688d5102a231401884cc817f00bc308809a815f074c8298a170ce216b42e9409b809608ec019802f092e02cc0e9800d013616b405780ab1256095c82983811e3a0dcc32984070392156432484230b4e13ac0b78203017e033c1d580ef02aa03ce2cc8d8c81df16646df40cf83a645840aa85991af102fe0e981d1017e0eac8b081551a6102fe0e88d4f02aa34da057c03303a600340e880cf017e02bc12b83f70176035e6248263188d02be05f802f013616b405980af0392168c0e885a70c3218cc30a8187005615640cc8455087e181410184070096019424b81d301e6084413f81630c92025416b84eb028a1cbc07783ab22c234c406b8d2c81df07446a78d3f01ae34da05fc0cf005e026c2d680b3015e07242d181d10b4e194c30c86330c2a012c129835b000e061c015800d0ab2066422a808b087e18141018065047600cc0e980bf0b3203bc079821104fe02540a2872f05760ac415e84531c22248a079c8dd0fc6233c0d684ff0d760a2a077c1d3001a095c1fb80bb01bb319c1318c5e817f02cc06e80bf0c91037e12d819e81bb02cc01785590332101c019849703a613ac31e838504ae09fc0b182d701ba0eac6ce81551afd03760e98d60819f00bc04d85ad016602bc0e485a303a2169c32986190c661854003804b001a15640cc84550116094c3028203080e0194019849703a6033c04a81a305ae10840a2872f04ae084432484eb01ba1e7406f83ab1b3d037e16082b11b22378c6e040dd83a2355c69c8d4301af0ac46f140cf806602cc0e9827f070a02fe195908e815f00cc0e9800d017a09fc043809b0b5a02bc3cd8c6f03a2314402580650ca6321416082d5028902be04d85ad005e02cc2ad8199015e16c423440af801a02cc017809b0c720e6c2ad81990c7600cc0e980bd04fe021c2d6804b00ca0f5405f861b015d02fe01781870c2a1692057c3cf07aa0f240e98633063e079c20d8ab10fce1c442298c6a815702f42188a1e813702cc03481990bda01a402582e50b65025e01784d7012d01a601785510df9012e034804b0b62025c09c804b0b6216bc017813100e701cc3214099825e168a04bc02f0166117411886fd033101a602585af00d200ba025c1d1047600cc01780b3000e074c006804b0b5a0a9c23b84890b760e4c1a685550c8e190c04c809708ce45d47ba8199071e030430a84db131a172c124811d040612a41d4844d198e026c65189f9195d026e0e982c1030627e465640998b9a176204bc6430c8e1554019802f0166003405d809707d60c9c2e58199095a10ea04bc033001a00440b8802f0166144405984a90bda0662025c1d1006600bc00685b3109e060405d804b0ab2156c2eb879b18f2021e04c886f0fe6025c468404b805e02cc025819900d3136426b85a28097074489785950b660d544c5899905460a141cb8033109e00340c080bb047600bc059843f0b12012c8a78197010e026c03480af017e)) (q (ReplayFast.packedGroup 6 0xcc008800d08aa012c0268193080a0f9c4d0404d809600bc01a8559016611540cc84db09b20724003808100a245a401981d3001a0e541d28fff00cd012e0088033005e00d42ac80b308aa066426d811f09b213542608007006200340e882d5023a012c0a081711eca05cc31e83e7087210144d7804d0399012e01780b3006a07242ac84550332004401984db023e042c10184d503a2001c16a811d09b2101c0188497001a012c202826b089a32dc0c18085005601440568fbf0856330430f80990c7604f412189cf075102660e882d507be04141d588a9045e2402042c455016600bc0e4840507ce15640cc84d922ce168c1ca839d0b560cb4323404b805e156405984550332136426a81c900620044003800d0112012c1ca839d065a168c2d583ff0c8e10cc1058a0480cf00bc2ac83ff1f61012e22a9167019a168c7d883fd0b56204a01ac031006600bc05981d3001a00d413f8297017a0dcc1c08079009201fc0cc404988ce26c201ac031006600340e880c1006a0504024804b0132229442f88d111921f8c0e083670a9a111c14881a50dd21b8c34f80c700ce20ec04d8085118a0ce417b872d159e2adc1608aac8137232442f8011023e20540588107048630b204cc04900660034060807280df239c476886300de229a042c34f04b1012e02480352182003401980c1005e02cc008804b02e201e404b83c3015e0264039c07301090266059809703a2232446582b1118a0d3c8ae82d080f701ec63c406f8a9a0ccc1178f088097003401980c1006a01240a080110652012c17a8633013201bc12c811f0162026c039c59900e5026e00680330182004408f80b10062229442f88d11192026c46f88150a9a19ec0839021048230b2058c1d303a2311c62580850d1e30a204cc04b0c66003401980c10092074404c8c53010a17ec46f4099809618cc0248035001a00cc06080310132229442f88d11192026c46f86f90672153433d83152042205204cc0df058201ca037c00d0066030401888c511da218c47288a711f602140e083670a9a0a1c33d918d0dd21b8c387872d0682090447e82690c76171447f404b809200d40a0800d0066030401881d31452073415482ad009601bc0398085058223e447688e5141e221a042c1d303a2035c628407383a60374642406f914a217c46888c9118a221446e81c106ce153417b83390d621b8c0d2404b83a2312c06f86f91189012601a90c1001a00cc060802f0166021c02480af078612dc04b4049806602640e88049056201ba024c0330132021c01a800d018200c4024885f11a2232c1b38085013601cc02582f505ee28a4041409b80622294142828f0526073444288dd04563b1a042c03311a2232c04390c1005e02cc0e88417082602140348097078603bc6a740858066021c00680c103a218ec3cd8ec71fba0b541b7808280e722940e8833900df0b54041404b8066217c2a681c1005e02cc3c288e30ab618ec31f8615012e238446d88df119a19e428c8443099e1cda024c0330132021c01a90c1006200bc05981d303a20fdc1b2804b009221bc42d828700de21640f982f922c22cbc6bb8d33081e10441208d750f0a0f0c440855b012d01be018803310b6021c15481cd05ea18cc18a830f10fa202c041867b038a134c19c872d1d2a38f434e8665110218ec7bd887e80930fdc0198099010e00d400680c100620274458804900de073431985a50456063c072406f87ee021c0e981d105522664448808303e6075c6994049806600440e98ec7055a0734319822b0b52224402481f3023e208c0838cf0809701cc4334035801a00cc060802f0166012c03c803500de021c04c84671d8e45d404b81991ede0f0c26a84d9015e16a4115815701060ac443388cb00e7027448d406f806a012c03c800d00660304018802f016600440e8806f1896037c61e8c61114a217c46581490486236c5ee8f6f015e1d0428883c308c6082a037c04b001a00cc0608031016602c40378073114a217c46888c90a9a0ac446280851876050c72f883a810b0d9c0e0833303a607441918c39186e2aac0d282db047a3c42039c1d300e60c8c1318c3880e70744039406f83a2232c037826300e7319c2cc8c4880df074c0e88748806b012c0068033018200c40e8803500e6187c07a808500de026c06888b111a2241c11782b122c223b40f9830f112103d60068033018200c463780df187a026c42f814911b618e42da4085809600d4039800d0066030401881d1010a026c06888b111a221bc483822f056230ec476814305a20d3c42340d1943a034443d897f117a244446e81c10a9a0d9c17e8333050e08bc1c891610dd60b7c0d340d183a2170c46482b105aa231204dc9231196170c48d4085806207446228c6518a2321419182c111ce16d432d82d080e7003401980c1005e074430a879b00dd00d60258079006600bc0598087012e00d403986330c2a0e142d382a902d501ce059802f009601e40198087012e168a01ac0b3005e012c03c8033010e025c01a835100e500d61ce839f016600bc02580790066021c04b83c30132003406080110106168c26c8615010a0664321879b0c92169c23080b506ae011c1f5811f015e0ac401a409789ae11940cc4079805e15448af404b806600c402585b7001a030400381d1034202448ba808700d6) (ReplayFast.packedGroup 6 0x71e0f081e31e6107160118c22838718bc8828b6d0c3d06f61d1873d077d06ee0f081dd156906e62cc8d9a836f008c66141b189ee43c20d6c41704ce04e20d5c12d18e5069e2cc8db68347098c78381a30d3202bc3448dfb04820d9c3c982070d5a405c70880a2834b0b7c24e8ed08347098435741a1890226341d6410b819a042a0cfc5ed0875065e0118cb0817f1a24104853902b602fa092c19b024906562cc8dba832716646c5418f8b3230520c3c59918f5061678381d9015d060e2cc8db082df0084601416d80423b8a0aac5e50b6904c60b78d0f02aa11ac0b68130830309b410b416f81ca348a0b6c62f00f2194c306908b1ea1058e8a386811f51058676b8f2f1dc5057600e8bb282ab0554689415b9b96375433581f703ea0b6412b8e191d4e176a0acc40d027a382a0abc13d0d1105566878d2102aa3462088c46b0ca6044403c8fed07920c7415c83bb16f60ad20aac12d1a3e04ec692840d04c604e437f8e0103c21a22003c00713fd043e003810e808b001c022414d800e375a0a4c0072005051e0039062828b001c7334143800e394200ac007002904f6131840d027104ee33585e50f764114203825701373b2437f874d0472026c1f241398f1a448209bc31d0d2d04c62cc8d26825f0f248aa412182421d9a025c04b010e05ac2f79032825b001c376412b80ce0b3c88641219baa372c1de8ff703ed0476003904682330bc48a34111800e286482386530c5e40d403c8fed0b5217bc1c68345061e187c337816a821b4184028410b89c21374028410988ea429a083c1b1017904167f0817a81fb18c42d440fb88ae06fa07ad0f902f103c616c914681df3f8c68f40e5800e2862071c2571f5100fe28a803e81c312746ef40df9846006c5ca40dd81ba008400c8bb881bb2fdc00e8b888013002482940d79afa31a41308d6081a318cc115905c819f098c6e78e008197045405d40c98bd21752063c0070b2d03062ae8117037102de1d88e58816b118407040b389ae12fa058c21503f902be130813a815b086408840a989b61a6a050c5030331027627b90f281370c7404cc4eb21c101ee04c807b18ad02668ac826104ca35c204bc481131a0b82043c04b044a08840b5400b8016048a042c4dd073101d603a8fd081070a6c14f90a281030bc40934079a30e2632039c019014101be07480f080bb0ecc02e406d8ac22782035c0e9079901a6184884880cf18bc8cf404d8c42156c30f404b859a19847f64035843618dc2d2402f8c46187c85289cb0aba13640cc40118ab2156c2ed4007800e00bc0088551139100ce3298a1680630c8c76f4011800e00c4065400d80464392003c04b0022001c019802f009a00d400685e500910136026802e801b02cc006819900d201040e9806680d3109c10280aa80cf0dcc32a404d8c22001a01ac079016600d40cc404b8cd6001a008c007005e02cc00881c90096156c3dd404b816600bc00884d703320e9c00340498ab2156c2e940418baa11642ed4035800e00c42f385d308aa16da008c077000f00bc05980350c320124184804d000e01a40cc84d70b51001e0268049074a074c1ca827d006a0c2c184839d005e186c0258619006200cc24b80b3001a010400385a90792072404b80c107d626cc7ee908908fa27440088083094e2354439809d1295004605781d118f200441b1836f094e3bfa008c8ed0b8a2312003c1d304fa00c4019802f01660044003800d00ce03044d980e31e6a09240408231083e01e2033c0b300cd01060248035061200bc30c8507006601241d281d3072a09f400680bb006a0c241858007009e01341ce802f0c36186405985a90392135c04381990aa201e41968141008201ac039874a80d707445c78599173101360248035061200bc30c831e809300bc01a861b0c3200c405981d30092416425d84b1033217c412e4049809a02cc01a816b06e2190c324807906f2012c0178619006200cc00381d11d7201243228ebd0282143c286806b0b6e023c2338097015216a472180cd08723f74057806d094e0dbc46a894b10e611e4037809d184901be16184f480db2314041806e8093186405980b5009201ae11884a48093001c00680911d72186424b80b3023a01240cc84d70b52080c7218051015a030420384ad095232dc1ef8cc103060eac1318cc68093001c0068091009201aa026c035005e186401980b3002200341c986f70976046425884b5033201b41a583570c9205c42888085009901b601a8393005e1bdc25d80b30962066425a81190c32190432183290a2201b4042c46108ba0322036c035005e1bdc25d80b30962066408c8619001a01361f581c908b60322025c02f03a22664183838d05a2186c1a88642806b00c40178007001a00d42ac804b00da023422d804d08720fb401785590591013601780350ab202cc0038031001a012c036808d08b6066426d84d903921a6c05b8035000e00c4006804b00da023401780b308b602440ca90f7009901b60178031006a012c042806d1f7e02cc2ac81d105aa01ac84e811d09b602640cc406b83a201ac04d406d810a02cc01780350096156401881d10132066426a84db05aa047404d80cf114a20ec03688ce81372fbc2cc8be4810b012c0188084813311642db40859da616e2033c1c90b5101362ac8199095a10ca025c0350166)))) (q (q (ReplayFast.packedGroup 6 0xfe88b80e51a9600fc6a44061a28e3ea476a82ed04ae094c0e7403f9a6a039c01f8ce11a7a34bc24e82df014e08ba01fc0e702ae00fc2068ce11a7a127476e80f101ee326a01fc0e7007e351c6708d0f037a0184626403f81ce05046a38b0716063384022849d002e00fc64d40e79a9234d411780e7081a34f469782630442343c1ed81a11c0e125c1158c4d03b2031a115c263081a3b6c16c8dc70e321bcc18e87531e1a3832073c11902ad010e1789055230208ac073804305d606a4140422b85e24604021811e807f1a643b78ed71e2e11cc20a840b090600fa0abcd4b1a6a08bc0ab840d1a9233840498edc82af08bc20683db1a922ee40ab8131039213dc88c874d1bc237546e583bb005a4624697822b033634f4191869282af08bc0ab8093189a08b434a86990d12016c38287550d5a086a0abc2311a5e024c0ab42318352103411580931dad01860308d49093a34f46e88d2f1d12005c34c8742845f04746a341ad835a1bfa116cbf71772313420b8265036908ae24b808081c313dc070411189ee00644ca8f7320e21b5438281108453103c13081b4837b105c13281bc844b44ac86941b5803206d2110c32309ee378a056c2df21521274056421f84ca14d210dcfa5082609948a8911c84331d4c8c2421781ca365a108c7a10afa3bea105c4eb1cf1082602c852b0a5e10a2103c0071a91081600f8cb684030e9413e41f7843e1b4a0f7c2571dce08020f2cc0f0042351a00dc1e50036007c5c341e5974600645f441db803e331a0cbc1971a69074e13081ee838b391c5d941c39756006c64541c19c3a2f020dcce311779024e8558092836f07146264185977a00645fe400da1be00345f5416f9a7a00745e141599786006c65b414b8de61c14884413b9e0e3c140574139837234f2058c16b04de02c2041c39f010504be0b78d34821314a4084406d88b601b2003c1d5000d048e0e08e828223052c11b40f984ae04ba07bc0f91bfa11bc07b8e04815b1cfc6ea86c70159042e25a8f850246120485b40bf89ee0c8c79d8ac51e1e432205bc1c701fd001e88b80e5000e008c01080170272044402f90ab17d603342cc820b2189001e0038111027202dc085813b041202fc15f868b05b20b7c0ac85390d2a1bbc38d8f5903c9056667b81a91db6047c258813f0b320c4488a8d8a82772e9415f91011df616645d582d917aa06a476d862f131a047c25890191cdd042e088810b0412084415f813b0d2a1bbc379871b03ca3d640fa413b825a360a085c139179a2e9415f9101175641dc25e806e816f001c1028bc3041235f429c868904c6056c6cc40a7881a098c7684097802202da003c1b702720444003809702b2042c34c86950d1216643aa871b030a0afc15a9101063a070c09e813b019a043c6848dbd014e081a0e1cc1517e23f8c32981a3069a3fb20c2c13b027a331a085cc05004a1a2409e8d9903722634085818482b3017c6018025019a16641058d8a812f025c6cb8d87042e3312080c5310919025e09c81c30d321a54348876f0de61c1436080970486056411b81db056207da04bccb1012e0afc2378fc50202125c67b812900d5070e6be82430d321a5429a87550e0a095c13182371b3204be18e81d2800f04e4088811d0386086409782bf2202166410d810f000e03346818db1227a205c0c2898d2162123210dc12d181904be0978138843304e460280071b25070e0e18211040a085e15f815984860562108c12d1981070e6be8d8319620afc1e99101092633da053c62f00be07c40d488170176101c12b80a71fa6070c335827c836f04740888d85027206dc02f8c0f004a03342cc8db704172634085848d031643ea103c025222a042c88641b78486330c6ca82bf02b31a5477d86ef0a6a07cc0f2412f9982001c5f54111825e42ac09c812f0042008c08890cb076a05245f5412f81ca044408e81311b0e03fc6cb4121840604ba088c11d0262081c0db81590416071c0c9862f022236243358f930c3e125c16c81210f8904462068110841704740988207003a056409c820b038e360c003816e8417005c06e814d179906de103811d036d081e0ac811d0262081c85980ff090226340c9420782b2047423586950b321c6c6db8207056a0c7403c4207857e330a0acc11d040e04e40108d95002e082c6c98d7d023a04c427b815902763662105c14d1809081e08e81311afa08146ca86950e0a1a643aa84f71dc641e40e4840707e207ec6cc4205825a364a0fec27102d507ee7808e8b1dd906164c686530bca123420185b2827304e40c281c4837707cc11a41ab803a26f20c2c1390376065c09cc11d0272061463a81ab03f6039463b41fb8d321a242cc876f18f62634329848108e213ac842813d18f106ae09c81aa830b318c09cc185027107661db85bd082e09fc14188d28273047409c8d8519621a5438d82bf03e20acc16c812d1b0607647ec41e7a00a357c4c641d9892e188470c80c70c5e09fc03d82d5118d04e6863813883a719ac53b90e0839f450489d83f10bba1e420d1d0051c4e450209cc1cb023a068c09c409b881e1794130809a8347179433581b90ca644148a69035046216ca09ccc6903463664207826702721a220d1c1a3039d07462ee9016834704b463581a31b3d073e0968d7e839704746ca41c9881a44b2020c66b0081) (q (ReplayFast.packedGroup 6 0x76626801d025a351201bcef70ede43ca00ec11d0012007201ac40f0369008e24b82d900021a9c3468e1f018a008c1dc803b007207cc0948125013d008e16c801900021a9c06281b500e607cc0cd8f63006d007601f8d2f1a6a026c6a340098012007469e40218646044200ec01d0012313200ec0e50012352400e8009023a00fc6a38021026219ac2f29045034238bc0214021881e34d411080e104ae41546704009801206dc01a4009806a008c65b8093006a01dc0048021026202dc0cb40218cd6034a004c077003a0edc1418093006a0084038801d081e01dc01a8093222e0edc1418061016e04c408781e303c2038c47788b311a63f9c00480331c6901862078d8900c2064a038cdb5082e07745a2821d112500860108071182619ac13a812f016e02c40984071804207940978071031d01de01a8093003a0edc876903d07fe3dbc2a991471daa03d41768252806b039403b8093003a021405a8c77229231d42cc803518f5021600e809300ee452463c8c75081a31dc76e8084816b31dc61f80ff0ed6021608c8c2e80ef039405a8093010a445c03b4085810a007408e80f7026102d6042801d1b32105c6be869904ca1cec3c985c7079204e42ee903480ef451c10e905d061a01dc78f8fa9018e460430b800f0f7626e47e6855302ad0296317905c812742ac04980a518d1024e0798093014a2f0c00e840f07b604e44c68653018e057c2f285b3180a160405a8531018a282c3fa40f3814a024c6cc813900e235f2049c093014b03cc00e80a5010a057455c83db0bea0edc5778653131a031c63b8481006a1a243468f17050631e46ea874f0932126c20683bb01fa3d820aec08501ff047463a408581ca029400e80ff010a103c77184eb1df20fc48029141063a44a2042c0ff014a02148a48db2810b1a643b78085063a079a07fc01d014a17d459b80ff081e044c7ec868d1dc6131429e874f07c2112428b8b3b0d421cd43d6862f018e194c312898681ff04746c240a581ca061c00e81930d2a03fc2078599032a02946de8ee309d61c14870866b063a44d411c40ffa292069a079c0f302de03cc68d80f318d22bbc00e80f3023a03de6ca81b11b2d03d62db8eed033d03ce07a815d01e503d607981c7035503ce0798c3f01e603fc63140f381ca00748a4813101fe04c434c87551b0a103c8968d86814b1a2435686990f26105c13291111dba172419080a48143103c0b040858d2a3d5c38d81de810313ac07a401d803a2d846c94035931a12042f28f1f006a44bc10683f109d61072038c41304ca073c11d8f1520621bfc1f8878d03a244ba00ecb61003a3512021c26f01ed00765b08c7300862d840508071010203cc00e9097043a058c18e898d0ca640143218085073218d42d4401d81e601c408e8b61010236ac0aa8131003a057e2f28e2f006a094c89d401d803a016c5e68f130d1a1c1470f874f043636ba07ec73512b103ce5b0818281a709d4058c1a1042a3b0c058407180e22d84050c0e51b5901c60408b61181a060c4c6848100e22f347d4816304ae0c740c8900504161c12038c24300e2087c1f88daf0bca44ba00ec01d179902065b08d8280f32bbc00a4069835205c202bc03f1a9d00565b080150087004c5a24015845600546cb80151b5a00546c3801503b2452402181951b72103402b8c1100f2432c0ce4057881a0084121816d217a13ac09881811daa2702021d1491b66005600a8043229204e47508fb700ae01a203cd13903023b540b582530cb616e200ac0431b26010c0508079229204e489c80fd002a36642068cfd218e3b7200ac015010102860218093a292365203cc03f1a7d010e8a48043014204c403c82771f6e3a8416c8dab00d2034c0798fb705b209dc04940d39a6e024e8a28ac480f34524050813101a6010c049815f00f203ca0afc18302ab13dc4c684811e4211c41f8876922264502069d149008636aa050c0a100af09dc7928ea11f6e44e4495866b00ad028602191491b56024c0c1913903023b540e6815502d5024e0a08d52808745240498043026244e407e80b7032501e603c898d211612048a791252281010e89c804304ee3edc750892b0cd63c9402bc5e9131e07340af40438142015c049401581a6068c02f8043035208b400a81710b763b4c39c41a3865207341738c4280af44e40c08ed500ae07340b5865b0c8e13ac0aa8599144e06f45ea41558cb6191c275898d1fda12041a684711c42068a034c0790ca601a40aa41a18cb6278a050d1490142361207ec07901fa0cb2050c0932292028411840fd8cb601e41a28fec8143024c8a481a10465015e06991391daa08748a38119039a05ac07e865b00ae191c2aa80a083433b5410e811902e60682119c1a7131a194c240805f22722f3c0c08ed50c5e3fb40e6816b05720d3c30481710212330c040819b0c42341416c83ca846304c419191851e26058c5e7422d81a6017c0d4910304e61c920d0cfa904ae0682115c27706d9076601f8d50837b103400e8ee2834314d46074173819a00948574167819a00940274093807e3edc13b8fa9012641142f28f010c2e059c2d140fd843a0f5c07e40578b120f5406a908300ad055e0bd859302e505062de8135825a03c2040c1a905e202047d78f5c81ef3b540b540f1807e3512073c4df0c39029e09a84b100d5) (ReplayFast.packedGroup 6 0xbb40ff40818002001c00e4077890226348bd4071828234ca037cfc10029008606680590352162c01080ab084e00ec74d4069800e00040784063800e00e2030c001000e351202dc01f0069010e1d2829d02e500e60008d34806f001c0008d3c80530004098401b8332035405540018002006c0118653131a09442dc85310126429c33791048047021c828402180b603342188106803700dc0108d7c8003006c000805d006d00066be801b00ba000200dc01b1b0a008c014801b01ca3f9482882510072449c18782d3069e0d1402182e11b0e089c0e090932166016c68c404385c2016404883f11b0e33dc79080431a3100e66be801b804600a400d8fe520a2094415c83e9061e0b4c1a780631b2a089c0308eef0072016c69040639fca414418782d3068a0d3c15c82510052016403580611b2a449c682804300723482022cdcb1baa0eec09081f48037024c011804520a2089c7f29051061e0b4c15c802900c63f94828830f05a60d4400d8345224e0d3c10182b904a200a402c80890122030c0c683f1080601dc034806f0086347c83b84b880df2eac4f78d0715c62b9c0b28f1720ca01c477c4069838a010c0e1401b9fca414418782d3057200a400d8063a126016c031806901be00e2031c1c5027630fa00dc0291fca0ae4828830f05a60d14128834f00b202441f8807700c601bc021801a80ef3cf401c875320f226aa00dc1c500362eca037d12720a2080c0e18d0902b61a22022c02320a2089c022406b80b242ea022c02902b2011409d8c68808b3f94828830f05a60d3c10182510052016404883f10d121a5477c8dcb0296101c0fa82571e023662011c001006e35f2000c001006e01140118027220d008e01b800100463662030ce29179d017e27b815080ab05ac12781f6804300dc0108045840a3012010c0370002009c34a814b0042366201bcb1900c200dc86d8c02806f04740728061008a015434c8755006e36146c38d1900ee44b202ac0611b05011602a8001004e0114030806a80ab0184000802700aa03b40a28d831b0a0284631405580c20004013805500be089c10791431f6a0b4c1888fda80bf2cdc01385f503e2360c6c38d8518c6084434c81131fb2103c16c8755098a125c24d83e10ca6386439a827f050601ec540405580c2000401381f100be0b842488227041e450c0118fb504960b4c1ca83111fae09f402a83c900de050c6c18cb11b0e02b467b406f912e242c0f988d680bf009c02f80e900d73e3467b405f80be009c113820f05963ed412781af06560412030cb190002009c113820f22863ed411d82b900c200dc0358c13023a303c0428e0080d73cc4799831d00d60b7c7c680cf03b501ae035801f21b232446638fe31c0206b4611406b82761a540a58d2518f23f8c68440618002450c15c820f0476009c1138fb5181a330400f8f8d1a0604ec7998f3118e60c74077403986463cda01bc0010043008401140359e6e39b47ab4023804e089c8a18fb505a60c4c82e4021844e0292000c001178600045e080e5000226b45c48bd10236008c5e683b100423e345d58ba502762e540a18bb306463cf40bf84f7029d008e5d2918b0d2a1c140a58bd302b6080c0f681eb057208ec0dd8efa804304745e7400b801605e2000cb190001006e64880991a4d0006000801b00c230140e58d7d1b2607c401080d7006a31a2010cd9b196e1a648c5876f042e32dc112809d1e3633f468d8497027a01bc8618d988003018408e89ad00421a5438d80011b0a32c46c58d831806318c16190ff1fb244040118cf680031a2435686950e3600e401b82c3211a43fc88080011a422fcc66b8d1f187e008c7ec403799862fac66082291845000634486ad007207c41618f37063a00040358f650a1a00167a986470cb24272000c2c30d121ab400086bd0d2a00dc242800509d642d4081814b02fa05d40cd808104c207a40574081a1c231e2035cf2918ee30440da89971b650016002800300021af401b8485010100e660a8c7b1b6e36c40628261081e028a010c021135a36146588d8b18063dcc16180010e36440477d86bd19ee0b6401c82e11b0e42cc68c80e9016900864d6869500d6046c0a580e5013e008404cc6950e360b0c8468f371a46349418e8099006d00866618beb198a0084648409f982a36dc6dd80211a4d01ae4d6869502363e340a5809f01ca01aa04fc69502961a246608c8b198e03a40d4866b02b6027c82282030e06047a035c9ad0d2a1c6c34c876f00d627bc6858d091a0e11bc83790fe80d726b434a871b01d206a405889ad1b6236f42f2809f1ff6054c03540b1858643fc0588f36816b06a415982b501630b6418e8edb023e3f8c258839d027d027e7bb913f1ece4172022c0e90089026e13c81fc80c301846be801b01ca1a643b7898d0902194c6cb847109d6027c80281371b31018604d89ad0d2a046c03082cb19ee18bc025866f05de187a04fd0850cd614a408480e70919026e4d68695131a046c7c6814b0596027c072811d0135027e8a0912f049e179468482ef0c5e38da04dc5810201024e1da8e48810b04f437f4079881e104c6d7406380c6052a03bcd85081a3622039c041086901c62768386805b00b41de40698646074a030c6f30e36442a021c0e900d100ee0128208801301e40044015802a002201cc0eb0215))) (q (q (ReplayFast.packedGroup 6 0x166b6801b1aba0014275850d00ee0082002c00b001e401400289fd226206e2007c00b06520cac007800513fa06e4128822300a9003e6b6800b063a003c674832b0036263424080e51ade419c01189fc801f357400d800f03721a640028f571dbe1d5411d825722820fc477c807d080e10f462b400b97fa007c0128d5d005e00166528d730586006c34c86911e6e3bec3b786c1063a0b640028f6500ee35bc85a810308de04a40be84970016419c674400b81d2002a002c005092100be4c69005063a3d5c11d913b2282117c72640259ada143403b84eb00363574010cd6f08e21da46e9874f07ca0f8c203840d07e207ec6b8401f803e329200dc12d002735ac004c3890011003e007814680230524007d131076a01bc01080110036025400785db0ba60a8413d8fc906e6188c03f80130976192450b852d0d85004e008800f076a01bc00d80950042176c2e982a11f92188c13d807f06e60ec480d90e0801f00840088f01004219cc33a801b012a0ed4037800f004a09ec14e829b002603640298089011a139422e89b68037008400d83b500de315c335802f0042004400780cd017a00942e9803b022a00ca01dc0210022174c06680251d6a187a017c021002237ac13c800f019a02f41da806f076200ba019c0510b3e013a009c3b500de00941c0827b01b21c7a008c041002200cc010800f0026033405d81b30cd6175401d80c12022059c2ce861e8077033401285d51d6a1872009c04100760ecc00880330042006c1da806f00260ec4007802500561d7402480450aee3e7c2af881f024e175430e803d05de123475a80d9008e05ac197806722f60b5446b83f311e625ac44b836b0cee0a2439840458762003c1d98025008901261d8800f0766009425d8045886a160c22d84552122022a020c03b076600440198021076a01bc1d880930eba010404b8e1880830ec41d982f306fa0dc42ea8459086a154c870403b802200cc0108395073a0cb401d89fb07620ecc870855300e500ee01d8020802300cc01083b10766010406d80d9019a01b421a80110aa6157c02286330c390116009800f008901060198021076a01bc1d8800f008202ec77a81af005f0134179866b005d0106019802100820e541cb867507620ecc009800f0baa116421a8f9f0022154c022c1570c4501061d883b30eba00cc010800f004a011402080490116062c02b80fb2089015e029831500a1012622a84030b5e06fc2ea404187620ecc3ae800f011202340c584551c9606fc02085d4808b0ec41d9875d00660084007802504a6023c04482e50312157c064816a80833f3c2d5864080670ed40378025008200ca021cd6f1ada35741108d6080830ec400783b306fe01b405c856120a6144c21a4033876a01bc00d89fd0042004c1d8800f0766010406d80d9019a09ec21a83730aa600cc0bd81308083008400d83b500de004c0078043008a15dc2bc84310aa6123400e89a302f60dcc13d9053074a0a7416780770081011601085cf0ba216f400d83b500de004c1d8800f07660094022875d1f9a268c21a805300a2160c18a829d091a05ac1ad812b22f60fcc3fc896312d6153c03a4045808600842e8827104f206840b58099010e187a021c0210b9e003c01280430806022c1e085b28087008401283b3001e0ec41da806f003627f409880830066010c13c85cf0a223e2c0228089078216d2022c5b1229e191a021c9a3086a160c22a858e8067173c12b8407076a01bc00984310092315c7e48ded008900861da806f0762003c1d9802500860a0c85880cd00ae00847c5808308aa09f42198f5f010a1e7a010c3b10766010c141805701720ed40378021019a42c400d80710026003c0128033011242640c48433059e15e42a9848d02f6073403b829d008100ce1d883b300860a0c1da806f00ae02e401080cd012a006c009800f00ca094c1b9817b0aa610cc03b803308b212443fc8ab112c5015e1d883b305060334858800f004a02ec2b084330b12115422b8f8b1dea0432021c01b076a01bc02b83b500de003c01280cd1bd602f41bf827d0106162c021405784fe0ec41d9828318ae35b403d807911a501160938ce8808323cc44b81d7116d00ee174863320f5006e00d803680430e54100401b876a001c010801b1a9100860038081008a004c1d880a7004203c200dc00701020ec400783b30262006c16c803b00ae02fc031403b8102011401d8e7d09c642e201dc04500360bbc16c83b3026202040128063064637e438c823b04ae16140358deb0122010429b881f0331006e0038081019a01141d8800f004a027403484b1013e12ec09981170176006c13c8083007605ac32e9084813f059c34d866b1c81027670c80f0808b0114040804d876a0ec404c80870c42013425f80b30151026618b831902cd01161da806f0762003c1d980450132001c00e80cd1bd602ec0d782f3005e19ac7af825321310266022808101270ed41d8800f019a27ec05d80850f9e00ba022c08104ae01141da806f00260ec40078007012600fc335827104f205ac0e682f3031200bc0b8409387623512022c3b1076604c401b8063064608e437f80071a8a001c6e580cd076a0ec400781f9007e011416c866b080e00bc05e4091819a003c06589fa810f0c2c1848166810b003c1bc837b0175012e76a82130096) (ReplayFast.packedGroup 4 0x2c1c01180170032009402c800f017e0b6470c84970f8a1d9c6ea802d02b5008e009803706461a440119071223242cc58480310daa110428e84c30a8a097c091805e8033000406e40138026006401c8d5c8033039400a8213230233dc0198d8b1afa00f47d982d919620b8401d401381ca075400a80070023357400d80b7003d003e0078d45000e004a007c03f001e2fb401f800f00323074072803f001e301c60c811d182e360c0aa80108033039401f800f180e306408e8c171b060b0c242907d002300145fa400f801e3f040028d93179a006468f8d830646004201fc001229635aa01ec0e500dd00ee1618713178100ce072804b002900be8a1820f057208ec0028f311a2500463488df303de3b7a006c0110019009688b814c8023445c0084023a24600da010c0950039007e0028d12803700dc6b0400f800235aa005cd61001634bc1ed846b018e0ec46b5800f1ae2072410c8d5c801f19ac82287bb04ae101c021400b89ee11ac08d8d5d02aa1c748bd8470800b002c00780090009003e004800e800b0474002400f9ac2002e005800101ca081a005c00b0102001c0008bb9025a018401f85e50cd624ac06881a10135002e0408007000200ac69e812d00c200fc2f2866b12563fec0d0825704f2101c21385c1034a0f6427190b919c1)) (q (ReplayFast.packedGroup 3 0x329400980270002016c5fe40038002003c00140158002003e00a801a800700045fe8003177a03940098d6d1ade044400f400381ca004c0008bfd16462c7c6b78d61002a2c640078017030a2ef47b980350d323b7c7ab8f370e36000c0b48245047e0adc1b282f705c5005e0098001005e358200ac0130646007a006c0e5001a0054697400d81ca35241178017026a0f6c01b8021003a2c1c096800f001a1a64348868900461d546f98dcb0052006424b849d19c23b6c16c82b701f207e200ccb0716061ec476b8f1702ee13b4279840909921d1a006c0171772003400e4017802604d41ed80370042007401580050052) (ReplayFast.packedGroup 1 0xc0038000800700240088001801a0e2400680e50002000c02e8d6d1ade00140058d128007000400180151ac2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26195 : (runProg 6 (evenMask 217) (s26195,get4 s26195 0) p26195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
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
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h89 h98 h116 h118 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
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
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u125 (R u123 (R u113 Z2930 113) 123) 125)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have good : Claims4 f s26195 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4038,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z988 u67 67) u115 115),Z4921,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u118 Z1966 118),(R (R Z6971 u85 85) u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2965⟩,⟨⟨Z288,Z4250,Z288,Z288⟩,⟨(R Z1198 u85 85),Z5564,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2136,Z7148,Z2136,Z2136⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z483 u9 9),Z4470,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u32 Z1425 32),(R Z6357 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u125 Z2329 125),(R Z7350 u89 89),(R u125 Z2329 125),(R u125 Z2329 125)⟩,Z3521⟩,⟨⟨Z692,Z4714,Z692,Z692⟩,⟨(R u96 Z1607 96),(R Z6714 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2477 112),(R (R Z7639 u85 85) u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4082,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1028 116),Z4958,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2007,(R (R Z7042 u74 74) u89 89),Z2007,Z2007⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4306,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1236 96),(R (R Z6062 u34 34) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2212 u59 59),(R Z7211 u74 74),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3337⟩,⟨⟨(R Z560 u67 67),Z4534,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1477,(R (R Z6410 u34 34) u98 98),Z1477,Z1477⟩,⟨(R u48 Z2361 48),(R (R Z7445 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3572⟩,⟨⟨Z746,Z4746,Z746,Z746⟩,⟨(R u96 Z1650 96),(R (R Z6752 u74 74) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 Z2674 116),(R Z7702 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3854⟩⟩,⟨⟨⟨Z180,Z4146,Z180,Z180⟩,⟨Z1100,Z5072,Z1100,Z1100⟩,⟨(R u48 Z2032 48),Z7073,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩,⟨⟨(R Z352 u67 67),Z4362,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1316,Z6137,Z1316,Z1316⟩,⟨Z2242,(R (R (R Z7248 u34 34) u74 74) u98 98),Z2242,Z2242⟩,Z3417⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨(R u32 Z1534 32),(R Z6466 u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R Z7515 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3649⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4773,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1812 u115 115),(R (R (R Z6819 u34 34) u85 85) u98 98),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2796,Z7812,Z2796,Z2796⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4200,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1160,Z5217,Z1160,Z1160⟩,⟨(R u112 Z2071 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u118 Z3202 118)⟩,⟨⟨Z401,Z4414,Z401,Z401⟩,⟨Z1381,(R Z6246 u85 85),Z1381,Z1381⟩,⟨(R u112 Z2281 112),(R (R Z7310 u34 34) u98 98),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3456⟩,⟨⟨Z653,Z4658,Z653,Z653⟩,⟨(R u32 Z1575 32),(R (R Z6556 u34 34) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z7578 u34 34) u89 89) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3683⟩,⟨⟨(R u50 Z902 50),Z4883,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6897,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2865 u52 52),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,Z4926,Z992,Z992⟩,⟨Z1978,(R Z6988 u89 89),Z1978,Z1978⟩,Z2991⟩,⟨⟨Z294,Z4266,Z294,Z294⟩,⟨(R u32 Z1206 32),Z5954,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2168,(R Z7175 u74 74),Z2168,Z2168⟩,Z3319⟩,⟨⟨Z519,Z4486,Z519,Z519⟩,⟨(R u96 Z1444 96),(R (R Z6364 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u125 Z2337 125),(R (R Z7358 u34 34) u98 98),(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3528⟩,⟨⟨Z705,Z4730,Z705,Z705⟩,⟨(R u32 Z1630 32),(R (R Z6721 u34 34) u98 98),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2481 112),(R (R (R Z7648 u34 34) u85 85) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4102,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1034 116),Z4963,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2014,Z7054,Z2014,Z2014⟩,(R Z3075 u59 59)⟩,⟨⟨Z329,Z4322,Z329,Z329⟩,⟨(R u96 Z1244 96),Z6086,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u123 Z2218 123),(R Z7220 u74 74),(R u123 Z2218 123),(R u123 Z2218 123)⟩,Z3352⟩,⟨⟨Z565,Z4550,Z565,Z565⟩,⟨(R u125 Z1502 125),Z6417,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u112 Z2375 112),Z7464,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3596⟩,⟨⟨Z761,Z4754,Z761,Z761⟩,⟨(R u96 Z1654 96),Z6766,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7727 u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3861⟩⟩,⟨⟨⟨Z185,Z4160,Z185,Z185⟩,⟨(R Z1121 u54 54),Z5158,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2041 48),(R Z7083 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩,⟨⟨Z378,Z4374,Z378,Z378⟩,⟨Z1333,Z6154,Z1333,Z1333⟩,⟨(R u48 Z2253 48),(R (R (R Z7254 u34 34) u74 74) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3432⟩,⟨⟨Z634,Z4618,Z634,Z634⟩,⟨(R u96 Z1548 96),(R (R (R Z6494 u34 34) u89 89) u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2408 48),(R (R Z7524 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3658⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4778,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1818,(R Z6835 u89 89),Z1818,Z1818⟩,(R (R Z2813 u51 51) u53 53),Z3883⟩⟩,⟨⟨⟨Z262,Z4212,Z262,Z262⟩,⟨Z1172,Z5233,Z1172,Z1172⟩,⟨Z2079,(R (R (R Z7118 u34 34) u89 89) u98 98),Z2079,Z2079⟩,(R Z3236 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4430,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u123 Z1396 123),Z6257,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2292,(R (R Z7322 u34 34) u98 98),Z2292,Z2292⟩,Z3464⟩,⟨⟨Z658,Z4670,Z658,Z658⟩,⟨(R u32 Z1579 32),Z6569,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2458 48),(R Z7585 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3701⟩,⟨⟨Z930,Z4907,Z930,Z930⟩,⟨Z1919,(R (R Z6906 u74 74) u89 89),Z1919,Z1919⟩,(R u118 Z2870 118),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z4932,Z1018,Z1018⟩,⟨Z1992,(R (R Z6994 u34 34) u98 98),Z1992,Z1992⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z298,Z4282,Z298,Z298⟩,⟨(R u32 Z1215 32),Z5998,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R (R Z7192 u34 34) u74 74) u98 98),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,Z3323⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4498,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z6373,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2343,Z7408,Z2343,Z2343⟩,Z3543⟩,⟨⟨(R Z718 u74 74),Z4736,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1642 32),(R Z6736 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),(R Z7682 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3824⟩⟩,⟨⟨⟨Z159,Z4118,Z159,Z159⟩,⟨(R (R Z1063 u5 5) u17 17),Z5058,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z2023,Z7059,Z2023,Z2023⟩,(R u123 (R u116 Z3086 116) 123)⟩,⟨⟨Z336,Z4338,Z336,Z336⟩,⟨Z1255,Z6120,Z1255,Z1255⟩,⟨(R u123 Z2225 123),(R (R (R (R Z7228 u34 34) u74 74) u85 85) u98 98),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3386⟩,⟨⟨Z591,Z4566,Z591,Z591⟩,⟨(R u32 Z1520 32),Z6434,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2385 112),Z7493,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3616⟩,⟨⟨Z765,Z4762,Z765,Z765⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6775,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 Z2780 118),(R (R Z7738 u34 34) u98 98),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3866⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4174,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u118 Z1140 118),Z5197,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2048 48),Z7091,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3184 u54 54)⟩,⟨⟨Z383,Z4390,Z383,Z383⟩,⟨(R Z1355 u89 89),(R Z6177 u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2260 48),(R Z7287 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3439⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4632,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),(R Z6519 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),Z7532,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3666⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4792,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1852 116),(R (R Z6841 u34 34) u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z2833,Z3974⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4224,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1184,Z5261,Z1184,Z1184⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7125 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R u125 Z3252 125)⟩,⟨⟨Z470,Z4442,Z470,Z470⟩,⟨(R u123 Z1406 123),Z6298,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2304,Z7328,Z2304,Z2304⟩,Z3500⟩,⟨⟨Z665,Z4682,Z665,Z665⟩,⟨(R u96 Z1599 96),Z6586,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2467 48),(R (R Z7593 u34 34) u98 98),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3716⟩,⟨⟨Z936,Z4912,Z936,Z936⟩,⟨Z1924,(R (R Z6922 u34 34) u98 98),Z1924,Z1924⟩,(R u118 Z2882 118),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4070,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z4936,Z1023,Z1023⟩,⟨Z2001,Z7002,Z2001,Z2001⟩,(R u123 Z3035 123)⟩,⟨⟨Z309,Z4290,Z309,Z309⟩,⟨(R u32 Z1221 32),(R Z6035 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2191,(R (R Z7204 u74 74) u89 89),Z2191,Z2191⟩,Z3327⟩,⟨⟨Z548,Z4518,Z548,Z548⟩,⟨(R u96 Z1458 96),(R Z6404 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z7424 u34 34) u85 85) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3559⟩,⟨⟨(R Z723 u74 74),Z4742,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1646 96),Z6745,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R (R Z7693 u34 34) u89 89) u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3829⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4130,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5067,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2027,Z7069,Z2027,Z2027⟩,(R u125 Z3134 125)⟩,⟨⟨Z346,Z4346,Z346,Z346⟩,⟨Z1307,(R (R Z6129 u34 34) u98 98),Z1307,Z1307⟩,⟨Z2233,(R (R Z7239 u74 74) u89 89),Z2233,Z2233⟩,Z3395⟩,⟨⟨(R Z612 u74 74),Z4582,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1530 32),(R (R (R Z6454 u34 34) u85 85) u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2390 112),(R Z7508 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3620⟩,⟨⟨Z773,Z4768,Z773,Z773⟩,⟨Z1770,(R (R Z6796 u34 34) u98 98),Z1770,Z1770⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7750 u34 34) u98 98),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4190,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1149,Z5213,Z1149,Z1149⟩,⟨(R u112 Z2064 112),Z7098,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u125 (R u118 Z3192 118) 125)⟩,⟨⟨Z391,Z4398,Z391,Z391⟩,⟨Z1360,(R Z6201 u74 74),Z1360,Z1360⟩,⟨(R u112 Z2274 112),Z7303,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3451⟩,⟨⟨Z648,Z4644,Z648,Z648⟩,⟨Z1570,(R (R Z6538 u34 34) u98 98),Z1570,Z1570⟩,⟨(R u112 Z2432 112),Z7549,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3672⟩,⟨⟨(R u50 Z896 50),Z4818,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1866 u98 98),Z6859,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R Z2838 u115 115),Z3982⟩⟩,⟨⟨⟨Z281,Z4234,Z281,Z281⟩,⟨Z1194,Z5432,Z1194,Z1194⟩,⟨Z2131,(R (R Z7133 u34 34) u98 98),Z2131,Z2131⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z474,Z4454,Z474,Z474⟩,⟨(R u32 Z1418 32),Z6314,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2318 u61 61),(R Z7336 u85 85),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3510⟩,⟨⟨Z669,Z4698,Z669,Z669⟩,⟨(R u96 Z1603 96),Z6614,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2473 112),Z7609,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3737⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4917,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u118 Z1953 118),Z6956,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2959,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z989,Z4922,Z989,Z989⟩,⟨(R u118 Z1970 118),(R (R (R Z6972 u34 34) u85 85) u98 98),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z2984⟩,⟨⟨Z289,Z4254,Z289,Z289⟩,⟨(R Z1200 u85 85),Z5606,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2140,Z7154,Z2140,Z2140⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z484 u9 9),Z4474,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u32 Z1426 32),(R (R Z6361 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u125 Z2331 125),(R (R Z7353 u34 34) u98 98),(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3522⟩,⟨⟨Z694,Z4718,Z694,Z694⟩,⟨(R u96 Z1608 96),Z6717,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7643 u34 34) u85 85) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,Z4959,Z1029,Z1029⟩,⟨Z2009,(R (R (R Z7043 u34 34) u74 74) u98 98),Z2009,Z2009⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4310,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1238 96),Z6065,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2213 u59 59),(R (R Z7216 u74 74) u89 89),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3339⟩,⟨⟨(R Z562 u67 67),Z4538,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1483,(R (R Z6411 u34 34) u98 98),Z1483,Z1483⟩,⟨(R u48 Z2362 48),(R (R Z7446 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3589⟩,⟨⟨Z747,Z4749,Z747,Z747⟩,⟨(R u96 Z1651 96),(R (R Z6753 u74 74) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7708 u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3858⟩⟩,⟨⟨⟨Z181,Z4150,Z181,Z181⟩,⟨Z1101,Z5089,Z1101,Z1101⟩,⟨(R u48 Z2035 48),Z7074,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩,⟨⟨Z353,Z4366,Z353,Z353⟩,⟨Z1317,Z6138,Z1317,Z1317⟩,⟨(R u48 Z2243 48),(R (R (R Z7249 u34 34) u74 74) u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3424⟩,⟨⟨Z621,Z4606,Z621,Z621⟩,⟨(R u32 Z1535 32),(R Z6478 u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2405 48),(R Z7518 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4775,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R (R Z6829 u34 34) u89 89) u98 98),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2797,Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4202,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1161,Z5222,Z1161,Z1161⟩,⟨(R u112 Z2073 112),(R (R (R Z7108 u34 34) u85 85) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z403,Z4418,Z403,Z403⟩,⟨(R Z1385 u59 59),(R (R Z6253 u34 34) u98 98),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u112 Z2285 112),Z7316,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3460⟩,⟨⟨Z654,Z4660,Z654,Z654⟩,⟨(R u32 Z1576 32),(R (R Z6557 u34 34) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2437 112),(R Z7580 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3684⟩,⟨⟨(R u50 Z903 50),Z4904,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6898,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R (R Z2866 u52 52) u54 54),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1010,Z4928,Z1010,Z1010⟩,⟨Z1983,(R Z6989 u89 89),Z1983,Z1983⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨Z295,Z4270,Z295,Z295⟩,⟨(R u32 Z1209 32),Z5955,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2183 u98 98),(R (R (R Z7178 u34 34) u74 74) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3320⟩,⟨⟨Z522,Z4488,Z522,Z522⟩,⟨(R u96 Z1445 96),Z6365,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u125 Z2338 125),(R (R Z7359 u34 34) u98 98),(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3533⟩,⟨⟨Z706,Z4733,Z706,Z706⟩,⟨(R u32 Z1634 32),Z6732,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7649 u34 34) u85 85) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3764⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,⟨(R u116 Z1035 116),Z4971,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2016,Z7055,Z2016,Z2016⟩,(R (R Z3077 u52 52) u59 59)⟩,⟨⟨Z330,Z4326,Z330,Z330⟩,⟨(R u96 Z1245 96),Z6111,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2219,(R Z7223 u74 74),Z2219,Z2219⟩,Z3375⟩,⟨⟨Z567,Z4554,Z567,Z567⟩,⟨(R u125 Z1508 125),Z6418,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u112 Z2376 112),Z7471,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3613⟩,⟨⟨Z762,Z4758,Z762,Z762⟩,⟨(R u96 Z1655 96),(R (R Z6769 u34 34) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u118 Z2774 118),(R (R Z7733 u34 34) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3862⟩⟩,⟨⟨⟨Z186,Z4162,Z186,Z186⟩,⟨(R u118 Z1134 118),Z5163,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2044 48),(R Z7084 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3179 u54 54) u61 61)⟩,⟨⟨Z379,Z4378,Z379,Z379⟩,⟨Z1348,Z6155,Z1348,Z1348⟩,⟨(R u48 Z2254 48),(R Z7262 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3433⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4622,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),(R Z6497 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2409 48),(R (R Z7527 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3660⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4779,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1843 u52 52),(R Z6836 u89 89),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2821,Z3884⟩⟩,⟨⟨⟨Z263,Z4214,Z263,Z263⟩,⟨Z1173,Z5236,Z1173,Z1173⟩,⟨Z2083,(R Z7119 u89 89),Z2083,Z2083⟩,(R u125 (R u123 Z3248 123) 125)⟩,⟨⟨(R u65 Z447 65),Z4434,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z6261,Z1403,Z1403⟩,⟨Z2295,Z7323,Z2295,Z2295⟩,Z3465⟩,⟨⟨Z659,Z4672,Z659,Z659⟩,⟨(R u32 Z1580 32),Z6570,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2460 48),(R (R Z7588 u34 34) u98 98),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3703⟩,⟨⟨(R Z932 u114 114),Z4908,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R Z1920 u117 117),(R (R (R Z6907 u34 34) u74 74) u98 98),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u116 Z2872 116),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1019 116),Z4933,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1993,(R (R Z6997 u34 34) u98 98),Z1993,Z1993⟩,(R Z2998 u114 114)⟩,⟨⟨Z299,Z4284,Z299,Z299⟩,⟨(R u32 Z1216 32),Z6029,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z7199 u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3324⟩,⟨⟨Z541,Z4502,Z541,Z541⟩,⟨(R u96 Z1452 96),Z6385,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2348,(R (R Z7413 u34 34) u98 98),Z2348,Z2348⟩,Z3553⟩,⟨⟨(R Z719 u74 74),Z4737,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1643 96),(R Z6737 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),(R (R (R Z7688 u34 34) u89 89) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3825⟩⟩,⟨⟨⟨Z160,Z4122,Z160,Z160⟩,⟨(R (R Z1064 u17 17) u53 53),Z5059,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2024,Z7060,Z2024,Z2024⟩,(R u123 (R u116 Z3087 116) 123)⟩,⟨⟨Z340,Z4340,Z340,Z340⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6122 u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2226,(R (R Z7234 u74 74) u85 85),Z2226,Z2226⟩,Z3392⟩,⟨⟨Z599,Z4570,Z599,Z599⟩,⟨(R u32 Z1521 32),Z6436,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2386 112),Z7497,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3617⟩,⟨⟨Z767,Z4763,Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6783 u34 34) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z7741 u34 34) u98 98),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3868⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4178,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u118 Z1141 118),Z5208,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2050 48),Z7092,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u125 (R u118 Z3189 118) 125)⟩,⟨⟨Z385,Z4392,Z385,Z385⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z6193 u34 34) u74 74) u98 98),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2261 48),Z7294,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3445⟩,⟨⟨Z645,Z4634,Z645,Z645⟩,⟨(R u96 Z1559 96),(R (R Z6533 u34 34) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),Z7535,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3668⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4800,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u116 Z1854 116),(R (R Z6844 u34 34) u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R (R Z2834 u115 115) u117 117),Z3976⟩⟩,⟨⟨⟨Z275,Z4226,Z275,Z275⟩,⟨Z1191,Z5266,Z1191,Z1191⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7128 u34 34) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R u123 Z3254 123)⟩,⟨⟨Z471,Z4444,Z471,Z471⟩,⟨(R Z1407 u89 89),(R (R Z6309 u34 34) u98 98),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2306,Z7329,Z2306,Z2306⟩,Z3505⟩,⟨⟨Z666,Z4686,Z666,Z666⟩,⟨(R u96 Z1600 96),Z6588,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2469 48),(R (R Z7594 u34 34) u98 98),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3719⟩,⟨⟨Z941,Z4913,Z941,Z941⟩,⟨(R (R Z1945 u34 34) u54 54),(R (R Z6936 u34 34) u98 98),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,(R u116 Z2885 116),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4074,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1024 116),Z4953,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2002,Z7005,Z2002,Z2002⟩,(R u123 Z3044 123)⟩,⟨⟨Z310,Z4294,Z310,Z310⟩,⟨(R u96 Z1229 96),Z6050,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2200,(R (R (R Z7205 u34 34) u74 74) u98 98),Z2200,Z2200⟩,Z3328⟩,⟨⟨Z550,Z4522,Z550,Z550⟩,⟨Z1463,(R Z6405 u89 89),Z1463,Z1463⟩,⟨(R u48 Z2352 48),(R (R (R Z7434 u34 34) u89 89) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3560⟩,⟨⟨Z724,Z4743,Z724,Z724⟩,⟨(R u96 Z1647 96),(R Z6748 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 Z2671 116),(R (R (R Z7694 u34 34) u89 89) u98 98),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3830⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4134,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1095,Z5068,Z1095,Z1095⟩,⟨Z2028,(R Z7070 u85 85),Z2028,Z2028⟩,(R u125 Z3135 125)⟩,⟨⟨(R Z347 u67 67),Z4350,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1309,(R (R Z6130 u34 34) u98 98),Z1309,Z1309⟩,⟨(R u123 Z2234 123),(R (R Z7241 u74 74) u89 89),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3397⟩,⟨⟨(R Z614 u74 74),Z4586,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),(R (R (R Z6455 u34 34) u85 85) u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2399,(R Z7509 u85 85),Z2399,Z2399⟩,Z3644⟩,⟨⟨Z774,Z4769,Z774,Z774⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6803,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7751 u34 34) u98 98),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4194,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1151,Z5214,Z1151,Z1151⟩,⟨(R u112 Z2065 112),Z7099,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u125 (R u118 Z3193 118) 125)⟩,⟨⟨Z392,Z4402,Z392,Z392⟩,⟨Z1362,(R Z6202 u74 74),Z1362,Z1362⟩,⟨(R u112 Z2275 112),Z7307,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3452⟩,⟨⟨Z650,Z4646,Z650,Z650⟩,⟨Z1572,(R (R Z6541 u34 34) u98 98),Z1572,Z1572⟩,⟨(R u112 Z2433 112),Z7561,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3675⟩,⟨⟨(R u50 Z898 50),Z4831,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1871,Z6887,Z1871,Z1871⟩,(R (R Z2839 u115 115) u117 117),Z3984⟩⟩,⟨⟨⟨Z282,Z4238,Z282,Z282⟩,⟨(R Z1195 u85 85),Z5436,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2133 u121 121),(R (R Z7134 u34 34) u98 98),(R Z2133 u121 121),(R Z2133 u121 121)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z475,Z4458,Z475,Z475⟩,⟨(R u32 Z1419 32),Z6315,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2319 u61 61),(R Z7340 u85 85),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3514⟩,⟨⟨Z670,Z4702,Z670,Z670⟩,⟨(R u96 Z1604 96),Z6616,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2474 112),Z7627,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3739⟩,⟨⟨Z967,Z4918,Z967,Z967⟩,⟨Z1954,(R Z6960 u89 89),Z1954,Z1954⟩,(R u50 Z2961 50),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z4923,Z990,Z990⟩,⟨(R Z1972 u98 98),(R (R (R Z6982 u34 34) u89 89) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2985⟩,⟨⟨Z290,Z4258,Z290,Z290⟩,⟨Z1201,Z5636,Z1201,Z1201⟩,⟨Z2146,Z7167,Z2146,Z2146⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z512,Z4478,Z512,Z512⟩,⟨(R u32 Z1432 32),(R (R Z6362 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u125 Z2333 125),(R (R Z7354 u34 34) u98 98),(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3524⟩,⟨⟨Z695,Z4722,Z695,Z695⟩,⟨Z1624,Z6718,Z1624,Z1624⟩,⟨(R u112 Z2479 112),(R (R (R Z7644 u34 34) u85 85) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1030 116),Z4960,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2010,(R Z7049 u74 74),Z2010,Z2010⟩,(R (R Z3073 u52 52) u59 59)⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4314,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1241 96),Z6066,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2214 u59 59),(R (R (R Z7217 u34 34) u74 74) u98 98),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3341⟩,⟨⟨(R Z563 u67 67),Z4542,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R Z1489 u61 61),(R (R Z6412 u34 34) u98 98),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u48 Z2363 48),(R (R Z7449 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3591⟩,⟨⟨Z748,Z4751,Z748,Z748⟩,⟨(R u96 Z1652 96),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z7709 u89 89),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3859⟩⟩,⟨⟨⟨Z182,Z4154,Z182,Z182⟩,⟨Z1103,Z5107,Z1103,Z1103⟩,⟨(R u48 Z2038 48),Z7078,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u125 (R Z3155 u117 117) 125)⟩,⟨⟨Z354,Z4370,Z354,Z354⟩,⟨Z1321,Z6140,Z1321,Z1321⟩,⟨(R u48 Z2247 48),(R (R (R Z7250 u34 34) u74 74) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3425⟩,⟨⟨Z622,Z4610,Z622,Z622⟩,⟨(R u96 Z1546 96),(R Z6480 u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2406 48),(R (R Z7522 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4776,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6830 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2807,Z3881⟩⟩,⟨⟨⟨Z247,Z4206,Z247,Z247⟩,⟨Z1164,Z5226,Z1164,Z1164⟩,⟨(R u112 Z2074 112),(R Z7114 u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z404,Z4422,Z404,Z404⟩,⟨Z1394,(R (R Z6254 u34 34) u98 98),Z1394,Z1394⟩,⟨(R u112 Z2286 112),Z7317,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3462⟩,⟨⟨Z656,Z4662,Z656,Z656⟩,⟨(R u32 Z1577 32),(R (R Z6558 u34 34) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2453,(R Z7581 u89 89),Z2453,Z2453⟩,Z3688⟩,⟨⟨(R Z904 u17 17),Z4905,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6903 u74 74),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R u118 (R u116 Z2867 116) 118),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u52 52),Z4929,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1989,(R (R Z6992 u34 34) u98 98),Z1989,Z1989⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z296,Z4274,Z296,Z296⟩,⟨(R u32 Z1210 32),(R Z5982 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z7184 u74 74),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,Z3321⟩,⟨⟨Z531,Z4490,Z531,Z531⟩,⟨(R u96 Z1446 96),Z6366,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u125 Z2340 125),Z7392,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3534⟩,⟨⟨Z707,Z4734,Z707,Z707⟩,⟨(R u32 Z1637 32),Z6733,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2483 112),(R Z7657 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3820⟩⟩,⟨⟨⟨Z157,Z4110,Z157,Z157⟩,⟨Z1036,Z4984,Z1036,Z1036⟩,⟨Z2021,(R Z7056 u85 85),Z2021,Z2021⟩,(R Z3078 u52 52)⟩,⟨⟨Z334,Z4330,Z334,Z334⟩,⟨(R u96 Z1247 96),Z6115,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u123 Z2223 123),(R Z7224 u74 74),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3384⟩,⟨⟨Z588,Z4558,Z588,Z588⟩,⟨(R (R Z1513 u85 85) u89 89),Z6422,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2377 112),(R Z7490 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3614⟩,⟨⟨Z763,Z4760,Z763,Z763⟩,⟨(R u96 Z1656 96),Z6770,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u118 Z2775 118),(R (R Z7734 u34 34) u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3863⟩⟩,⟨⟨⟨Z187,Z4166,Z187,Z187⟩,⟨(R u118 Z1137 118),Z5176,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2045 48),(R (R Z7085 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨Z380,Z4382,Z380,Z380⟩,⟨Z1351,Z6156,Z1351,Z1351⟩,⟨(R u48 Z2255 48),(R Z7269 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3434⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4626,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),(R Z6501 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2410 48),(R (R Z7528 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4782,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6839 u34 34) u98 98),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,Z2822,Z3885⟩⟩,⟨⟨⟨Z267,Z4218,Z267,Z267⟩,⟨Z1180,Z5240,Z1180,Z1180⟩,⟨Z2084,(R Z7120 u89 89),Z2084,Z2084⟩,(R u125 (R u123 Z3249 123) 125)⟩,⟨⟨(R u65 Z450 65),Z4438,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u123 Z1404 123),Z6265,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2300,Z7324,Z2300,Z2300⟩,Z3467⟩,⟨⟨Z660,Z4674,Z660,Z660⟩,⟨(R u32 Z1581 32),Z6572,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2464 48),(R (R Z7589 u34 34) u98 98),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3704⟩,⟨⟨(R Z933 u114 114),Z4910,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R Z1922 u117 117),(R Z6908 u74 74),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u118 (R u116 Z2878 116) 118),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4066,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1021,Z4934,Z1021,Z1021⟩,⟨Z1994,(R (R Z6998 u34 34) u98 98),Z1994,Z1994⟩,(R u123 Z3031 123)⟩,⟨⟨Z300,Z4286,Z300,Z300⟩,⟨(R u32 Z1218 32),Z6030,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7202 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3325⟩,⟨⟨Z544,Z4506,Z544,Z544⟩,⟨(R u96 Z1456 96),Z6389,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2349 48),Z7420,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3555⟩,⟨⟨(R Z720 u74 74),Z4738,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1644 96),(R (R Z6738 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2520 113),(R (R (R Z7689 u34 34) u89 89) u98 98),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3826⟩⟩,⟨⟨⟨Z161,Z4124,Z161,Z161⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5063,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2025,Z7064,Z2025,Z2025⟩,(R u116 Z3092 116)⟩,⟨⟨Z341,Z4342,Z341,Z341⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6124 u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u123 Z2231 123),(R (R Z7235 u74 74) u85 85),(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3393⟩,⟨⟨Z600,Z4574,Z600,Z600⟩,⟨(R u32 Z1522 32),(R (R Z6450 u85 85) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7502 u34 34) u85 85) u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3618⟩,⟨⟨Z771,Z4765,Z771,Z771⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6793,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7744 u34 34) u98 98),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3873⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4182,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1142 u85 85),Z5211,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2058 112),(R Z7096 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u125 Z3190 125)⟩,⟨⟨Z386,Z4394,Z386,Z386⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R Z6194 u34 34) u74 74) u98 98),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2269 112),(R Z7295 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3446⟩,⟨⟨Z646,Z4638,Z646,Z646⟩,⟨(R u96 Z1560 96),(R (R Z6534 u34 34) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),Z7536,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3670⟩,⟨⟨Z883,Z4806,Z883,Z883⟩,⟨(R u116 Z1863 116),(R (R Z6845 u34 34) u98 98),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2835 u115 115) u117 117),Z3978⟩⟩,⟨⟨⟨Z276,Z4228,Z276,Z276⟩,⟨Z1192,Z5293,Z1192,Z1192⟩,⟨Z2110,(R (R Z7129 u34 34) u98 98),Z2110,Z2110⟩,(R u123 Z3255 123)⟩,⟨⟨Z472,Z4446,Z472,Z472⟩,⟨Z1413,(R (R Z6310 u34 34) u98 98),Z1413,Z1413⟩,⟨Z2310,(R (R Z7332 u85 85) u89 89),Z2310,Z2310⟩,Z3506⟩,⟨⟨Z667,Z4690,Z667,Z667⟩,⟨(R u96 Z1601 96),Z6601,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2471 48),Z7601,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3733⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4915,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1948 u54 54),Z6937,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2946,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4078,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1025 116),Z4956,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2004,Z7006,Z2004,Z2004⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩,⟨⟨Z320,Z4298,Z320,Z320⟩,⟨(R u96 Z1232 96),(R Z6054 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2204,(R Z7206 u74 74),Z2204,Z2204⟩,Z3333⟩,⟨⟨Z557,Z4526,Z557,Z557⟩,⟨Z1466,(R Z6407 u89 89),Z1466,Z1466⟩,⟨(R u48 Z2359 48),(R Z7441 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3561⟩,⟨⟨Z735,Z4744,Z735,Z735⟩,⟨(R u96 Z1648 96),(R Z6750 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u116 Z2672 116),(R Z7697 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3831⟩⟩,⟨⟨⟨Z178,Z4138,Z178,Z178⟩,⟨Z1096,Z5069,Z1096,Z1096⟩,⟨Z2029,(R Z7071 u89 89),Z2029,Z2029⟩,(R u125 Z3141 125)⟩,⟨⟨(R Z348 u67 67),Z4354,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1312,Z6133,Z1312,Z1312⟩,⟨(R u123 Z2235 123),(R (R Z7244 u74 74) u89 89),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3412⟩,⟨⟨Z616,Z4590,Z616,Z616⟩,⟨(R u32 Z1532 32),(R Z6458 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R (R (R Z7512 u34 34) u89 89) u98 98),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3645⟩,⟨⟨Z775,Z4770,Z775,Z775⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6808 u34 34) u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2787,(R (R Z7763 u34 34) u98 98),Z2787,Z2787⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4196,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,Z5215,Z1154,Z1154⟩,⟨(R u112 Z2067 112),Z7103,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u125 Z3194 125)⟩,⟨⟨Z395,Z4406,Z395,Z395⟩,⟨Z1371,(R Z6205 u74 74),Z1371,Z1371⟩,⟨(R u112 Z2279 112),(R Z7308 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3454⟩,⟨⟨Z651,Z4650,Z651,Z651⟩,⟨(R u32 Z1573 32),(R (R Z6542 u34 34) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7568 u34 34) u85 85) u98 98),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3677⟩,⟨⟨(R u50 Z899 50),Z4861,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1873,(R Z6890 u89 89),Z1873,Z1873⟩,Z2840,Z3986⟩⟩,⟨⟨⟨Z283,Z4242,Z283,Z283⟩,⟨(R Z1196 u85 85),Z5441,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2134 u121 121),Z7141,(R Z2134 u121 121),(R Z2134 u121 121)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z478,Z4462,Z478,Z478⟩,⟨(R u32 Z1420 32),Z6317,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u125 Z2327 125),(R (R (R Z7343 u34 34) u89 89) u98 98),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3515⟩,⟨⟨Z671,Z4706,Z671,Z671⟩,⟨(R u96 Z1605 96),Z6617,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2475 112),(R (R (R (R Z7633 u34 34) u85 85) u89 89) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3756⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4919,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1959,(R (R Z6961 u34 34) u98 98),Z1959,Z1959⟩,Z2962,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z991,Z4924,Z991,Z991⟩,⟨Z1977,(R Z6983 u89 89),Z1977,Z1977⟩,Z2988⟩,⟨⟨Z292,Z4262,Z292,Z292⟩,⟨(R u32 Z1203 32),Z5800,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2165,(R Z7174 u74 74),Z2165,Z2165⟩,Z3317⟩,⟨⟨Z518,Z4482,Z518,Z518⟩,⟨(R u96 Z1440 96),(R (R Z6363 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u125 Z2335 125),(R (R Z7355 u34 34) u98 98),(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3525⟩,⟨⟨Z697,Z4724,Z697,Z697⟩,⟨(R u32 Z1627 32),(R Z6720 u89 89),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2480 112),(R (R (R Z7645 u34 34) u85 85) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1031 116),Z4961,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2013,(R Z7050 u74 74),Z2013,Z2013⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z328,Z4318,Z328,Z328⟩,⟨(R u96 Z1242 96),Z6085,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2217,(R Z7219 u74 74),Z2217,Z2217⟩,Z3351⟩,⟨⟨(R Z564 u67 67),Z4546,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1490 u61 61),Z6413,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R u48 Z2364 48),(R (R Z7450 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3595⟩,⟨⟨Z749,Z4752,Z749,Z749⟩,⟨(R u96 Z1653 96),(R Z6761 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7715 u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3860⟩⟩,⟨⟨⟨Z184,Z4158,Z184,Z184⟩,⟨(R Z1119 u54 54),Z5120,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2039 48),Z7082,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩,⟨⟨Z377,Z4372,Z377,Z377⟩,⟨Z1327,Z6153,Z1327,Z1327⟩,⟨(R u48 Z2248 48),(R (R (R Z7253 u34 34) u74 74) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3427⟩,⟨⟨Z628,Z4614,Z628,Z628⟩,⟨(R u96 Z1547 96),(R (R (R Z6493 u34 34) u89 89) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2407 48),(R (R Z7523 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4777,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6831 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R (R Z2810 u51 51) u53 53),Z3882⟩⟩,⟨⟨⟨Z261,Z4210,Z261,Z261⟩,⟨Z1167,Z5228,Z1167,Z1167⟩,⟨(R u112 Z2076 112),(R Z7115 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z405,Z4426,Z405,Z405⟩,⟨(R u123 Z1395 123),(R (R Z6255 u34 34) u98 98),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u112 Z2287 112),(R Z7321 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3463⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨(R u32 Z1578 32),(R (R Z6560 u34 34) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2456 48),(R Z7584 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3699⟩,⟨⟨Z920,Z4906,Z920,Z920⟩,⟨Z1899,(R Z6904 u74 74),Z1899,Z1899⟩,(R u118 Z2869 118),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4058,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1015 u52 52),Z4930,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1990,(R (R Z6993 u34 34) u98 98),Z1990,Z1990⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z297,Z4278,Z297,Z297⟩,⟨(R u32 Z1212 32),(R (R Z5990 u34 34) u98 98),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2185 u74 74),(R Z7185 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3322⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4494,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z6369,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u125 Z2341 125),(R (R Z7401 u34 34) u98 98),(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3540⟩,⟨⟨Z717,Z4735,Z717,Z717⟩,⟨(R u32 Z1639 32),Z6734,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2484 112),(R Z7663 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3823⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,⟨Z1044,Z5057,Z1044,Z1044⟩,⟨Z2022,(R (R Z7058 u34 34) u98 98),Z2022,Z2022⟩,(R u123 (R u116 Z3080 116) 123)⟩,⟨⟨Z335,Z4334,Z335,Z335⟩,⟨Z1250,Z6118,Z1250,Z1250⟩,⟨Z2224,(R (R (R Z7227 u74 74) u85 85) u89 89),Z2224,Z2224⟩,Z3385⟩,⟨⟨Z590,Z4562,Z590,Z590⟩,⟨Z1519,Z6433,Z1519,Z1519⟩,⟨(R u112 Z2378 112),(R (R Z7491 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3615⟩,⟨⟨Z764,Z4761,Z764,Z764⟩,⟨(R u96 Z1658 96),Z6771,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2776 118),(R (R Z7737 u34 34) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3864⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4170,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u118 Z1139 118),Z5194,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2047 48),Z7087,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨Z382,Z4386,Z382,Z382⟩,⟨(R (R Z1354 u74 74) u89 89),Z6159,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u48 Z2259 48),(R Z7275 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3437⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4630,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),(R Z6517 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2411 48),Z7531,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4784,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1850 116),(R (R Z6840 u34 34) u98 98),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2823,Z3886⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4222,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1181,Z5259,Z1181,Z1181⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7124 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R u125 (R u123 Z3250 123) 125)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4440,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u123 Z1405 123),Z6293,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2302,Z7325,Z2302,Z2302⟩,Z3495⟩,⟨⟨Z663,Z4678,Z663,Z663⟩,⟨(R u32 Z1582 32),Z6574,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2465 48),(R (R Z7590 u34 34) u98 98),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3706⟩,⟨⟨(R Z934 u114 114),Z4911,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R Z1923 u117 117),(R Z6914 u74 74),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u118 (R u116 Z2879 116) 118),Z4010⟩⟩⟩,⟨⟨⟨⟨Z35,Z4068,Z35,Z35⟩,⟨(R u116 Z1022 116),Z4935,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1996,Z7001,Z1996,Z1996⟩,(R u123 Z3032 123)⟩,⟨⟨Z308,Z4288,Z308,Z308⟩,⟨(R u32 Z1219 32),(R Z6033 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2189,(R (R Z7203 u74 74) u85 85),Z2189,Z2189⟩,Z3326⟩,⟨⟨Z545,Z4514,Z545,Z545⟩,⟨(R u96 Z1457 96),(R Z6402 u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2350 48),(R (R Z7423 u85 85) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3557⟩,⟨⟨Z721,Z4740,Z721,Z721⟩,⟨(R u96 Z1645 96),Z6744,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R Z7690 u34 34) u89 89) u98 98),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩,Z3828⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4126,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5065,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2026,Z7068,Z2026,Z2026⟩,(R u116 Z3093 116)⟩,⟨⟨Z342,Z4344,Z342,Z342⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6127 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u123 Z2232 123),(R (R (R (R Z7238 u34 34) u74 74) u89 89) u98 98),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3394⟩,⟨⟨Z601,Z4578,Z601,Z601⟩,⟨(R u32 Z1523 32),(R (R (R Z6453 u34 34) u85 85) u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2389 112),(R Z7503 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3619⟩,⟨⟨Z772,Z4767,Z772,Z772⟩,⟨Z1765,(R Z6795 u89 89),Z1765,Z1765⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7745 u34 34) u98 98),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3874⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4186,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1148,Z5212,Z1148,Z1148⟩,⟨(R u112 Z2061 112),(R (R Z7097 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u125 Z3191 125)⟩,⟨⟨Z389,Z4396,Z389,Z389⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z6198 u74 74),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7297 u34 34) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3447⟩,⟨⟨Z647,Z4642,Z647,Z647⟩,⟨(R u96 Z1561 96),(R (R Z6536 u34 34) u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2431 112),Z7542,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3671⟩,⟨⟨Z894,Z4810,Z894,Z894⟩,⟨(R u116 Z1864 116),Z6852,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R (R Z2836 u115 115) u117 117),Z3980⟩⟩,⟨⟨⟨Z277,Z4230,Z277,Z277⟩,⟨Z1193,Z5416,Z1193,Z1193⟩,⟨(R Z2130 u121 121),(R (R Z7130 u34 34) u98 98),(R Z2130 u121 121),(R Z2130 u121 121)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z473,Z4450,Z473,Z473⟩,⟨(R u32 Z1414 32),Z6313,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2313,(R (R (R Z7333 u34 34) u85 85) u98 98),Z2313,Z2313⟩,Z3509⟩,⟨⟨Z668,Z4694,Z668,Z668⟩,⟨(R u96 Z1602 96),Z6613,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2472 112),Z7608,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3735⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4916,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z6949 u34 34) u98 98),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z2958,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4080,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1027,Z4957,Z1027,Z1027⟩,⟨Z2006,Z7012,Z2006,Z2006⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4302,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1235 96),(R (R Z6061 u34 34) u98 98),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2207,(R Z7208 u74 74),Z2207,Z2207⟩,Z3335⟩,⟨⟨(R Z559 u67 67),Z4530,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1471,(R (R Z6409 u34 34) u98 98),Z1471,Z1471⟩,⟨(R u48 Z2360 48),(R (R Z7444 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3566⟩,⟨⟨Z745,Z4745,Z745,Z745⟩,⟨(R u96 Z1649 96),(R Z6751 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 Z2673 116),(R Z7701 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3832⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,⟨Z1098,Z5070,Z1098,Z1098⟩,⟨Z2030,(R (R Z7072 u34 34) u98 98),Z2030,Z2030⟩,(R u125 Z3147 125)⟩,⟨⟨(R Z349 u67 67),Z4358,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1315,Z6134,Z1315,Z1315⟩,⟨Z2237,(R (R Z7245 u74 74) u89 89),Z2237,Z2237⟩,Z3413⟩,⟨⟨(R Z617 u74 74),Z4594,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),(R Z6462 u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),(R Z7513 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3647⟩,⟨⟨Z777,Z4771,Z777,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6818 u85 85) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2795,Z7773,Z2795,Z2795⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4198,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1159,Z5216,Z1159,Z1159⟩,⟨(R u112 Z2070 112),Z7104,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u118 Z3201 118)⟩,⟨⟨Z398,Z4410,Z398,Z398⟩,⟨Z1374,Z6237,Z1374,Z1374⟩,⟨(R u112 Z2280 112),(R Z7309 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3455⟩,⟨⟨Z652,Z4654,Z652,Z652⟩,⟨(R u32 Z1574 32),(R (R Z6554 u34 34) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2435 112),(R Z7569 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3680⟩,⟨⟨(R u50 Z901 50),Z4876,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6892,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R (R Z2862 u52 52) u54 54),Z3990⟩⟩,⟨⟨⟨Z287,Z4246,Z287,Z287⟩,⟨(R Z1197 u85 85),Z5492,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2135 u121 121),Z7145,(R Z2135 u121 121),(R Z2135 u121 121)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z479,Z4466,Z479,Z479⟩,⟨(R u32 Z1424 32),Z6338,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2328,(R Z7349 u89 89),Z2328,Z2328⟩,Z3519⟩,⟨⟨Z676,Z4710,Z676,Z676⟩,⟨(R u96 Z1606 96),Z6641,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2476 112),(R (R Z7634 u85 85) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3758⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4920,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u118 Z1960 118),Z6968,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u50 Z2964 50),Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26195 ok26195)
