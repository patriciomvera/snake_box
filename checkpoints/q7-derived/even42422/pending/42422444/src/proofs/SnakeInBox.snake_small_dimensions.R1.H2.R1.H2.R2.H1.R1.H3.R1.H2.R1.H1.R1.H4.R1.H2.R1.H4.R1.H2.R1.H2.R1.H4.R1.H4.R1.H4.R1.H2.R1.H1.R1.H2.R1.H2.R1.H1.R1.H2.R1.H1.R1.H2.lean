import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s11478 : Store4 := (node (node (node (node (node (lf 90117) (lf 1515681) (lf 3162411) (lf 108862791794726)) (node (lf 113811198828687) (lf 14027432137) (lf 9297870665461944008728) (lf 113811198828687)) (node (lf 52231030431759) (lf 14832853205) (lf 9372062984415078187066) (lf 52231030431759)) (node (lf 1482805) (lf 7986667575) (lf 141300532609094) (lf 1482805))) (node (node (lf 10000343173) (lf 116561655931012) (lf 3178821) (lf 999474)) (node (lf 46731190542357) (lf 102762974726248130400518164) (lf 9297969747952281223198) (lf 46731190542357)) (node (lf 1315075283132653572) (lf 1827037) (lf 9298276025712291807322) (lf 1315075283132653572)) (node (lf 30239992635415) (lf 1702428837122097210) (lf 115457848393736) (lf 30239992635415))) (node (node (lf 110512261111941) (lf 972891882211819716) (lf 3375457) (lf 852042)) (node (lf 47832447000599) (lf 135804250415303) (lf 9371864816135868874792) (lf 47832447000599)) (node (lf 101166412513416) (lf 581671) (lf 141296774627342) (lf 101166412513416)) (node (lf 16711622839) (lf 3227907) (lf 135249460641806) (lf 16711622839))) (node (node (lf 24740957921293) (lf 990906280989720716) (lf 3187075) (lf 135256305746036)) (node (lf 84628054252200188107210772) (lf 16711885015) (lf 9372026952319524274228) (lf 84628054252200188107210772)) (node (lf 11879702695) (lf 139654084542638) (lf 2105448) (lf 11879702695)) (node (lf 4228341791) (lf 3277079) (lf 10067214358) (lf 4228341791)))) (node (node (node (lf 1204363) (lf 2105505) (lf 3326251) (lf 11140956198)) (node (lf 927837191354310794) (lf 185823505580115) (lf 9371864807339775852568) (lf 927837191354310794)) (node (lf 999903581619609750) (lf 16980353229) (lf 9371864833728054919240) (lf 999903581619609750)) (node (lf 64324987412517) (lf 1144050661371592886) (lf 141301337915474) (lf 64324987412517))) (node (node (lf 13221666949) (lf 5302181895) (lf 3162443) (lf 13154189380)) (node (lf 99516339626131) (lf 117112149942421) (lf 9297996769550045495326) (lf 99516339626131)) (node (lf 3154436103) (lf 2105565) (lf 9372081028500401651824) (lf 3154436103)) (node (lf 135802505322663) (lf 114852675792889672658419772) (lf 9395535884) (lf 135802505322663))) (node (node (lf 900803498022609028) (lf 1486230763086635018) (lf 3514795) (lf 999498)) (node (lf 118209782161559) (lf 135804116164759) (lf 9371765739143089799212) (lf 118209782161559)) (node (lf 163831125213194) (lf 7047028777) (lf 141297310908438) (lf 163831125213194)) (node (lf 8254906427) (lf 3318163) (lf 107762072190996) (lf 8254906427))) (node (node (lf 112710479093899) (lf 14027448519) (lf 3342715) (lf 112710479093899)) (node (lf 119307280507029) (lf 14564270233) (lf 9371900852629469298742) (lf 119307280507029)) (node (lf 3288703017) (lf 68727597867093) (lf 2105452) (lf 3288703017)) (node (lf 12819292319) (lf 3375389) (lf 409636) (lf 12819292319)))) (node (node (node (lf 1409359877) (lf 1459212463857270853) (lf 3309875) (lf 13153894450)) (node (lf 79724190736521) (lf 117661972979858) (lf 9297870667660967264284) (lf 79724190736521)) (node (lf 270367) (lf 14967070935) (lf 9372026965513663807564) (lf 270367)) (node (lf 103366442524820) (lf 113643749955257345633878072) (lf 76974940848136) (lf 103366442524820))) (node (node (lf 2617434119) (lf 14362935495) (lf 3342667) (lf 13288161350)) (node (lf 99516071190661) (lf 134705007206549) (lf 9298239963929923944478) (lf 99516071190661)) (node (lf 12215238823) (lf 2105553) (lf 141296371826696) (lf 12215238823)) (node (lf 1107989974287310998) (lf 1056895) (lf 135249326424076) (lf 1107989974287310998))) (node (node (lf 5033271307) (lf 44535388921925) (lf 3285391) (lf 135254024044626)) (node (lf 819742003801809042) (lf 9076798002144061571222) (lf 9298077842039919706156) (lf 819742003801809042)) (node (lf 3020201997) (lf 68727060930637) (lf 141297311350806) (lf 3020201997)) (node (lf 12752224443) (lf 3449251) (lf 9932996628) (lf 12752224443))) (node (node (lf 7527046280383705464964) (lf 13893165199) (lf 3408255) (lf 7527046280383705464964)) (node (lf 1286173) (lf 122060556427474) (lf 8043681238323460374586) (lf 1286173)) (node (lf 7583703081) (lf 138555110105300) (lf 2105466) (lf 7583703081)) (node (lf 1564849) (lf 3408159) (lf 14093533220) (lf 1564849)))) (node (node (node (lf 2483200005) (lf 117111747322053) (lf 3408193) (lf 852018)) (node (lf 14161207443) (lf 48933972369477) (lf 9371864809538799108124) (lf 14161207443)) (node (lf 1319071) (lf 14967038111) (lf 9372026971011221946454) (lf 1319071)) (node (lf 134153036538004) (lf 69827377979483) (lf 9127100424) (lf 134153036538004))) (node (node (lf 22541666230281) (lf 119310502125765) (lf 3293523) (lf 134153707094086)) (node (lf 7822230218758660702340) (lf 48934106587207) (lf 9371765736944066543656) (lf 7822230218758660702340)) (node (lf 57727112224777) (lf 860231) (lf 1157533965281181708) (lf 57727112224777)) (node (lf 8120639529) (lf 2105593) (lf 9530064910) (lf 8120639529))) (node (node (lf 9597722763) (lf 59928551710733) (lf 3375481) (lf 16509747304)) (node (lf 963870386419851410) (lf 8120901705) (lf 9372026949020989390894) (lf 963870386419851410)) (node (lf 103365905588364) (lf 1639371844329504812) (lf 2105394) (lf 103365905588364)) (node (lf 8389107771) (lf 3211529) (lf 108861718052886) (lf 8389107771))) (node (node (lf 25840603766799) (lf 7583965201) (lf 9297933711458680799248) (lf 25840603766799)) (node (lf 121506572181645) (lf 6241869853) (lf 9150566947541339553850) (lf 121506572181645)) (node (lf 1378133375436881971) (lf 2023543) (lf 141298385125414) (lf 1378133375436881971)) (node (lf 1548465) (lf 3227941) (lf 16509747236) (lf 1548465))))) (node (node (node (node (lf 141837671120900) (lf 2105529) (lf 3244331) (lf 11140677670)) (node (lf 783713206245908618) (lf 1728595) (lf 7527046284777389129752) (lf 783713206245908618)) (node (lf 10551960982613844549654) (lf 14832853197) (lf 9372080998813587701818) (lf 10551960982613844549654)) (node (lf 31339638579237) (lf 140204444672183) (lf 1157559257941311558) (lf 31339638579237))) (node (node (lf 13221568645) (lf 116561924366468) (lf 3227973) (lf 108864805060676)) (node (lf 46732801155093) (lf 119311307530437) (lf 9297978755151535980574) (lf 46732801155093)) (node (lf 1315079681179164676) (lf 1827033) (lf 9372063002007264231514) (lf 1315079681179164676)) (node (lf 65424633258007) (lf 1702429936633724986) (lf 9127657480) (lf 65424633258007))) (node (node (lf 92919001391241) (lf 972891882211819656) (lf 3408225) (lf 884810)) (node (lf 10256777044238889312262) (lf 122609976631495) (lf 9298140890235679752232) (lf 10256777044238889312262)) (node (lf 828759099802173576) (lf 8121098345) (lf 1157559254585868308) (lf 828759099802173576)) (node (lf 12416622745) (lf 3252619) (lf 9932406804) (lf 12416622745))) (node (node (lf 95117487743115) (lf 1695823) (lf 3219847) (lf 16375562356)) (node (lf 84628054252200188107210760) (lf 14564384921) (lf 8043618185729653817398) (lf 84628054252200188107210760)) (node (lf 11745419407) (lf 13577380161131920359472) (lf 884769) (lf 11745419407)) (node (lf 4228309023) (lf 3408153) (lf 135249997512726) (lf 4228309023)))) (node (node (node (lf 9799024772) (lf 9445588753034933305504) (lf 3162419) (lf 134151559610406)) (node (lf 82209907429036952849072140) (lf 185823505596499) (lf 9372026936926361485336) (lf 82209907429036952849072140)) (node (lf 999903581619609742) (lf 14832738461) (lf 9372026963314640552008) (lf 999903581619609742)) (node (lf 64324987412501) (lf 139654554370230) (lf 17247862888) (lf 64324987412501))) (node (node (lf 1006706695) (lf 5839052807) (lf 3244363) (lf 13154222148)) (node (lf 117108525670547) (lf 134704470319253) (lf 9298113863140357341214) (lf 117108525670547)) (node (lf 100617059377319) (lf 1810593) (lf 1319041) (lf 100617059377319)) (node (lf 135801968320663) (lf 140754468700348) (lf 9395650572) (lf 135801968320663))) (node (node (lf 900812294115631236) (lf 1486237360156401674) (lf 3178861) (lf 14093713490)) (node (lf 100615985488019) (lf 135804653068487) (lf 7527109346167288709164) (lf 100615985488019)) (node (lf 163831125229578) (lf 66528037642313) (lf 1157532866440626198) (lf 163831125229578)) (node (lf 8254873651) (lf 3326211) (lf 108861583835156) (lf 8254873651))) (node (node (lf 112711552835723) (lf 114912858267791) (lf 3391869) (lf 112711552835723)) (node (lf 7969822190145161576596) (lf 1794139) (lf 9372026953419035902006) (lf 7969822190145161576596)) (node (lf 3288702993) (lf 68727597867061) (lf 17248977012) (lf 3288702993)) (node (lf 12819226783) (lf 3391773) (lf 13153894436) (lf 12819226783)))) (node (node (node (lf 2483101701) (lf 1459208065542299652) (lf 3326259) (lf 13288128562)) (node (lf 7674638256168252833928) (lf 119860996235410) (lf 7527046286976412385308) (lf 7674638256168252833928)) (node (lf 270365) (lf 14967070927) (lf 9372062994310682837068) (lf 270365)) (node (lf 134153036562613) (lf 1153058410315284696) (lf 78074452492296) (lf 134153036562613))) (node (node (lf 4764917767) (lf 14362984647) (lf 3162451) (lf 115462009143366)) (node (lf 117110136316053) (lf 134704470204565) (lf 9372026940224896368670) (lf 117110136316053)) (node (lf 1384489) (lf 1712289) (lf 10805673996) (lf 1384489)) (node (lf 3825655833) (lf 1056881) (lf 82472901722126) (lf 3825655833))) (node (node (lf 122891) (lf 51132458688581) (lf 3457393) (lf 14093860946)) (node (lf 963857191877664914) (lf 9076770979996205891734) (lf 9371864818334892130348) (lf 963857191877664914)) (node (lf 7315234853) (lf 68727060930605) (lf 141297311383574) (lf 7315234853)) (node (lf 1540283) (lf 3482023) (lf 135249863294996) (lf 1540283))) (node (node (lf 7527046286980976582794) (lf 999913480378695822) (lf 9297870661063897497616) (lf 7527046286980976582794)) (node (lf 10478164998020239958036) (lf 14899970267) (lf 9371864826031473524794) (lf 10478164998020239958036)) (node (lf 7583703057) (lf 138555110105268) (lf 141300532297764) (lf 7583703057)) (node (lf 1564833) (lf 3473695) (lf 852004) (lf 1564833)))) (node (node (node (lf 4630683653) (lf 116561924391109) (lf 3440961) (lf 884786)) (node (lf 115458788458643) (lf 64327135158341) (lf 9372026939125384740892) (lf 115458788458643)) (node (lf 1319069) (lf 17114587343) (lf 9150666044325327929434) (lf 1319069)) (node (lf 1098981675520925844) (lf 69827377979451) (lf 91268592222216) (lf 1098981675520925844))) (node (node (lf 40133852274697) (lf 110514274869385) (lf 3342675) (lf 135253218738246)) (node (lf 7822230220957683957892) (lf 47834326425623) (lf 8043618178033072422952) (lf 7822230220957683957892)) (node (lf 57727649128457) (lf 860199) (lf 141296640294924) (lf 57727649128457)) (node (lf 8120639513) (lf 2105585) (lf 115458251046926) (lf 8120639513))) (node (node (lf 9530605707) (lf 121509793800333) (lf 3408249) (lf 999528)) (node (lf 1253401) (lf 8120901657) (lf 9371765743541136310324) (lf 1253401)) (node (lf 103365905588364) (lf 1639378441399271468) (lf 1318986) (lf 103365905588364)) (node (lf 8389107757) (lf 3408145) (lf 10066935830) (lf 8389107757))) (node (node (lf 43432789811215) (lf 14027448525) (lf 9371765723749927010320) (lf 43432789811215)) (node (lf 990895282853224596) (lf 6241820749) (lf 9298239979323086733370) (lf 990895282853224596)) (node (lf 168228903354419) (lf 66528440148023) (lf 17247862834) (lf 168228903354419)) (node (lf 1548449) (lf 3260709) (lf 999460) (lf 1548449))))) (node (node (node (node (lf 1138821) (lf 1450145) (lf 3260715) (lf 115459861659686)) (node (lf 927828394321764490) (lf 50033618231379) (lf 9371765728147973521432) (lf 927828394321764490)) (node (lf 10551960982613844549646) (lf 16980353243) (lf 8855355999663247949896) (lf 10551960982613844549646)) (node (lf 33538661834789) (lf 139654621749462) (lf 1157560357452955718) (lf 33538661834789))) (node (node (lf 10000375941) (lf 5839069255) (lf 3293509) (lf 13153943620)) (node (lf 99516071190675) (lf 121510330785989) (lf 9371765731446508404766) (lf 99516071190675)) (node (lf 1315079681447600132) (lf 2105567) (lf 9298276037806919712880) (lf 1315079681447600132)) (node (lf 93696104730989123407757334) (lf 2072701) (lf 135249057988616) (lf 93696104730989123407757334))) (node (node (lf 110512261177481) (lf 972891882211803272) (lf 3473761) (lf 16375513162)) (node (lf 100615582834835) (lf 135804116164807) (lf 9371927866530652176424) (lf 100615582834835)) (node (lf 101166882300040) (lf 7584161865) (lf 141297310793750) (lf 101166882300040)) (node (lf 16711622837) (lf 3260675) (lf 91269397528596) (lf 16711622837))) (node (node (lf 112709673787531) (lf 52232104534087) (lf 3244411) (lf 16509780086)) (node (lf 84628054252200188107194376) (lf 14564368585) (lf 9371846809433940754486) (lf 84628054252200188107194376)) (node (lf 855780697969049742) (lf 140753663295664) (lf 1319020) (lf 855780697969049742)) (node (lf 8523341879) (lf 3424537) (lf 10067329046) (lf 8523341879)))) (node (node (node (lf 1089541) (lf 1613893) (lf 3227955) (lf 135251071254566)) (node (lf 82209907429036952849072136) (lf 119861130461395) (lf 6862900449926877265948) (lf 82209907429036952849072136)) (node (lf 8191210140627843072142) (lf 6376087583) (lf 9371900864724097204300) (lf 8191210140627843072142)) (node (lf 64324987297813) (lf 66528440393833) (lf 141303619682412) (lf 64324987297813))) (node (node (lf 1543577607) (lf 117661570236615) (lf 3260747) (lf 135253084520516)) (node (lf 99516339658901) (lf 119311307415701) (lf 8855419026968287068190) (lf 99516339658901)) (node (lf 11678318759) (lf 2105561) (lf 17247862817) (lf 11678318759)) (node (lf 855785096552431766) (lf 14093889002893308837950) (lf 9396092940) (lf 855785096552431766))) (node (node (lf 900812294652502148) (lf 1486237360290619402) (lf 3244397) (lf 14093746258)) (node (lf 118208171532435) (lf 135804116066455) (lf 7527172396562072010796) (lf 118208171532435)) (node (lf 1417261) (lf 66528037642281) (lf 1157533965952270358) (lf 1417261)) (node (lf 12752224443) (lf 3350935) (lf 9932718100) (lf 12752224443))) (node (node (lf 112711552868493) (lf 14966972615) (lf 3416479) (lf 112711552868493)) (node (lf 7969822190145161576584) (lf 52232909905995) (lf 9372062982216054931510) (lf 7969822190145161576584)) (node (lf 7583703085) (lf 68727329169461) (lf 17248993398) (lf 7583703085)) (node (lf 96718788214909369626001440) (lf 3490077) (lf 13288128548) (lf 96718788214909369626001440)))) (node (node (node (lf 4630585349) (lf 1459212463588810756) (lf 3359031) (lf 606258)) (node (lf 10134659219) (lf 119861130453138) (lf 9371756723147742019612) (lf 10134659219)) (node (lf 270361) (lf 17114587355) (lf 9372081008709192351820) (lf 270361)) (node (lf 1098981675520925844) (lf 1153058410315055288) (lf 81372987424776) (lf 1098981675520925844))) (node (node (lf 1122313) (lf 1646665) (lf 3227987) (lf 13288407110)) (node (lf 117110136348821) (lf 9003002018649834406036) (lf 9298275992726942973982) (lf 117110136348821)) (node (lf 22542605918217) (lf 9445732885817342951584) (lf 88520081571852) (lf 22542605918217)) (node (lf 8120639543) (lf 2105599) (lf 9529753614) (lf 8120639543))) (node (node (lf 5033287691) (lf 59928551710789) (lf 3482023) (lf 884840)) (node (lf 963870386017198226) (lf 9076798001593970114710) (lf 9372026947921477763116) (lf 963870386017198226)) (node (lf 7315234829) (lf 62129722466349) (lf 1157560354231730198) (lf 7315234829)) (node (lf 1556667) (lf 3514795) (lf 10066624534) (lf 1556667))) (node (node (lf 7527046286980976582788) (lf 5436465169) (lf 6862963493724590800912) (lf 7527046286980976582788)) (node (lf 10478164998020239958028) (lf 14765744338) (lf 8043744288718243676218) (lf 10478164998020239958028)) (node (lf 11879702697) (lf 138554908508340) (lf 17247862820) (lf 11879702697)) (node (lf 2105535) (lf 3178789) (lf 884772) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 954875284611965060) (lf 3473729) (lf 16375513138)) (node (lf 1220629) (lf 46734814781461) (lf 6862963501421172195358) (lf 1220629)) (node (lf 1319065) (lf 14966972575) (lf 9298239996915272777818) (lf 1319065)) (node (lf 1499191) (lf 68727731871803) (lf 9127215112) (lf 1499191))) (node (node (lf 40134926082057) (lf 114912455614601) (lf 3391829) (lf 13288554566)) (node (lf 1237015) (lf 65426781003799) (lf 9297996775047603634216) (lf 1237015)) (node (lf 828759099802173576) (lf 974919) (lf 1157507577135939598) (lf 828759099802173576)) (node (lf 12416639145) (lf 3162371) (lf 9530310670) (lf 12416639145))) (node (node (lf 1155085) (lf 120960239378628) (lf 3424633) (lf 16509747308)) (node (lf 13745439023113) (lf 14564384981) (lf 9150422829054728552500) (lf 13745439023113)) (node (lf 1433647) (lf 2089167) (lf 2105418) (lf 1433647)) (node (lf 8389107741) (lf 3440913) (lf 115458787917846) (lf 8389107741))) (node (node (lf 43433863553039) (lf 14027448521) (lf 9371864802941729341456) (lf 43433863553039)) (node (lf 990895282853224588) (lf 8389369941) (lf 9372026955618059157562) (lf 990895282853224588)) (node (lf 168229171789875) (lf 8523800663) (lf 1157533969039278148) (lf 168229171789875)) (node (lf 2105533) (lf 3309861) (lf 11140481062) (lf 2105533))))) (node (node (node (node (lf 1204357) (lf 2105521) (lf 3309867) (lf 11140923430)) (node (lf 927837191354318991) (lf 185823237144659) (lf 8043618169236979400728) (lf 927837191354318991)) (node (lf 999887088878010510) (lf 14832804045) (lf 9298077857433082495048) (lf 999887088878010510)) (node (lf 29140480991253) (lf 139654621749430) (lf 141300532723782) (lf 29140480991253))) (node (node (lf 13221601413) (lf 4899528711) (lf 3342661) (lf 115461874925636)) (node (lf 117108257235091) (lf 134704470319301) (lf 8855274911780210950174) (lf 117108257235091)) (node (lf 1368103) (lf 1826977) (lf 9372063014101892137072) (lf 1368103)) (node (lf 135802102669479) (lf 68727732084845) (lf 9127804936) (lf 135802102669479))) (node (node (lf 110512261243017) (lf 1486237360290627659) (lf 3490145) (lf 16509747274)) (node (lf 118207768879251) (lf 118211661586583) (lf 9372026945722454507560) (lf 118207768879251)) (node (lf 163830319906826) (lf 8121032777) (lf 1157516373765963798) (lf 163830319906826)) (node (lf 12416524441) (lf 3293443) (lf 9932521492) (lf 12416524441))) (node (node (lf 95118293049483) (lf 43435743043599) (lf 3277179) (lf 95118293049483)) (node (lf 84122774184073) (lf 16711885001) (lf 9371864823832450269238) (lf 84122774184073)) (node (lf 3288719377) (lf 2007157) (lf 1056876) (lf 3288719377)) (node (lf 12819325111) (lf 3490073) (lf 11140382756) (lf 12819325111)))) (node (node (node (lf 872488965) (lf 46734143692805) (lf 3277107) (lf 11141070886)) (node (lf 82209907429036952849055752) (lf 981902380739747986) (lf 8043492070646436053020) (lf 82209907429036952849055752)) (node (lf 1318945) (lf 6376054815) (lf 9371927886321861476428) (lf 1318945)) (node (lf 134702859460757) (lf 113643749955258445950812216) (lf 141303753916524) (lf 134702859460757))) (node (node (lf 1543626759) (lf 13826064583) (lf 3293515) (lf 13154336836)) (node (lf 117108525703317) (lf 121510330671253) (lf 9298140884738121613342) (lf 117108525703317)) (node (lf 12215189671) (lf 1777825) (lf 1157507576733286408) (lf 12215189671)) (node (lf 1107989974287311014) (lf 2105473) (lf 9396125708) (lf 1107989974287311014))) (node (node (lf 106507) (lf 1679437) (lf 3309933) (lf 134154512400466)) (node (lf 118209782210711) (lf 8191327264458147414166) (lf 8043699245025388494892) (lf 118209782210711)) (node (lf 3288703013) (lf 66527500509225) (lf 141297311105046) (lf 3288703013)) (node (lf 12752224443) (lf 3416479) (lf 9932963860) (lf 12752224443))) (node (node (lf 112711552966797) (lf 122609439662223) (lf 3383707) (lf 112711552966797)) (node (lf 7969822190145161560200) (lf 67626072694859) (lf 9372080996614564446262) (lf 7969822190145161560200)) (node (lf 3288670225) (lf 136905641074869) (lf 1319034) (lf 3288670225)) (node (lf 1564861) (lf 3359007) (lf 606244) (lf 1564861)))) (node (node (node (lf 2483134469) (lf 1459212463857246212) (lf 3350935) (lf 14093533234)) (node (lf 14161191059) (lf 1744981) (lf 9371765730346996776988) (lf 14161191059)) (node (lf 270353) (lf 14967038159) (lf 9372026969911710318676) (lf 270353)) (node (lf 134152768102548) (lf 1153058410180837560) (lf 82472499068936) (lf 134152768102548))) (node (node (lf 13745036271623) (lf 114912455614661) (lf 3277139) (lf 13288439878)) (node (lf 7822122132367603810436) (lf 1761367) (lf 9372080983420424912926) (lf 7822122132367603810436)) (node (lf 57727112241161) (lf 974953) (lf 141296639705100) (lf 57727112241161)) (node (lf 8120639541) (lf 2105597) (lf 9529868302) (lf 8120639541))) (node (node (lf 614411) (lf 42336231399437) (lf 3252619) (lf 16375513192)) (node (lf 963870386419859607) (lf 8120901717) (lf 9372080991117006307372) (lf 963870386419859607)) (node (lf 12617908397) (lf 68726792233005) (lf 1318948) (lf 12617908397)) (node (lf 4094124061) (lf 3383707) (lf 10066739222) (lf 4094124061))) (node (node (lf 1171471) (lf 5436416017) (lf 8043555114444149587984) (lf 1171471)) (node (lf 85837127663781805736230924) (lf 14899962066) (lf 8855419042361449857082) (lf 85837127663781805736230924)) (node (lf 11879653521) (lf 1135043461982617780) (lf 1157533967026012198) (lf 11879653521)) (node (lf 1548473) (lf 3195173) (lf 16375513124) (lf 1548473)))) (node (node (node (lf 9463472261) (lf 112163609419908) (lf 3506497) (lf 16509747250)) (node (lf 29139004497941) (lf 102762974726248130400632852) (lf 8043555122140730982430) (lf 29139004497941)) (node (lf 1319057) (lf 106390194915959185433296928) (lf 9372026973210245202010) (lf 1319057)) (node (lf 34638307680279) (lf 69827243499579) (lf 9127411720) (lf 34638307680279))) (node (node (lf 79791760605869319544422404) (lf 119310502125705) (lf 3318163) (lf 14093533258)) (node (lf 30238650343447) (lf 119311441748167) (lf 9371783751342576058408) (lf 30238650343447)) (node (lf 96768366002312) (lf 974887) (lf 10805690382) (lf 96768366002312)) (node (lf 12416639129) (lf 3187075) (lf 9530343438) (lf 12416639129))) (node (node (lf 15944059559941) (lf 120960239378572) (lf 3506553) (lf 999532)) (node (lf 48929945329673) (lf 14564384969) (lf 9371864822732938641460) (lf 48929945329673)) (node (lf 3154436111) (lf 17114456239) (lf 17248698450) (lf 3154436111)) (node (lf 4228341815) (lf 3457297) (lf 10067181590) (lf 4228341815))) (node (node (lf 113811198697611) (lf 14027448465) (lf 9372026932528314974224) (lf 113811198697611)) (node (lf 52231030431767) (lf 8389369885) (lf 9298276008120105762874) (lf 52231030431767)) (node (lf 168229171806259) (lf 8523800631) (lf 141300532330566) (lf 168229171806259)) (node (lf 1515697) (lf 3326245) (lf 107763280150566) (lf 1515697))))))
set_option maxRecDepth 524288 in
private def p11478 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22c01d80bd00ba0eec1da82090016016403786a1093612cc05280390192146418783b7076a0eec29481dd05fe044c0fe81f501ea0fa41eb83ef0206078404740a5876e0ed41dd852903ba0bfc0898329064a078c07a83e907ae0fbc081830d05e6147a047c1cd09f9022e19682090406009400f80ee8077081c10181fd03ea00ec34c406f876e0ed41dd85290772149c194820903fa01a403380fb00c2053426a80af06ae145c1b4858c8077007c01d800b0412080c19680eb076e0ed41dd85290772149c05380a50a2e0ddc1b4856a80770824101832d01d602741db83b5077614a41dc8527064a07d402c810d096600ec24d80af015a01a4033851700c213541b4804386ae163201dc11100ba0edc1da83bb0a520ee429383af03fa0bfc0ee80f707d60f3c20c806f09aa00ec26381b902d207b40f181e10072079c27e403b876a0ee41dd8527008e010c285847f02d60eec1da83b70a520bfc13b83af05b2044c221831f061e146420c83db03ba0cb4101808f011600d401d8101091607b422a81b5019200e2130c33106520fac07b805d04c103960dd838f01ca117c22483e68557078c0f640f783ba03da10cc3390b05076e1e983de836f11bc1f74193867216020a6c14d076e0ee41b8414d80c2064c15582970b1215ec2c5814d07720edc1da8385070e0dcc15b819d03020a1c344817a829b0cdc2c740ab87760edc1da80ab029a14a20cdc2ef0d4d064e1db83b503260d441aa806f09ad064e1dd83b7076a14a403780aa815b0ee41db80af015a0dda0b8c2cf070905b61bd8518829b0d5426b40ab87760ed4055403d87760ee41da85270916131c285834f007a14c2055c35106ae1352054c3b9076e02ac05483768167080c0fe85370321024e10b843f0245018603783b50772144c1db8515077614441948209040e080c0fe84d306a6162c1a5834d0a1213040a28035008a010423e8061093203f41dd83b50a2211f413c83b70a2a134c1a9852d03b605b41d7805d0166023c1ed8093079e11ac1d440ff87720edc1b940f1840602d60fe819281670ee41da8513076e145410181fd06ce0dac1b484df0a1a066c04e80b501661264244811305fe077407b82db03760394051c3eb08da0f8a049c3b5076e1454194832503fa07d40e882f309e60e74287406f840e07f40ab406181e205341a9806100ea14ea036c145025d01ae05180a1092900e61da83bb09d60ee4276803909ca0d2c2b04039876a0eec27583b709de00e427383510ad100e6035803506620cb434b83b5077613ac1dc84ed00da12e41a681b900d600d41db84ef075e0cc419683290412080c274836905ae0bf41c8845b079e10f403783530992024c23d8039090a03bc04e82a1041a0972037c3b5077213b41dd84eb00da12e41a6858a80db01ac01a820704060512035c3b5077213b41dd84eb040e080c035834d097205141da83bb09d60ee4276806b069a12e4022847b008e12143578171065208240fe806d00de03fc26480610d5503fe10381fd02b501be1db83b509de0eec275820703fa14ec1a9815b099101b61da83bb09d609e41dc84ed05b60454194820903fa017404783dd07be0f441e983e5083a111407280e3013a01b407d849680db02f41db83b509de0ebc192820903ea0bfc0ee831f03da03fc08484a480d70ed41dd84eb076e13bc19883290b160d4c1a884c909ce01ac22e821904c20174036806f08f6125c08b817305fe077435683db079e02c61f580f480d70ed41dd84eb076e13bc1a884e706a613241dc84ed065a0824103820303fa06ec0db86af090a136c07784550162056c04a806a88bb14c41da83b909da13a416b83b709de0da41d7839108ba0f441ee83bb09d6162c1a884e706a6132410381fd02e2056c356c05d00da11ec08b86ac8d5f06e40dd84b9008e12120b8c17102e612e4022847a84330ed41dd84eb076e13bc10c84e706a2162a356c279011d024e1988209040e01b4049443f87fa109621f84248aeb14ec0a885748d5703f424b46a980aa0922353c1cb0d1510de1458003086e11441e246a586620cb4013801f048919ae1638232831b063433546a385de0a2218dc3b506360cd2350c1f5064a042a178c29105e11a7e18986a10d3d0d961dd83648d430c0418182228d3f09f434f8334820f0464083469f847209ca34ec1cb02fd1a6e236843c888f0f54223831e8a6f0acc0c945358a6e14d41054699823a1154196820a80d701ac0054697843209120f3c1e703991a5622884048ceb19d40a440ed823a0ba40764455823a03b2229c28904960ec62018434875b0ec41d643b388da0faa1b1c3b306c607b422984550839119621a846188ae1192225c46108950f8622883e087830f04001468780ae093433a814a8857016434343cd879a10221e4c407078f000c1e483c68807115c21543c3880604841e183f887ff0f341ff46938d061002348c42108651a3e0be8689051110e621f84388d1b114421b468b851605fc344c439087e1042343c02700151a16205868388c20fd2340c3b9076e0aac1b8467f88a2103a33ec24b000610ac22b83c08cf7015c1254679803a048233bc673042519d6203842f887e10ba339c42908431184210467187720ed416283848cdf000c1fa8461077919b602c800a8cd70064092466988ae100a333c2c70529) (ReplayFast.packedGroup 6 0x2040f5c1eb0151082602381c7016504460ae811083db095410b824b052e0bac14941e7833a04ba051c15d033a028a08bc02d022d05be0f3842308060924131816f0465079e1088235046205be15b816e83c70a1c11a82b7046105960b2843083bf095410b41dd805a04f61e0813d080603f203ac17f0cfe01ba039c075000a01ca0ecc3370be506e6134815a836b068c0bf41af866e192a049c149012605f20d6c23b046106962038425085e084c07ec0fd049105c60b88292832b0a9c1488171800e088a0b7c287086a10cc2018421049203f4108410b82160a2a09ec13d042505b61d8824c8287068c0a1416b852e0a220b4c2330462098c11a8677049105961e6814682bf008c11d822082b708dc117414d84f6087a081c0130205050e0c4817a827b1084001413b82a6049209bc02b078d049e12d8222822f00441e3411582a6044a075c255053a03aa089c13900260482088c19d0261043612682b704c608ca085c3b10cf5042619b8618820b08ec10e4103805a0f1a080c163025903de0c3801901ed03ee098812f02ba04cc07d40fd846a098c11740fb8786051a07bc17b01eb1a1409240f3885210c434183cd024203c60a380ef8266057409640eb8036085a072c11301e5031e20b80c681c7105c20940e188ae1132066c46307b1032e220831e8193107c0f64003877a000a063c3cb000503160888104811b045c04640bf823603f205ac119021102ce08e80ee8163047407540af87720e5a056c3b9072902ae1dc83928153046408540a7876e0eaa052c17f01260522051c17f0296024e34a840e811f09c4119408b835605c2037c3c5000501ae228846680cf157c177855c80cb0ee41da801f0a460d34262406387760edc00f851d073613da030c3a308ca0a2a02ec4090746105c234403b873e0e7401d404d85020c0c19a403b876e0ed40fe81f5039a00ec281404388920fb201ec0990ccd00ee2b881cb0ab100e600f83b9076a14041a684be806b0084005401f803e0eec1da8207040607f40fa815b09aa00e401a81530a6900d601c83b50776007c0fe820702b600d201cc3b50776007c0fe820702b615d426a403582aa135200fc3b7076a0eec29483b90a4e017401d848b022a0b6c0dd803509c200e400f808a80730edc1da83bb0a520ee4293803509c20dac03584b30076122c0dd82db00ba0ebc10181f5017a02fc01c81b106f20e3c22d83cf07d600f400f849a807b045417f809f01ed007e1da83b90776149c1db8529006a13841b5801f065208240fe80fb007a002c054856a807b0edc1da83bb0a520ee4293803509c20dac033806909aa01840a68042806b00d405280f0806b01bc01e83b50776131c0328331065a080c0fe8245006a04bc078836703220ed41dc83bb0a4e00ec24582db022a0ebc10181f5013a018c0728379036100f600f803b009a00f2031c09d003e0ed41dd806b09660ee4293803b091606ec16d8115076e14a41d781fd03ea02f404a80e100160f941e881cd083613f40ec81e103da05bc0b4847f00c61352037c203016a023c04e813303020ed41dd806b09660ee4293803b09160b6c08a83af040e080c0fa8367029a093c05180a500de02fc01c81b106f2039401a814480df0ed41dc83bb0a4e06ec16d8115076e14a41d780e10a9215142a583e307ce007404983cf07aa048c17e843d08be0fd414f838f077e0a0c1bc840b00de05ea052c3b9076e02cc1b840a3829a027400f83b507720eec293803b091606ec16d8115076e14a405e809501c2002c1f18069079e126c05b82ff05660982047c20303fa064203bc3b9076a0e1a037c3b507720eec293832d064a1554168816c803f081c101801f028a007c01d80a680d701bc01d8207040607d403580770362032c005801f0d4a051401e407780d60194192820903ea06ac084406b807201bc032806b0016007c03b408b89360bfc04f80f70146038203bc207040601b2035c3b507720eec2938325041207d4035837b0a320334084406f84120164350406b864a08240fa8109017a019409383b507720eec293803b091606ec16d83af03fa07d40358367071e11641eb8415034a077c047406587760ed41dc8527015a01bc032800b00ee12cc06580cd011501de1db83b5077614a40fe806f015a019400583290412025407d849b03ba00ec245806b06ce02f41dc852703760b6c08a83af040e080c0fa8077079e0f8c20c845b01c60e441c7803506f2050c0d784c7007204ec1554077876e0ed41dd852903fa01bc056806500160ca4104809501f6126c0ee82ff0076122c08a805d016101961dd83b50412081c0fa8059014a059435084d9096601e423f806500c6018405580770af101ae1db83b5077614a41dc8527065a0ca4104820303fa025404c8195056a03ec270851700d60dac2a1406f807601bc1da83bb09160eec1da83250412080c0fa8109035a12cc05f8038815b00ec1038203003e04f4053c6a5007902961db83b5077614a4194832503fa07d402c81d105e6150427e839d0a3d01be037854700ee14f41da83bb040e080c138822f014a08ec2a881430a5e04dc26340a58a9e154c19883290a96097412a806080ef0eec1da820703ea01dc0af816509b101be2a383410a9900ee01d806f07760ed41dc8527018e0314045c51900720e241bd856c80df)) (q (ReplayFast.packedGroup 6 0x2040214063859a023a01cc1ab059a00e4097806301ad082600d829d016908160ff8166832f065c33981de8403015c32141ff84aa022a0fcc26f04d603fa0b1c33b0c9502b619d85f2811302240564147859609b411940f58c2a095407a40cf811e09c40b181d5020201140a380ce808b023c138816303aa04040678045045d03d602b816e81e30cec30140b58876109c0764089853a006c07a40098012023c0b181d504e202d4044400382a60074017805300060f04341866901e1070601781c083ef0b0411840cb8582032a0dbc1b70c2d07be2e280970c09079e0e5814a83c7192c04c85de83c318fc04c85da83b70ce432041d78b9a025c31f41d18b9a02542ed41c980ae19020dec64d012e17420ddc5cf012e192a0dbc0990bad028614e81b7018e02820dbc22b044e082a04dc0bd013506ce342817c834b0a74050418d867218620bbc019030e048a0b9c3390c95059e0a983fd080e03c6078867882b3014c1e3411b8032046a056c019030e02b209dc019030e04ea0abc131037a04b20a3c177023d050619c8126827f027404d40a3825e028c0964129812a170a093c5df012a173a08fc12d026206f40a240df81be0d6208ec1ab025d046e0c380868233038c2344115867218a2087c3390bbd017e19c85ce8097017c02540fd8cde0452045c425085e03f404540f5884a10e4076c1e304290396163823081c300cc1e340df81c20fe2036c1ef03f207dc0d8806c819708fc11840c5871a1372058c153029101de091807707f502be0c480a6815b0ff420880a7824604cc0f3817a8143006c21d8427050e089410a409f847a08ba046c1a50252051a043c1cb02a6049c07a408588aa03b4171822c80fb0ff40c6405984f60162038c14103fe04fa031c2e90411017e0e380b080b309f410f404f85ee0c8417a4043835604c201cc2cd046100de2b2803903f608140ab8037023e11d423b811f03f60cac053856f073a11e201bc037049e047c08d81fb040a01c414f40378aca00dc01cc1530aad00de08c8043023e0ccc19580370ab6097c01c80590a7d00de08d80430aca07ec102811d010a14cc0ac804f0926120c26784cb00be0be418681e103ae156c295810f007203141f883f3036e0ecc0ed80e5006e09d403e80cb028e037c200808d089605cc1ac40378492018c214843102ce112c0638359006e09e40464085823e046c0fd820500e1020e0e8824a80b3016404282630106018a021c1190ade1594021808706a607ec102809f073a055c24f409f82321594021808706a607ec10281570939010e08c856f065607ec0538087040214ac25784a905f20e7c0eb84b7015a072408c811f08e609e40b9811d09020cbc08783630192010c07280a1013e12ac25080af068612d2056c11d023212040d981bb094602b425a407d82ba047c08c826300f9021e102833302320cac0fd80a70ade0d9425384ad073a12c203ec08700f9020e0ae80828403046c08c82010556124203ec07d0a7d0aae19581fb014d080608c811b091e12341ce856e815b0cbc100838301590a7e2ad853304b21592145c22f046608d415b820a83fb09cc0fe40af838a0dbc05740f582a603d40a4428183560752139c23104fa08ca093c6930249009e013812684bb08e41104243853a0a22120c2c50465086615e868a839f00040e74085823e046404240f5800203d40be421785aa0c8c169421385ca0b74118420b850e1a4410a4207837e04ba0fec2450461073e14d81ce803f0c4400f41f5863207aa0eac1630261037618380fe807f037401f41d385de074a00fc2df003d074e12681d187620a2a0e7c199042d070602980c683331a44144419784aa06420c9c1c1015d059617080ac82ab02641648290819f021c05ac319019e07a405a404d859a08ca00fc01f009904ae00f869e81ff007c19a407b803e082a03cc1d303de0752033c19903ee065a00fc01f0ae100e603d807900c5007e00f80670ac20cdc01c86710ad9007e194832505e6007a01dc24d04c60594119401f803e15840fe81f503a200ea00fc56107720ed400f83430a450246230866902920d5c1d0403980721582045c01d042501de33f817a80e7015c33a867a80e3055c03940398672022c07f802706620cb4192820703fa01dc127821f048600e413980590122055c038407780ee00e61da83bb0b0e0d841dc8329064a07f40fa833b050215dc1c3812b039e0bcc01c407780ee0aac0c98263032210a42258587074e0d6c0a9857281ff01dc0c982ab06620ca412f8339040e07f40ac83b70a72161c0aa8259074e134203bc0770431022e14f819306620ca412e832d04820aac0458255067215f2045c20703fa022c0ab84cc81170eec1db850506a6141a03bc0770d0203fa03bc3b9076a0cb4192833906760a042bb808b00ed0aae19c857e853f15c41a2801f053e0e641a383bb07720ca419282f30a350a7e1a283bb07720edc1a3852482cb0adc145406380ae018a032c01d0ced018e0b282488077018c1a1829e80730aac01c803b00c90aae1dd83b9076e0aac01d839909f613fc1a684bc85570edc031829f069a130c1cd84ba853f0ee41db8521073613e2140c3370672161213bc3c90295017602e814a84070bbc145419180ae092207fc20303fa064407f424784c6091a130c2ef0215087618082f28423) (ReplayFast.packedGroup 6 0x7c00385cd007e176a05bc149032a06a409b823281030b1416182bf054e020405b80fe82d319040b4863e831718fc0d0818b0006190a0d0c64102d30b140b44077802604d40d08076817f099c14085b4813f0ce42f6409381fe024c04f404b80ae003407a404980960122034c30b00d202fa0e3c2c701320a3a0e2c1870541070e15b826303a5064e1c281930715036616680d8838300a41548222816702cc06c415b82b60aa404b830306260bc20dfc303060e0a3a0b8c613039618f20adc2a9012e0a3a0a4c2a70519021604b808481030204184830502e1009e1528026816f08dc10d827b02b5021605d8085016d044e0a48693022506de31780fd83961842042c1c30109018602b801301f9011617781cb008a072c177819b06fe01820dac3370c5100060c480008367007409e41b18782031c201842703d906a611c82bf0461069e11c81f682af071c103411f8262055c08f81f10361069619d8654810f05a4320400182a600040434177830e06cc0bb417f812e189a083c17f020e0ff20d1c05703cd030e0c4817e812b0b34026809501ce0c740544059804606b411d8059018608ba02cc05902b505fe09c8013024504860128120808300540204171854e05c209bc30302fd014612c805105de19f2095c33b0c5101ee0d481a700f503b6212843901d9041e0098136800f0134166800702aa00f4095810683330b0c15280fe80cb0954032824a820f084c0fe409384da041a000c0010396024a003c007032f0b140c5c29503030a44119827306260c0410980fe82ff0c4c13d80fe81870c5c06140b987c219fc05c417b800619b2093c3390c01045e08b812681a708c404a80d301d209120b7c1ab008607ac06c414d884a10bc0f6413f846609cc09f4141830e062c2fb406b8cfe1a34035817d05120db41d0410784d203fa054c1070151007e04b80290552007a095c31306020a8c0a080ff02560532020c1ab059a08cc1188131025e002c02081fd05ce0d7c1c44095812a039c069416d878605220b2c6530396185a0a5c33b0cb503c60788640806f015413381d2803f0a4401b801e818700dc0614119806e0462090c0370241050601b81f8825700dc095413f806e0c6a07fc03701fd01ee01b807a8277073c14d845281070bbc04140b381a606fc059412984760392093c4110369049600e8122806f0c9c19582f303f607cc0e68036807710e4217803a82430464013825d01fd046615682af01fd04360e585e8820f07a406a810681ef0bbc31e40dd8c5e189c177862481b717ec2f882ef0bdd02ae17380aa803f0884111801f0525030e110821f05ba037201fc011007d02e6061817b0302036c05c40e386721962070c63d01830ce432d400980120ce4060865a8013002431e80c18182007400485ed067200742f940c18012030406fc18d0c2503060e580e10182069406f80e302fa061c2f740e181820a7400481cb0c620bbc34781870bd9037e0d2805701be08a4063409b85de026a060c0c10282030415d80e10c36043430a40e181820d040e580c105760ce408c80e1080e10440bf819d026207540ae80f7029503860e480e082331824301810d84aa0982039c15300e5030600485ed0012184c0e5863702a618c4039c2ef04aa01ca04ec3370c69026e0cc81de808b0e041be804502fd023e33f806b02fa023c1d0408983460862004c2830012000c30d404582320e8a004c089013a026c004804503c60cdc3284089808a0024060833703750116022833f0012000c32e4045808a0024001808881170cdc32d40898cbe19740d182bd0336190a022c08b0012011404481d90bf1006e00d8607067e196200dc33b0035022e0048127066e011a004c08b017a04fc004410b830e05ec07182088013002400181bc81ef015c02985b881eb031c07a40098012007400185f48013000c32a808b0006190c100865f05de0cec30480090b7e00bc0e080f5886e10c408640ed853603b203ac057039601d2075c2ef03961a1a06fc2ef00ae05b412140d780ae0932045c0d70676022a06bc0030c12000c00a85e08117000c32a403981be048200ac0950071000e00a80030c2a023404585fc800703ac00a8003003a035c0c38153010e03dc0d0860e81d700540018187003a021c046864881af035c0f081b70006005402b813b03fe0ff206bc003053a03d400a800304120ffc09d40038006075c0018015011602340f740c18ca2025c2e9408d80ae0812001c00302ca0054045c153003a095402b808d0279000e00a801d01160a2c13181970005022e14b829b0116000e301801503a2000c06785b8811700540a9801d04aa015c102808b0c160ff42278125011e0d6a023c5e3012a174a022c60700370cdc3064015802a006c0754015815a035c2f782550bce005402285b500aa00bc0b7813d041e17a414185fb009e01e417781cb0252042c05184f10182011c24340158b32015c00a81dc82530bbc0e5812882cb0cec320412982fe1a2c20882b7085e091c11940eb8252175200dc0d7053a006c145826304e217bc12a80eb0846100c35485b481af17cc2f8809701ae170a01fc02d007d035e06b85f081030dd41b881c502c900e601c80430102013418e81ea81af035c19b85f882d30cdc32340d7803617bc162825500ae05a2047c3a503020dd2040c04d0072))) (q (q (ReplayFast.packedGroup 6 0x3d400780110b52170c0a381b90241008615d819b006e06740ea85b4801b000c03d800b810206a4162824106ba064a004c00106f2000c106801b000e06ac021803f02ba002402b804f001601e40068015003a030417781cb034603ac02e84e3080e101413281e5075a10bc21c867f00d611c433d82030d4605f434d82b905f6071200ec63d02e203dc0d18407080a10e403586a30c720a5c047401582e618ca006c00901bd002e004804302ba17ec2f885ed0bd202fc0754009808606ac00a804d01b20c7410840018006006c00380790012002c2fc861f0cca178c0008283009e003410b863b05760082006c057000a00942d240058396004c02a4001800a187c33280290001002e003800b003a0032010c1cb05de13d200ec0090016001c001802100b20072010c2830bd217ec08680db01121752005c063000e00240ec80570006006c0848029035e06a40058021004608ec0d68049045e09fc0cc815e80430cdc2ef865b0b9e00842d1400b8036000c00380590016047c216843102ba19fc1e681a3007100a604080590b42004c018400b8052025c0e080590552002c127806d00d2064413180848063194c2ee816500aa1682015c6170b8e175c2ce85ab0102040c0a8807d0c39002600480050012018a006c33d0c26011431e40098036001c001800d0bf2187c332800900031984000865c801319940e580570bf202f404080590ca216941778013010e19640158009027217040b6818702a2011c21585b0801b00340388006801b001c001801b006200cc00686530c2e193c000864c801b001c02b82c702520264049866b035209cc0598263063a03fc1528027037e071c11182eb001a035c19b80f302a216b2019c0070036000c01880790be217a42fd85f701ca024c08680ab00ce170c2f98141018900c604080590be2194c0b286170b42004c03a802b00b5009611d81ad038608ba00ec057066e196c2d185df05de004c01a40098bf2041c06785c0800b038c31d4003800a000c08a86228007000c002800700ae17ac14180dd0c5e18ac03f803b080d001600380030116007400280090062006c0128057014200cc19c865b0b7a177c15d8036806704740d5804300a605d40ab814501ce017a012c1d50502015c0ce801d031a0094019810e804b0f1c19c84110d3a196a002c003000e022c00286370c7a05c40394005800e006c001803101160074004800500ca00f40678057008200bc063813d01ea0f1c0378209016a095412b825104a60bb41fe84110ba20a5c14c82850ace158c2d78447014e009405c8185030606740cf80c9029e03ea045c0030506001c2fd80db0bd217d412a813b017617da03bc02b002601d2038c08b066e011430c4065811a1782020c08d0b7d00d615e802d086d000e00180650c4d00160d58041000a00d2032c01b0c96001c03283390c6501962f8808d0c99016e06785ba8007000c2f58629000e006c01880570c2206dc038817f01461724099817680ab00b403a40038062006c01f80070136000c02a818d0672195432d811b0375015600e805a8007001c03b8065012e0144001809500aa06f2032c007032e019204dc5f3013e000c2fa40778c26000c30d4055830e015203ac05700ea044413b4071832e0ce4311405b867219542ef803300b5019600e863700ae01c201fc2c9007d00c6032865900ee001c2fc8031003501960da8063000e006c03281d8812b023432f4077867218ea038c14d02cd019619b808d0ca9018e19e809c80ab00740e58055033a05e4205840d0d0619a409180ef034501560978131026605740928693034500e601c8620807b023430d40398cc6050c2f240318c5a023432e401b800e00c4307801b00ae181c09385e70c0e0164304859b0272004c0a9816d039617f200dc0070062183c2f3801b007a01542ff82ef003a015c304825502a601941a483450071015609386050bfe000c304403d8c0e00c60038031007a0a0c19d80af009e016403880790be6168c32d8619026a0bbc0e584ba807b00c400d833b015e17cc32582c5007a02040d685df0cae168c03b861880a318f431b86130236172a018c12b003602dc00380ad029602bc00e80090676195412a809b053a173c03185df006201442d6802502f616f402a80b080c70b34031809504e6051c07480a901a502ee086867b085a1a340b5808e816f04ac0b1801b034a02bc001c003032d02c601881b2812b0b34031809503f902be19d83410c69024e0e082c702b619aa043c05701e9020604080b680ff03f402b80b080f7027c2f9403d858e00f404c818080b7015c0d8405381a207d406a40358262005402682cd01b2002c03f831d02dd001e32083390c6203c406785b90c2a17bc00380590c92190c2cf81530396014c08940218396045a003c5ef0c4a021c05780cd0c4a0084321801d000e00240788137019e051c1fe85b9006a176c0178158806b0b340b74021819a001c0788133001204b4097819d0c2a042c2e686410272167c01a80cb004204040b081470126016c03d80f90562063c05d40af8c8a033400380f1003a03b41fe8411015e185209bc1530cf101de0c48076800f001c066c1db0c6100fe04c815503560a541c583150439001e31f8641031618940b48231035a02dc11a86150c8a17bc2cf80c302720fdc06683370c8e) (ReplayFast.packedGroup 3 0x142002c0df0003001c02b800d00120004001801b0022002c0098005028e033c0dc80590b4e164c177802f01ea005c00c859102421652002c005005a196c030865e8027015c2f280cf0b66004c01285968027072c03b400b8052004c02c800b00ae001408186630cb60ff4061400b80161682009c00b0bb900460d380570c42175c01082ef028e033c0dc80ff0b6e00bc02580f5002e006400985ab0b8e00442ce4021834e185c0408197058a025c0d681930056009c09f401184b60464082400f821e1762006c0090002000c00d80070baa015c2f485fb001a17c406d80210bda003c0128598801f015c01085ed005a)) (q (ReplayFast.packedGroup 1 0xaec01b819b0406020c0ce8435012207542df401181c200740ae81cb00ae04c40ce80a502a618da005c0e1002a002c19c86550236007c2e7400b803e) (ReplayFast.packedGroup 0 0x30036001c004800d00ae0004002800b001e03840e582ef0022))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11478 : (runProg 5 (evenMask 217) (s11478,get4 s11478 0) p11478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h50 h51 h57 h67 h77 h82 h85 h89 h116 h117 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u119 (R u117 (R u113 Z2708 113) 117) 119)
  have u125 := (R u119 (R u117 (R u113 Z2718 113) 117) 119)
  have u101 := (R u119 (R u117 (R u113 Z2719 113) 117) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s11478 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u96 Z1653 96),Z3517,(R (R Z7414 u13 13) u77 77)⟩,⟨Z346,(R u112 Z2067 112),Z4935,Z346⟩,⟨Z744,(R u112 Z2375 112),Z5751,Z744⟩,⟨Z1307,(R u51 Z3019 51),(R Z6584 u118 118),Z1307⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1762 u97 97) u114 114),Z3632,(R (R (R (R Z7443 u13 13) u77 77) u89 89) u125 125)⟩,⟨Z472,Z2162,Z5245,Z472⟩,⟨(R (R Z906 u17 17) u50 50),(R u112 Z2472 112),Z5866,(R (R Z906 u17 17) u50 50)⟩,⟨Z1374,(R (R Z3130 u53 53) u57 57),(R (R Z6786 u13 13) u77 77),Z1374⟩⟩,⟨⟨Z183,(R Z1865 u116 116),Z3758,(R (R (R (R Z7462 u13 13) u77 77) u101 101) u116 116)⟩,⟨Z522,Z2223,Z5389,Z522⟩,⟨(R (R Z1039 u82 82) u116 116),(R u51 (R u49 Z2591 49) 51),(R Z6168 u125 125),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u96 Z1446 96),Z3321,(R (R Z7080 u13 13) u77 77),(R u96 Z1446 96)⟩⟩,⟨⟨Z261,(R Z1976 u118 118),Z3866,(R (R Z7486 u13 13) u77 77)⟩,⟨Z588,(R u112 Z2274 112),Z5649,Z588⟩,⟨(R u119 Z1181 119),(R u119 (R Z2838 u115 115) 119),(R (R (R Z6328 u13 13) u77 77) u116 116),(R u119 Z1181 119)⟩,⟨(R u32 Z1575 32),Z3427,(R (R (R Z7302 u13 13) u77 77) u118 118),(R u32 Z1575 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1657 96),Z3525,(R (R (R Z7418 u13 13) u77 77) u118 118)⟩,⟨(R Z352 u67 67),(R (R (R Z2108 u9 9) u33 33) u57 57),Z5028,(R Z352 u67 67)⟩,⟨(R Z773 u77 77),(R u112 Z2388 112),Z5760,(R Z773 u77 77)⟩,⟨Z1316,(R Z3050 u115 115),(R Z6636 u118 118),Z1316⟩⟩,⟨⟨(R u65 Z70 65),(R u51 Z1784 51),Z3661,(R (R (R Z7447 u13 13) u77 77) u116 116)⟩,⟨Z491,Z2171,Z5266,Z491⟩,⟨(R u51 Z955 51),(R u112 Z2479 112),Z5871,(R u51 Z955 51)⟩,⟨Z1404,Z3180,(R (R (R Z6932 u13 13) u77 77) u82 82),Z1404⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1894 u33 33) u53 53),Z3763,(R (R (R (R Z7467 u13 13) u77 77) u101 101) u125 125)⟩,⟨Z548,Z2231,Z5453,Z548⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R u51 Z2638 51),(R Z6252 u89 89),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R u21 Z1481 21),Z3326,(R (R Z7192 u13 13) u77 77),(R u21 Z1481 21)⟩⟩,⟨⟨Z282,(R u119 Z2009 119),Z3872,Z282⟩,⟨Z595,(R u112 Z2286 112),Z5692,Z595⟩,⟨(R u32 Z1212 32),Z2958,(R (R (R Z6332 u13 13) u77 77) u118 118),(R u32 Z1212 32)⟩,⟨(R u96 Z1604 96),Z3451,(R (R (R (R Z7400 u13 13) u77 77) u82 82) u89 89),(R u96 Z1604 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1733 u33 33) u50 50),Z3560,(R (R (R Z7434 u13 13) u77 77) u89 89)⟩,⟨Z380,(R (R Z2133 u97 97) u121 121),Z5071,Z380⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2428 112),Z5813,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1354 u82 82) u89 89),Z3078,(R (R Z6716 u13 13) u77 77),(R (R Z1354 u82 82) u89 89)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1815 u67 67) u97 97) u115 115),Z3670,(R (R (R Z7453 u13 13) u77 77) u101 101)⟩,⟨Z499,Z2181,Z5308,Z499⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u112 Z2484 112),(R Z6008 u116 116),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1409 u89 89),(R u48 (R u32 Z3274 32) 48),(R (R Z6944 u13 13) u77 77),(R Z1409 u89 89)⟩⟩,⟨⟨(R u1 Z201 1),Z1925,Z3823,(R (R Z7472 u13 13) u77 77)⟩,⟨(R Z559 u67 67),Z2238,Z5479,(R Z559 u67 67)⟩,⟨(R u21 Z1101 21),Z2748,(R Z6272 u116 116),(R u21 Z1101 21)⟩,⟨(R (R (R Z1516 u77 77) u85 85) u125 125),Z3333,(R (R (R Z7197 u13 13) u77 77) u118 118),(R (R (R Z1516 u77 77) u85 85) u125 125)⟩⟩,⟨⟨Z296,(R u119 Z2022 119),Z3882,Z296⟩,⟨Z671,(R (R Z2343 u77 77) u101 101),Z5712,Z671⟩,⟨(R u32 Z1219 32),(R (R Z2993 u114 114) u121 121),(R (R (R Z6348 u13 13) u77 77) u125 125),(R u32 Z1219 32)⟩,⟨(R u96 Z1645 96),Z3462,(R (R (R Z7404 u13 13) u77 77) u82 82),(R u96 Z1645 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1749,Z3615,(R (R (R (R Z7438 u13 13) u77 77) u89 89) u116 116)⟩,⟨(R u65 Z447 65),Z2138,Z5164,(R u65 Z447 65)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2434 112),Z5859,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1358 u82 82) u89 89),Z3108,(R (R (R Z6779 u13 13) u77 77) u82 82),(R (R Z1358 u82 82) u89 89)⟩⟩,⟨⟨Z158,Z1846,Z3704,(R (R Z7458 u13 13) u77 77)⟩,⟨Z509,Z2191,Z5362,Z509⟩,⟨Z1005,(R u51 (R u49 Z2578 49) 51),Z6068,Z1005⟩,⟨(R u32 Z1431 32),(R u112 (R u96 Z3309 96) 112),(R (R (R Z7074 u13 13) u77 77) u101 101),(R u32 Z1431 32)⟩⟩,⟨⟨(R u65 Z221 65),Z1934,Z3858,(R (R (R Z7477 u13 13) u77 77) u116 116)⟩,⟨(R Z564 u67 67),(R u48 Z2259 48),Z5583,(R Z564 u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R Z2757 u50 50) u53 53),(R (R (R Z6308 u13 13) u77 77) u89 89),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u32 Z1523 32),Z3352,(R (R Z7298 u13 13) u77 77),(R u32 Z1523 32)⟩⟩,⟨⟨Z308,(R u48 Z2050 48),Z4811,Z308⟩,⟨Z715,(R u48 Z2352 48),Z5744,Z715⟩,⟨(R (R Z1275 u9 9) u17 17),Z2999,(R Z6432 u118 118),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u96 Z1649 96),Z3491,(R (R (R Z7409 u13 13) u77 77) u82 82),(R u96 Z1649 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u96 Z1654 96),Z3521,(R (R (R Z7415 u13 13) u77 77) u101 101)⟩,⟨(R Z347 u67 67),Z2083,Z4957,(R Z347 u67 67)⟩,⟨(R Z747 u13 13),(R u112 Z2376 112),Z5752,(R Z747 u13 13)⟩,⟨Z1309,Z3032,Z6592,Z1309⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1763 u97 97) u114 114),Z3635,(R (R Z7444 u13 13) u77 77)⟩,⟨Z475,Z2164,Z5256,Z475⟩,⟨(R (R Z907 u17 17) u50 50),(R u112 Z2473 112),Z5867,(R (R Z907 u17 17) u50 50)⟩,⟨Z1376,(R (R Z3131 u53 53) u57 57),(R (R (R Z6787 u13 13) u77 77) u116 116),Z1376⟩⟩,⟨⟨Z184,(R Z1869 u116 116),Z3759,(R (R (R (R Z7463 u13 13) u77 77) u101 101) u118 118)⟩,⟨(R Z536 u9 9),Z2226,Z5410,(R Z536 u9 9)⟩,⟨(R Z1040 u116 116),(R u51 Z2633 51),Z6224,(R Z1040 u116 116)⟩,⟨(R u96 Z1451 96),Z3322,(R (R (R Z7188 u13 13) u77 77) u82 82),(R u96 Z1451 96)⟩⟩,⟨⟨Z276,Z1977,Z3868,(R (R (R Z7487 u13 13) u77 77) u125 125)⟩,⟨Z590,(R u112 Z2275 112),Z5658,Z590⟩,⟨(R u119 Z1193 119),(R Z2865 u55 55),(R (R (R Z6329 u13 13) u77 77) u118 118),(R u119 Z1193 119)⟩,⟨(R u32 Z1578 32),Z3433,(R (R Z7305 u13 13) u77 77),(R u32 Z1578 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R u96 Z1658 96),Z3553,(R (R Z7420 u13 13) u77 77)⟩,⟨Z377,(R (R (R Z2109 u9 9) u33 33) u57 57),Z5053,Z377⟩,⟨(R Z774 u77 77),(R u112 Z2389 112),Z5785,(R Z774 u77 77)⟩,⟨Z1317,(R (R Z3051 u115 115) u121 121),(R (R Z6656 u116 116) u118 118),Z1317⟩⟩,⟨⟨(R u1 Z89 1),(R u51 Z1785 51),Z3665,(R (R (R Z7448 u13 13) u77 77) u118 118)⟩,⟨Z492,Z2172,Z5296,Z492⟩,⟨Z967,(R u112 Z2480 112),(R (R Z5895 u13 13) u77 77),Z967⟩,⟨Z1406,(R (R Z3208 u118 118) u125 125),(R (R (R Z6935 u13 13) u77 77) u89 89),Z1406⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1896 u33 33) u53 53),Z3810,(R (R (R Z7468 u13 13) u77 77) u116 116)⟩,⟨Z550,Z2232,Z5455,Z550⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z2645,Z6256,(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R u21 Z1484 21),Z3327,(R (R Z7193 u13 13) u77 77),(R u21 Z1484 21)⟩⟩,⟨⟨Z283,Z2010,Z3874,Z283⟩,⟨Z614,Z2295,Z5704,Z614⟩,⟨(R u32 Z1215 32),Z2959,(R (R Z6340 u13 13) u77 77),(R u32 Z1215 32)⟩,⟨(R u96 Z1606 96),Z3452,(R (R (R Z7401 u13 13) u77 77) u82 82),(R u96 Z1606 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1735 u33 33) u50 50),Z3561,(R (R (R Z7435 u13 13) u77 77) u89 89)⟩,⟨Z405,(R (R Z2134 u97 97) u121 121),Z5093,Z405⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2429 112),Z5815,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z3099 u116 116),(R (R Z6733 u13 13) u77 77),(R (R Z1355 u82 82) u89 89)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1817 u67 67) u97 97) u115 115),Z3697,(R (R Z7454 u13 13) u77 77)⟩,⟨Z501,Z2182,Z5309,Z501⟩,⟨Z989,(R u112 Z2485 112),(R (R Z6042 u13 13) u77 77),Z989⟩,⟨(R u32 Z1419 32),(R u48 (R u32 Z3284 32) 48),(R (R Z7053 u13 13) u77 77),(R u32 Z1419 32)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z1929,Z3829,(R (R (R Z7473 u13 13) u77 77) u125 125)⟩,⟨(R Z560 u67 67),Z2239,Z5480,(R Z560 u67 67)⟩,⟨(R u21 Z1102 21),Z2749,(R Z6276 u118 118),(R u21 Z1102 21)⟩,⟨(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),Z3335,(R (R Z7200 u13 13) u77 77),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z297,(R Z2025 u101 101),Z4782,Z297⟩,⟨(R Z694 u13 13),(R (R (R Z2345 u77 77) u101 101) u125 125),Z5724,(R Z694 u13 13)⟩,⟨(R u32 Z1221 32),(R (R Z2994 u114 114) u121 121),(R Z6368 u82 82),(R u32 Z1221 32)⟩,⟨(R u96 Z1646 96),Z3464,(R (R (R (R Z7405 u13 13) u77 77) u82 82) u116 116),(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1759 u97 97) u114 114),Z3616,(R (R (R (R Z7439 u13 13) u77 77) u89 89) u118 118)⟩,⟨(R (R Z455 u77 77) u89 89),Z2144,Z5189,(R (R Z455 u77 77) u89 89)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2435 112),Z5863,(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1359 u82 82),Z3109,(R (R Z6780 u13 13) u77 77),(R Z1359 u82 82)⟩⟩,⟨⟨Z159,Z1848,Z3706,(R (R Z7459 u13 13) u77 77)⟩,⟨Z510,Z2204,Z5368,Z510⟩,⟨Z1008,(R u51 (R u49 Z2579 49) 51),(R Z6084 u118 118),Z1008⟩,⟨(R u32 Z1432 32),(R u112 (R u96 Z3310 96) 112),(R (R Z7075 u13 13) u77 77),(R u32 Z1432 32)⟩⟩,⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),Z1968,Z3859,(R (R (R (R Z7478 u13 13) u77 77) u116 116) u125 125)⟩,⟨Z565,(R u48 Z2261 48),Z5597,Z565⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R Z2759 u50 50) u53 53),(R (R (R Z6318 u13 13) u77 77) u101 101),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u32 Z1534 32),Z3393,(R (R (R Z7299 u13 13) u77 77) u101 101),(R u32 Z1534 32)⟩⟩,⟨⟨Z309,(R u112 Z2058 112),Z4848,Z309⟩,⟨(R Z720 u77 77),(R u48 Z2359 48),Z5748,(R Z720 u77 77)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z3009,(R (R Z6516 u89 89) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1650 96),Z3493,(R (R (R (R Z7410 u13 13) u77 77) u82 82) u125 125),(R u96 Z1650 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u96 Z1655 96),Z3522,(R (R Z7416 u13 13) u77 77)⟩,⟨(R Z348 u67 67),Z2084,Z5001,(R Z348 u67 67)⟩,⟨(R Z748 u13 13),(R u112 Z2377 112),Z5757,(R Z748 u13 13)⟩,⟨Z1312,(R (R Z3046 u115 115) u121 121),Z6596,Z1312⟩⟩,⟨⟨(R u65 Z66 65),(R u51 Z1773 51),Z3639,(R (R (R Z7445 u13 13) u77 77) u101 101)⟩,⟨Z488,Z2167,Z5257,Z488⟩,⟨(R (R Z908 u17 17) u50 50),(R u112 Z2475 112),Z5869,(R (R Z908 u17 17) u50 50)⟩,⟨Z1385,Z3158,(R (R Z6791 u13 13) u77 77),Z1385⟩⟩,⟨⟨Z186,(R Z1870 u116 116),Z3761,(R (R (R Z7465 u13 13) u77 77) u101 101)⟩,⟨Z541,Z2229,Z5411,Z541⟩,⟨(R (R Z1041 u82 82) u116 116),(R u51 Z2634 51),(R Z6240 u82 82),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u96 Z1452 96),Z3323,(R (R Z7189 u13 13) u77 77),(R u96 Z1452 96)⟩⟩,⟨⟨Z277,Z1988,Z3869,(R (R (R Z7488 u13 13) u77 77) u125 125)⟩,⟨Z591,(R u112 Z2279 112),Z5671,Z591⟩,⟨(R Z1195 u85 85),(R (R Z2892 u116 116) u118 118),(R (R (R Z6330 u13 13) u77 77) u118 118),(R Z1195 u85 85)⟩,⟨(R u32 Z1579 32),Z3434,(R (R (R Z7306 u13 13) u77 77) u125 125),(R u32 Z1579 32)⟩⟩⟩,⟨⟨⟨Z35,Z1712,Z3557,(R (R Z7421 u13 13) u77 77)⟩,⟨Z378,(R (R Z2130 u97 97) u121 121),Z5062,Z378⟩,⟨Z775,(R u48 Z2405 48),Z5801,Z775⟩,⟨Z1327,Z3054,(R Z6680 u118 118),Z1327⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1812 u97 97) u115 115),Z3666,(R (R Z7451 u13 13) u77 77)⟩,⟨Z497,Z2177,Z5303,Z497⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R u112 Z2482 112),(R Z5934 u118 118),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1407 u89 89),(R Z3236 u55 55),(R (R (R Z6940 u13 13) u77 77) u116 116),(R Z1407 u89 89)⟩⟩,⟨⟨(R Z191 u67 67),(R (R Z1897 u33 33) u53 53),Z3813,(R (R (R Z7469 u13 13) u77 77) u118 118)⟩,⟨Z551,Z2235,Z5464,Z551⟩,⟨Z1095,Z2646,Z6260,Z1095⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z3328,(R (R (R Z7194 u13 13) u77 77) u101 101),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩⟩,⟨⟨Z289,(R u119 Z2020 119),Z3875,Z289⟩,⟨Z616,Z2306,Z5706,Z616⟩,⟨(R u32 Z1216 32),Z2965,(R (R Z6344 u13 13) u77 77),(R u32 Z1216 32)⟩,⟨(R u32 Z1642 32),Z3456,(R (R (R Z7402 u13 13) u77 77) u82 82),(R u32 Z1642 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1736 u33 33) u50 50),Z3572,(R (R (R (R Z7436 u13 13) u77 77) u89 89) u101 101)⟩,⟨(R u65 Z434 65),(R (R Z2135 u97 97) u121 121),Z5126,(R u65 Z434 65)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2430 112),Z5816,(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1356 u89 89),(R Z3103 u116 116),(R (R Z6749 u13 13) u77 77),(R Z1356 u89 89)⟩⟩,⟨⟨Z141,Z1818,Z3701,(R (R (R Z7455 u13 13) u77 77) u116 116)⟩,⟨Z504,Z2185,Z5310,Z504⟩,⟨Z992,(R u112 Z2487 112),(R Z6046 u82 82),Z992⟩,⟨(R u32 Z1420 32),(R u112 (R u96 Z3300 96) 112),(R (R (R Z7068 u13 13) u77 77) u82 82),(R u32 Z1420 32)⟩⟩,⟨⟨(R u1 Z207 1),Z1930,Z3830,(R (R (R (R Z7474 u13 13) u77 77) u116 116) u118 118)⟩,⟨(R Z562 u67 67),Z2241,Z5505,(R Z562 u67 67)⟩,⟨(R u21 Z1105 21),Z2750,Z6288,(R u21 Z1105 21)⟩,⟨(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),Z3337,(R (R (R Z7293 u13 13) u77 77) u82 82),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z299,(R u48 Z2039 48),Z4802,Z299⟩,⟨(R Z695 u13 13),(R (R (R Z2346 u77 77) u101 101) u125 125),Z5738,(R Z695 u13 13)⟩,⟨(R u96 Z1232 96),(R (R Z2997 u114 114) u121 121),(R (R Z6384 u82 82) u118 118),(R u96 Z1232 96)⟩,⟨(R u96 Z1647 96),Z3488,(R (R (R (R Z7406 u13 13) u77 77) u82 82) u118 118),(R u96 Z1647 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1760 u97 97),Z3617,(R (R (R Z7441 u13 13) u77 77) u89 89)⟩,⟨Z459,Z2145,Z5211,Z459⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2436 112),Z5864,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1360,Z3115,(R (R (R Z6782 u13 13) u77 77) u89 89),Z1360⟩⟩,⟨⟨Z161,Z1851,Z3708,(R (R (R Z7460 u13 13) u77 77) u125 125)⟩,⟨Z512,Z2205,Z5371,Z512⟩,⟨(R Z1036 u82 82),(R u51 (R u49 Z2589 49) 51),Z6108,(R Z1036 u82 82)⟩,⟨(R u96 Z1444 96),Z3317,(R (R (R Z7076 u13 13) u77 77) u116 116),(R u96 Z1444 96)⟩⟩,⟨⟨Z247,(R (R Z1971 u101 101) u118 118),Z3860,(R (R (R Z7481 u13 13) u77 77) u118 118)⟩,⟨Z567,(R u112 Z2269 112),Z5605,Z567⟩,⟨Z1148,(R u119 (R u117 Z2827 117) 119),(R (R (R Z6320 u13 13) u77 77) u101 101),Z1148⟩,⟨(R u32 Z1535 32),Z3394,(R (R Z7300 u13 13) u77 77),(R u32 Z1535 32)⟩⟩,⟨⟨Z310,(R u112 Z2061 112),Z4875,Z310⟩,⟨(R Z721 u77 77),(R u48 Z2360 48),Z5749,(R Z721 u77 77)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u51 Z3016 51),Z6536,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1651 96),Z3495,(R (R (R Z7412 u13 13) u77 77) u89 89),(R u96 Z1651 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1656 96),Z3524,(R (R (R Z7417 u13 13) u77 77) u116 116)⟩,⟨(R Z351 u67 67),(R (R (R Z2107 u9 9) u33 33) u57 57),Z5007,(R Z351 u67 67)⟩,⟨(R Z772 u77 77),(R u112 Z2385 112),Z5759,(R Z772 u77 77)⟩,⟨Z1315,(R (R Z3047 u115 115) u121 121),(R Z6600 u125 125),Z1315⟩⟩,⟨⟨(R u65 Z68 65),(R u51 Z1775 51),Z3641,(R (R Z7446 u13 13) u77 77)⟩,⟨Z489,Z2170,Z5264,Z489⟩,⟨Z936,(R u112 Z2476 112),Z5870,Z936⟩,⟨Z1395,Z3163,(R (R (R Z6792 u13 13) u77 77) u125 125),Z1395⟩⟩,⟨⟨Z187,(R (R Z1892 u33 33) u53 53),Z3762,(R (R (R Z7466 u13 13) u77 77) u101 101)⟩,⟨Z542,Z2230,Z5414,Z542⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R u51 Z2636 51),Z6244,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R u96 Z1456 96),Z3325,(R (R (R Z7191 u13 13) u77 77) u89 89),(R u96 Z1456 96)⟩⟩,⟨⟨Z281,Z1990,Z3870,Z281⟩,⟨Z593,(R u112 Z2285 112),Z5679,Z593⟩,⟨(R u32 Z1209 32),Z2946,(R (R (R Z6331 u13 13) u77 77) u118 118),(R u32 Z1209 32)⟩,⟨(R u96 Z1599 96),Z3437,(R (R (R Z7398 u13 13) u77 77) u82 82),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1727,Z3559,(R (R (R Z7422 u13 13) u77 77) u125 125)⟩,⟨Z379,(R Z2131 u97 97),Z5068,Z379⟩,⟨Z777,(R u48 Z2408 48),Z5810,Z777⟩,⟨Z1352,Z3075,(R Z6684 u118 118),Z1352⟩⟩,⟨⟨(R u1 Z99 1),(R (R (R Z1814 u67 67) u97 97) u115 115),Z3668,(R (R (R Z7452 u13 13) u77 77) u125 125)⟩,⟨Z498,Z2180,Z5305,Z498⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u112 Z2483 112),Z5968,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1408 u89 89),Z3264,(R (R (R Z6941 u13 13) u77 77) u118 118),(R Z1408 u89 89)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),Z1924,Z3816,(R (R Z7471 u13 13) u77 77)⟩,⟨Z557,Z2237,Z5476,Z557⟩,⟨(R u21 Z1096 21),Z2648,(R Z6264 u101 101),(R u21 Z1096 21)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z3331,(R (R (R Z7196 u13 13) u77 77) u116 116),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩⟩,⟨⟨Z293,Z2021,Z3881,Z293⟩,⟨Z617,Z2312,Z5707,Z617⟩,⟨(R u32 Z1218 32),Z2988,(R (R (R Z6346 u13 13) u77 77) u125 125),(R u32 Z1218 32)⟩,⟨(R u96 Z1643 96),Z3460,(R (R (R (R Z7403 u13 13) u77 77) u82 82) u101 101),(R u96 Z1643 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1737 u33 33) u50 50),Z3613,(R (R (R Z7437 u13 13) u77 77) u89 89)⟩,⟨(R u65 Z441 65),Z2136,Z5137,(R u65 Z441 65)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2432 112),Z5849,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1357 u82 82) u89 89),(R Z3104 u116 116),(R (R Z6764 u13 13) u77 77),(R (R Z1357 u82 82) u89 89)⟩⟩,⟨⟨Z146,Z1845,Z3703,(R (R (R Z7456 u13 13) u77 77) u118 118)⟩,⟨Z507,Z2189,Z5312,Z507⟩,⟨Z999,(R u51 (R u49 Z2577 49) 51),(R Z6048 u82 82),Z999⟩,⟨(R u32 Z1426 32),(R u112 (R u96 Z3306 96) 112),(R (R (R Z7071 u13 13) u77 77) u89 89),(R u32 Z1426 32)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z1931,Z3854,(R (R (R Z7476 u13 13) u77 77) u116 116)⟩,⟨(R Z563 u67 67),(R u48 Z2254 48),Z5508,(R Z563 u67 67)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z2754,(R (R (R Z6294 u13 13) u77 77) u82 82),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u32 Z1522 32),Z3341,(R (R (R Z7296 u13 13) u77 77) u89 89),(R u32 Z1522 32)⟩⟩,⟨⟨Z300,(R u48 Z2048 48),Z4808,Z300⟩,⟨Z697,(R (R (R Z2347 u77 77) u101 101) u125 125),Z5743,Z697⟩,⟨(R u96 Z1244 96),(R Z2998 u114 114),Z6416,(R u96 Z1244 96)⟩,⟨(R u96 Z1648 96),Z3489,(R (R (R Z7408 u13 13) u77 77) u82 82),(R u96 Z1648 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1761 u97 97) u114 114),Z3618,(R (R (R Z7442 u13 13) u77 77) u89 89)⟩,⟨Z471,Z2159,Z5217,Z471⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2471 48),Z5865,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1372,Z3121,(R (R (R Z6785 u13 13) u77 77) u101 101),Z1372⟩⟩,⟨⟨Z165,Z1853,Z3756,(R (R (R Z7461 u13 13) u77 77) u101 101)⟩,⟨Z518,Z2217,Z5372,Z518⟩,⟨(R (R Z1038 u82 82) u116 116),(R u51 (R u49 Z2590 49) 51),(R (R Z6110 u13 13) u77 77),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u96 Z1445 96),Z3318,(R (R (R Z7077 u13 13) u77 77) u118 118),(R u96 Z1445 96)⟩⟩,⟨⟨Z258,(R (R Z1974 u101 101) u118 118),Z3863,(R (R (R (R Z7482 u13 13) u77 77) u118 118) u125 125)⟩,⟨Z580,(R u112 Z2273 112),Z5624,Z580⟩,⟨(R u21 Z1160 21),(R u119 Z2833 119),(R (R Z6324 u13 13) u77 77),(R u21 Z1160 21)⟩,⟨(R u32 Z1573 32),Z3395,(R (R (R Z7301 u13 13) u77 77) u116 116),(R u32 Z1573 32)⟩⟩,⟨⟨Z342,(R u112 Z2065 112),Z4900,Z342⟩,⟨Z743,(R u48 Z2364 48),Z5750,Z743⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u51 Z3017 51),(R Z6572 u101 101),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1652 96),Z3496,(R (R Z7413 u13 13) u77 77),(R u96 Z1652 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11478 ok11478)
