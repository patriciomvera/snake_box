import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s25248 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7379400270195359711248) (lf 2113540) (lf 2113540)) (node (lf 11342766217) (lf 88520215658510) (lf 11342766217) (lf 11342766217)) (node (lf 113813078204559) (lf 1107975677817045006) (lf 113813078204559) (lf 113813078204559)) (lf 69827109511255)) (node (node (lf 95117487743109) (lf 6862999529118679597084) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686353) (lf 1071945232335880218) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748167) (lf 134151425671190) (lf 119311441748167) (lf 119311441748167)) (lf 140204578889967)) (node (node (lf 1252047979033116695) (lf 9371765736944066543656) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819325083) (lf 945866983227408458) (lf 12819325083) (lf 12819325083)) (node (lf 138003407790235) (lf 115459727441970) (lf 138003407790235) (lf 138003407790235)) (lf 3162407)) (node (node (lf 990895282853224588) (lf 9371927886321861476428) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 630857) (lf 9224119709167897591816) (lf 630857) (lf 630857)) (node (lf 2105553) (lf 16509747250) (lf 2105553) (lf 2105553)) (lf 3260783))) (node (node (node (lf 11074084997) (lf 9371873810140984098832) (lf 11074084997) (lf 11074084997)) (node (lf 128654538801290) (lf 141303619895310) (lf 128654538801290) (lf 128654538801290)) (node (lf 7583965257) (lf 137448483930126) (lf 7583965257) (lf 7583965257)) (lf 1117028513516011702)) (node (node (lf 1215997190170869775) (lf 9371864809538799108124) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1499191) (lf 137449960644730) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 111060741341206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105585)) (node (node (lf 13745439023113) (lf 9150512897748741242926) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058221) (lf 1157562557281550418) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 134153975922762) (lf 14832853197) (lf 14832853197)) (lf 3309875)) (node (node (lf 105014032031887) (lf 9298140915524447191126) (lf 105014032031887) (lf 105014032031887)) (node (lf 113263121064130) (lf 891789696731086860) (lf 113263121064130) (lf 113263121064130)) (node (lf 16846282987) (lf 9224480031222948347974) (lf 16846282987) (lf 16846282987)) (lf 3375481))) (node (node (node (lf 92919001325701) (lf 7527091320773662916632) (lf 92919001325701) (lf 92919001325701)) (node (lf 11142328850567662002190) (lf 141304022384660) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 185823505596499) (lf 91262820859924) (lf 185823505596499) (lf 185823505596499)) (lf 68727731871803)) (node (node (lf 26939175837705) (lf 7379508364282998194206) (lf 26939175837705) (lf 26939175837705)) (node (lf 855785096552431766) (lf 1107976778603741222) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14564368585) (lf 909817295017689114) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 1270046982769180699) (lf 8855364996966898057270) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325103) (lf 1157562559697469558) (lf 12819325103) (lf 12819325103)) (node (lf 8523604047) (lf 1126035157779693686) (lf 8523604047) (lf 8523604047)) (lf 3211591)) (node (node (lf 1319065) (lf 725157614459142152) (lf 1319065) (lf 1319065)) (node (lf 181425459003467) (lf 11007000588) (lf 181425459003467) (lf 181425459003467)) (node (lf 132507191861423) (lf 137454926381166) (lf 132507191861423) (lf 132507191861423)) (lf 3473789))) (node (node (node (lf 10403045515) (lf 7600770212876601507868) (lf 10403045515) (lf 10403045515)) (node (lf 3288719377) (lf 1107974029086474262) (lf 3288719377) (lf 3288719377)) (node (lf 134705007206611) (lf 1998868) (lf 134705007206611) (lf 134705007206611)) (lf 1711438235534573660)) (node (node (lf 46731190542357) (lf 9150422816960100646942) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 137449758998578) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 130852219371546) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 9371864826031473524794) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564833) (lf 738672811387830280) (lf 1564833) (lf 1564833)) (node (lf 761945) (lf 9224317884044176670758) (lf 761945) (lf 761945)) (lf 3342675)) (node (node (lf 161631833538599) (lf 88520081440780) (lf 161631833538599) (lf 161631833538599)) (node (lf 1695823) (lf 135249326424076) (lf 1695823) (lf 1695823)) (lf 16443662547) (lf 1144021519950659638)))) (node (node (node (node (lf 1204363) (lf 6862900443329807499280) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 1157516373229092878) (lf 12416524453) (lf 12416524453)) (node (lf 131405532684431) (lf 9076545759876487626766) (lf 131405532684431) (lf 131405532684431)) (lf 1684415537923154006)) (node (node (lf 95118293049477) (lf 7379517370382741323804) (lf 95118293049477) (lf 95118293049477)) (node (lf 168229171789875) (lf 1157560354500165658) (lf 168229171789875) (lf 168229171789875)) (node (lf 122609976631495) (lf 7748380190965030502422) (lf 122609976631495) (lf 122609976631495)) (lf 9445881521099734106302)) (node (node (lf 118208171548823) (lf 8043618180232095678508) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004373065261210) (lf 1071967772794011722) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029609626) (lf 135250937036850) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 52228882915351) (lf 8043744299713359953998) (lf 52228882915351) (lf 52228882915351)) (node (lf 630789) (lf 111059801817096) (lf 630789) (lf 630789)) (node (lf 1925315) (lf 111063962566726) (lf 1925315) (lf 1925315)) (lf 3375473))) (node (node (node (lf 22541129293829) (lf 6862891440528599253016) (lf 22541129293829) (lf 22541129293829)) (node (lf 164930771066892) (lf 141297579147284) (lf 164930771066892) (lf 164930771066892)) (node (lf 14027448521) (lf 10066509844) (lf 14027448521) (lf 14027448521)) (lf 13872528070710259286072)) (node (node (lf 113811198713999) (lf 8855419025868775440412) (lf 113811198713999) (lf 113811198713999)) (node (lf 65424633258023) (lf 891803996489564198) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 115458787917846) (lf 8120901719) (lf 8120901719)) (lf 3227907)) (node (node (lf 119307280507017) (lf 8855419035764380090414) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091053) (lf 1999009) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 1071972171041849426) (lf 16980353237) (lf 16980353237)) (lf 3359031)) (node (node (lf 122608365592719) (lf 9372081014206750490710) (lf 122608365592719) (lf 122608365592719)) (node (lf 4899528713) (lf 1107962482066096140) (lf 4899528713) (lf 4899528713)) (node (lf 2056427) (lf 135253487173706) (lf 2056427) (lf 2056427)) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 8043618169236979400728) (lf 110511187435657) (lf 110511187435657)) (node (lf 131403519221927) (lf 88520752775190) (lf 131403519221927) (lf 131403519221927)) (node (lf 133605361377491) (lf 1107976775717404692) (lf 133605361377491) (lf 133605361377491)) (lf 1702429936633724986)) (node (node (lf 82209907429036952849055752) (lf 7896026205547059920926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 1157562554328760358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 134151425703962) (lf 14564270233) (lf 14564270233)) (lf 3211535)) (node (node (lf 87421711769747) (lf 9371900852629469298742) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292319) (lf 7453115184498247565320) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 7748524314949199642662) (lf 14967070927) (lf 14967070927)) (lf 3342663)) (node (node (lf 99517145063557) (lf 725164211529007112) (lf 99517145063557) (lf 99517145063557)) (node (lf 8634004080183119200394) (lf 91268860657676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1144046262788374702) (lf 9224480053213180903534) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3383707))) (node (node (node (lf 13624369291) (lf 8855148809891132719132) (lf 13624369291) (lf 13624369291)) (node (lf 3288670225) (lf 90170759266330) (lf 3288670225) (lf 3288670225)) (node (lf 134155184283858) (lf 137455329034260) (lf 134155184283858) (lf 134155184283858)) (lf 139105067245789)) (node (node (lf 46732801187861) (lf 7822338308443889827870) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 945864784204152902) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139083) (lf 1108019659087462426) (lf 138003542139083) (lf 138003542139083)) (lf 3424537)) (node (node (lf 8043618172539877081226) (lf 9371873833230728282170) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548449) (lf 84671522357256) (lf 1548449) (lf 1548449)) (node (lf 1827037) (lf 137450094542886) (lf 1827037) (lf 1827037)) (lf 3473751)) (node (node (lf 12215189671) (lf 725164211797442572) (lf 12215189671) (lf 12215189671)) (node (lf 43435743043599) (lf 9529622542) (lf 43435743043599) (lf 43435743043599)) (lf 1126035163149394130) (lf 981897981551394894)))) (node (node (node (node (lf 1089541) (lf 8043492064049366286352) (lf 1089541) (lf 1089541)) (node (lf 6789194545579406164104) (lf 909815644944941070) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781587041621250719886) (lf 108861181181966) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 140204444672215)) (node (node (lf 7527046280383705464964) (lf 7600896313666168111132) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538661834773) (lf 111061681315914) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116164759) (lf 9224119716864478986262) (lf 135804116164759) (lf 135804116164759)) (lf 2105473)) (node (node (lf 118209782145171) (lf 9372026947921477763116) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107771) (lf 1157560357721391178) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 13288898630) (lf 6241869909) (lf 6241869909)) (lf 3457321)) (node (node (lf 34636696838159) (lf 9371909873022863589454) (lf 34636696838159) (lf 34636696838159)) (node (lf 47834058006599) (lf 135249057988616) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081577) (lf 9224281872839343685702) (lf 16712081577) (lf 16712081577)) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 7895909108658213191704) (lf 40134926016521) (lf 40134926016521)) (node (lf 12684992677) (lf 108862456250388) (lf 12684992677) (lf 12684992677)) (node (lf 16174948557) (lf 108862657576980) (lf 16174948557) (lf 16174948557)) (lf 136905775554745)) (node (node (lf 927837190414786698) (lf 9372026939125384740892) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 93696104730989123407757334) (lf 945847192018108454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 137449020801046) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 972878685320454294) (lf 7822320306140008218676) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341791) (lf 16778535034) (lf 4228341791) (lf 4228341791)) (node (lf 16980353181) (lf 15973253230) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 8191210140627843072142) (lf 9372081028500401651824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 119310502125705) (lf 8781325796003048243212) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574767) (lf 1126034060818202698) (lf 69826572574767) (lf 69826572574767)) (lf 3219847))) (node (node (node (lf 900803498022609028) (lf 9371864807339775852568) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819226767) (lf 1157536164975558678) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 130849266090004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 138004481663163)) (node (node (lf 7674638256168252850316) (lf 9371765731446508404766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 115459526115378) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978075) (lf 7748380193164053757978) (lf 67626206978075) (lf 67626206978075)) (lf 3457297)) (node (node (lf 120407060603027) (lf 9150566945342316298294) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 738668413341253640) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 9224263840848648126502) (lf 17114587351) (lf 17114587351)) (lf 3293515)) (node (node (lf 98967322140804) (lf 891801246032773128) (lf 98967322140804) (lf 98967322140804)) (node (lf 5167996941) (lf 1071933684510507020) (lf 5167996941) (lf 5167996941)) (lf 1657395039200722992) (lf 878288799225069596))) (node (node (node (lf 24740957921293) (lf 7379454319987958022172) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 891801247240732698) (lf 11879702697) (lf 11879702697)) (node (lf 65426915254343) (lf 1098962981540282390) (lf 65426915254343) (lf 65426915254343)) (lf 1153060609606779068)) (node (node (lf 10182981059645553156100) (lf 8043735266125826129950) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 67624059232283) (lf 1071965573770756166) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003676356819) (lf 945847192219435046) (lf 138003676356819) (lf 138003676356819)) (lf 3277083)) (node (node (lf 85837127663781805736280076) (lf 9371909862027747311674) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 945846090828759048) (lf 2105529) (lf 2105529)) (node (lf 1826977) (lf 13288128562) (lf 1826977) (lf 1826977)) (lf 3408225)) (node (node (lf 1333096279248805896) (lf 88520081686540) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 100949364644900102929432590) (lf 738675010813771790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104933028021) (lf 1144046259834699888)))) (node (node (node (node (lf 1409392645) (lf 9371765723749927010320) (lf 1409392645) (lf 1409392645)) (node (lf 15772115119) (lf 10805690382) (lf 15772115119) (lf 15772115119)) (node (lf 5436465225) (lf 1098989369282871310) (lf 5436465225) (lf 5436465225)) (lf 135805995245751)) (node (node (lf 1171471) (lf 9150422815860589019164) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 141303217422446) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 108861718052886) (lf 135804116066455) (lf 135804116066455)) (lf 1056881)) (node (node (lf 963870386017198226) (lf 9297996778346138517550) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107741) (lf 1157555960211685458) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1126008769500627014) (lf 6241820701) (lf 6241820701)) (lf 3359023)) (node (node (lf 86441664369572614550765582) (lf 9372062995410194464846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 179226167279687) (lf 78074720927756) (lf 179226167279687) (lf 179226167279687)) (node (lf 16644964520) (lf 135253218738246) (lf 16644964520) (lf 16644964520)) (lf 3252619))) (node (node (node (lf 9740205152083657170948) (lf 8043492068447412797464) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103915460010125) (lf 2105364) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 130852890460180) (lf 1728595) (lf 1728595)) (lf 9445854497302812229816)) (node (node (lf 9346855575561) (lf 8043537107742221467678) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 1071947981584711718) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 9224480004834669281302) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 32437673631771) (lf 9297996782744185028662) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228243487) (lf 1157562559160598638) (lf 4228243487) (lf 4228243487)) (node (lf 6376087583) (lf 1108016361223667822) (lf 6376087583) (lf 6376087583)) (lf 3522881)) (node (node (lf 270361) (lf 2105377) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 84671790792716) (lf 1663051) (lf 1663051)) (node (lf 1648386740299874350) (lf 135254024044626) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3375485))) (node (node (node (lf 9597722763) (lf 6641539521041959993372) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 17248206870) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 13556596756) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026)) (node (node (lf 14161207443) (lf 7822257243650597011486) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 16375881778) (lf 8120639513) (lf 8120639513)) (node (lf 67626072694859) (lf 10335174682) (lf 67626072694859) (lf 67626072694859)) (lf 3277077)) (node (node (lf 120407194820747) (lf 9298276005921082507318) (lf 120407194820747) (lf 120407194820747)) (node (lf 96718788214909369626001440) (lf 90169080446984) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 9224281855247157641254) (lf 17114587295) (lf 17114587295)) (lf 3195219)) (node (node (lf 1324087980348211239) (lf 1071945231127920648) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114362968260748) (lf 111060070252556) (lf 114362968260748) (lf 114362968260748)) (lf 16175194289) (lf 878304192522305566))) (node (node (node (lf 9887797112474236461060) (lf 6862972507520915324956) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879686289) (lf 945844442769276954) (lf 11879686289) (lf 11879686289)) (node (lf 65427317907527) (lf 909817294749253654) (lf 65427317907527) (lf 65427317907527)) (lf 69827243728959)) (node (node (lf 47832447000599) (lf 9298140884738121613342) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751533025091610) (lf 1107994370789785670) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356763) (lf 1107976778805067814) (lf 138003676356763) (lf 138003676356763)) (lf 3490077)) (node (node (lf 121508719730843) (lf 9371927876426256826426) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445588753034933305504) (lf 1125990075923906568) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810593) (lf 1126010965704917042) (lf 1810593) (lf 1810593)) (lf 3514795)) (node (node (lf 11342766245) (lf 10805673996) (lf 11342766245) (lf 11342766245)) (node (lf 114912858267791) (lf 945846091231412238) (lf 114912858267791) (lf 114912858267791)) (lf 1117027414004367540) (lf 7526956208386795044880))))) (node (node (node (node (node (lf 1138821) (lf 7822122127965194256400) (lf 1138821) (lf 1138821)) (node (lf 97318121808009) (lf 141296773791758) (lf 97318121808009) (lf 97318121808009)) (node (lf 122609439694991) (lf 1125990076326559758) (lf 122609439694991) (lf 122609439694991)) (lf 69827109511223)) (node (node (lf 112709673787525) (lf 7379508363183486566428) (lf 112709673787525) (lf 112709673787525)) (node (lf 32439284441139) (lf 1157555956453589018) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 1107975678353915926) (lf 135804250415303) (lf 135804250415303)) (lf 140204578889919)) (node (node (lf 87421443301523) (lf 8043618178033072422952) (lf 87421443301523) (lf 87421443301523)) (node (lf 16845889723) (lf 1157540566511796298) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956933029675210) (lf 1343538) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559)) (node (node (lf 1302559) (lf 9372026965513663807564) (lf 1302559) (lf 1302559)) (node (lf 696393) (lf 909801896485994504) (lf 696393) (lf 696393)) (node (lf 1712289) (lf 16778215474) (lf 1712289) (lf 1712289)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 9372026932528314974224) (lf 11074117765) (lf 11074117765)) (node (lf 128655344107658) (lf 1157560353694859278) (lf 128655344107658) (lf 128655344107658)) (node (lf 5436416017) (lf 1126034056791670798) (lf 5436416017) (lf 5436416017)) (lf 1144050661371592886)) (node (node (lf 1216014782356914191) (lf 8043708243428550230044) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 31339772796967) (lf 141304022728826) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 8781559988681230073878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3162371)) (node (node (lf 84628054252200188107210772) (lf 9298086850338686091310) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058205) (lf 15972810785) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 1107996570014367818) (lf 16980353243) (lf 16980353243)) (lf 3326259)) (node (node (lf 122606218076303) (lf 9371927891819419615318) (lf 122606218076303) (lf 122606218076303)) (node (lf 117661167575234) (lf 909804095509004300) (lf 117661167575234) (lf 117661167575234)) (node (lf 16040943819) (lf 115462277578826) (lf 16040943819) (lf 16040943819)) (lf 3408249))) (node (node (node (lf 110511187370117) (lf 7896026202248525037592) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702695) (lf 141298251251734) (lf 11879702695) (lf 11879702695)) (node (lf 120410953392339) (lf 11140382740) (lf 120410953392339) (lf 120410953392339)) (lf 69827243499579)) (node (node (lf 82209907356971112272592904) (lf 7822230222052832739358) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107989974287311014) (lf 1157560355305472038) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16711885013) (lf 945846092036718618) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 1270064574955225115) (lf 9150512902146787754038) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325087) (lf 630578715964833800) (lf 12819325087) (lf 12819325087)) (node (lf 6375989279) (lf 11140481062) (lf 6375989279) (lf 6375989279)) (lf 3227975)) (node (node (lf 1319057) (lf 88519813005320) (lf 1319057) (lf 1319057)) (node (lf 181425459019851) (lf 1071946880663797772) (lf 181425459019851) (lf 181425459019851)) (node (lf 140203773485263) (lf 16510779510) (lf 140203773485263) (lf 140203773485263)) (lf 3506557))) (node (node (node (lf 1171595) (lf 7822131141761518780444) (lf 1171595) (lf 1171595)) (node (lf 7583703087) (lf 1157560354231730198) (lf 7583703087) (lf 7583703087)) (node (lf 120960776315090) (lf 16509747220) (lf 120960776315090) (lf 120960776315090)) (lf 14020102025499227422780)) (node (node (lf 29138736029701) (lf 9297996769550045495326) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416622761) (lf 141304022384690) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 16375824410) (lf 121510733439179) (lf 121510733439179)) (lf 3293463)) (node (node (lf 8043618172539944263826) (lf 7896134307331279798330) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 2105535) (lf 82472499068936) (lf 2105535) (lf 2105535)) (node (lf 1056857) (lf 130853024677926) (lf 1056857) (lf 1056857)) (lf 3391829)) (node (node (lf 100617059377319) (lf 141296639574028) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 137448349712396) (lf 44535523139655) (lf 44535523139655)) (lf 16846348531) (lf 981891933633462330)))) (node (node (node (node (lf 1597579) (lf 7379409277394614468624) (lf 1597579) (lf 1597579)) (node (lf 11342749833) (lf 88520215904270) (lf 11342749833) (lf 11342749833)) (node (lf 131406606491791) (lf 9224119712466432475150) (lf 131406606491791) (lf 131406606491791)) (lf 1684412239320891446)) (node (node (lf 112711552966797) (lf 7896026204447548293148) (lf 112711552966797) (lf 112711552966797)) (node (lf 168229171806259) (lf 1157562553523453978) (lf 168229171806259) (lf 168229171806259)) (node (lf 135804653068499) (lf 91269531746326) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099733975230)) (node (node (lf 118209782161559) (lf 9371864818334892130348) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548349) (lf 1157555959674814538) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 137449960325170) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326247)) (node (node (lf 34636696870927) (lf 8855401038958056620110) (lf 34636696870927) (lf 34636696870927)) (node (lf 696325) (lf 115457848393736) (lf 696325) (lf 696325)) (node (lf 1990851) (lf 8781560015069509140550) (lf 1990851) (lf 1990851)) (lf 3408241))) (node (node (node (lf 22541666164741) (lf 7379400274593406222360) (lf 22541666164741) (lf 22541666164741)) (node (lf 1351112876781576204) (lf 11007172628) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 16174948559) (lf 10334978068) (lf 16174948559) (lf 16174948559)) (lf 13872528070710259286072)) (node (node (lf 113811198828687) (lf 9150566931048665137180) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258007) (lf 1157533967026012198) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401625) (lf 130851950936086) (lf 5973401625) (lf 5973401625)) (lf 3260675)) (node (node (lf 119309428007049) (lf 9371927869829187059758) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091037) (lf 2105588) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 134154512793682) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 8191075032088930599054) (lf 9298239996915272777818) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027399367) (lf 1125976880844013580) (lf 14027399367) (lf 14027399367)) (node (lf 1925323) (lf 137452510462026) (lf 1925323) (lf 1925323)) (lf 3506553))) (node (node (node (lf 110512261177481) (lf 7822320290746845429784) (lf 110512261177481) (lf 110512261177481)) (node (lf 12819226791) (lf 141297310908438) (lf 12819226791) (lf 12819226791)) (node (lf 120410953375891) (lf 1125991174495322132) (lf 120410953375891) (lf 120410953375891)) (lf 140204713140459)) (node (node (lf 79724190736521) (lf 8043600158137004769310) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220062870) (lf 108862456250418) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711884953) (lf 1107975678622351386) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 102815008792731) (lf 8855401025763917086774) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 76974940848136) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 108862791794726) (lf 17114587355) (lf 17114587355)) (lf 3195211)) (node (node (lf 99517413499013) (lf 90170759118856) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634058123378647646346) (lf 9076545758776975998988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1080995317913600174) (lf 3473791))) (node (node (node (lf 1663115) (lf 9150296715071022415900) (lf 1663115) (lf 1663115)) (node (lf 7583703081) (lf 747686059164614682) (lf 7583703081) (lf 7583703081)) (node (lf 134155184308437) (lf 1126035154961088532) (lf 134155184308437) (lf 134155184308437)) (lf 139105067245757)) (node (node (lf 10182836931263069331460) (lf 9371864810638310735902) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16711622825) (lf 1157540566243360838) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 91270471368742) (lf 121510733373595) (lf 121510733373595)) (lf 3473689)) (node (node (lf 1286173) (lf 8043735281518988918842) (lf 1286173) (lf 1286173)) (node (lf 2105533) (lf 747687707224096776) (lf 2105533) (lf 2105533)) (node (lf 1827033) (lf 1108019659892768806) (lf 1827033) (lf 1827033)) (lf 3391835)) (node (node (lf 12215238823) (lf 90170759151628) (lf 12215238823) (lf 12215238823)) (node (lf 61028197556239) (lf 1107963581577723918) (lf 61028197556239) (lf 61028197556239)) (lf 139104664576213) (lf 1135020368882270286)))) (node (node (node (node (lf 872488965) (lf 9371720687753653223440) (lf 872488965) (lf 872488965)) (node (lf 12550791341) (lf 1157536164438687758) (lf 12550791341) (lf 12550791341)) (node (lf 8781650092566125297806) (lf 9076689875064563744782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140204444672183)) (node (node (lf 7527046286980976582794) (lf 7822257242551085383708) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1387141674337476658) (lf 115459728089170) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 135804653068487) (lf 909809593067388950) (lf 135804653068487) (lf 135804653068487)) (lf 1056895)) (node (node (lf 118209782210711) (lf 9372080991117006307372) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 1157562556744679498) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 1071965573972082758) (lf 6241869901) (lf 6241869901)) (lf 3375405)) (node (node (lf 86441664234464075638292494) (lf 8855419053356566134862) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1468220762757857351) (lf 137448081276936) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16174882985) (lf 115462009143366) (lf 16174882985) (lf 16174882985)) (lf 3506545))) (node (node (node (lf 9740061028098951421956) (lf 8043483061248158040088) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11611185293) (lf 111061479538708) (lf 11611185293) (lf 11611185293)) (node (lf 16174948553) (lf 111061680865300) (lf 16174948553) (lf 16174948553)) (lf 16712130745)) (node (node (lf 927837191354318991) (lf 9372080982320913285148) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 101717107859607) (lf 1157540564095877158) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1099009161029337110) (lf 8120901705) (lf 8120901705)) (lf 3326211)) (node (node (lf 7969822190145161576584) (lf 9371864822732938641460) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341883) (lf 17249026170) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 1999012) (lf 6376087639) (lf 6376087639)) (lf 3440961)) (node (node (lf 1318945) (lf 9372081032898448162936) (lf 1318945) (lf 1318945)) (node (lf 13490512009) (lf 9224047653772882788364) (lf 13490512009) (lf 13490512009)) (node (lf 62129856700463) (lf 9224480033421971603530) (lf 62129856700463) (lf 62129856700463)) (lf 3244411))) (node (node (node (lf 900812294115631236) (lf 9372026936926361485336) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16040583343) (lf 945844442500841494) (lf 16040583343) (lf 16040583343)) (node (lf 8929188018558074372242) (lf 137447141163028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9372081034555501134042)) (node (node (lf 7674638256168252850312) (lf 7379535385880762466334) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 1318962) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905947) (lf 91269800181786) (lf 52232909905947) (lf 52232909905947)) (lf 3490065)) (node (node (lf 102814874558603) (lf 9298140897932261146678) (lf 102814874558603) (lf 102814874558603)) (node (lf 516153) (lf 78074452492296) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 7748542329347709157414) (lf 14967038111) (lf 14967038111)) (lf 3342667)) (node (node (lf 98967590576260) (lf 909815644542287880) (lf 98967590576260) (lf 98967590576260)) (node (lf 114912724082829) (lf 1125976880844259340) (lf 114912724082829) (lf 114912724082829)) (lf 13577380161132323012656) (lf 878304192388087836))) (node (node (node (lf 42333143965709) (lf 8043555121041219354652) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 1157533966220705818) (lf 11879702673) (lf 11879702673)) (node (lf 65426781003847) (lf 747687708163620886) (lf 65426781003847) (lf 65426781003847)) (lf 1153060609204125884)) (node (node (lf 1237015) (lf 8043744273325080887326) (lf 1237015) (lf 1237015)) (node (lf 67624193450035) (lf 1157555959406379078) (lf 67624193450035) (lf 67624193450035)) (node (lf 122610245066907) (lf 11141414950) (lf 122610245066907) (lf 122610245066907)) (lf 3293467)) (node (node (lf 85837127663781805736230924) (lf 8855419042361449857082) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 11006967816) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 1107994367903711282) (lf 1810649) (lf 1810649)) (lf 3440993)) (node (node (lf 97318121824421) (lf 891801246301208588) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912858300615) (lf 747687707626749966) (lf 114912858300615) (lf 114912858300615)) (lf 136905641074869) (lf 1144052856904466556)))) (node (node (node (node (lf 106501) (lf 8043618164838932889616) (lf 106501) (lf 106501)) (node (lf 15772115083) (lf 1071945231530573838) (lf 15772115083) (lf 15772115083)) (node (lf 7583965263) (lf 130851414065166) (lf 7583965263) (lf 7583965263)) (lf 140204310192311)) (node (node (lf 25840603766799) (lf 9297996768450533867548) (lf 25840603766799) (lf 25840603766799)) (node (lf 103366442524836) (lf 16375906465) (lf 103366442524836) (lf 103366442524836)) (node (lf 9076798002144061571270) (lf 8781541974282720559126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105599)) (node (node (lf 963870386419859607) (lf 9371783754641110941742) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685107381) (lf 134154512769106) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 945866983428735050) (lf 8389369933) (lf 8389369933)) (lf 3195187)) (node (node (lf 87421577519247) (lf 9372081009808703979598) (lf 87421577519247) (lf 87421577519247)) (node (lf 179226167328839) (lf 90169348882444) (lf 179226167328839) (lf 179226167328839)) (node (lf 16107765928) (lf 137452242026566) (lf 16107765928) (lf 16107765928)) (lf 3277175))) (node (node (node (lf 84122371432581) (lf 7379454317788934766616) (lf 84122371432581) (lf 84122371432581)) (node (lf 846773498580074636) (lf 16375881748) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 50033618231379) (lf 16375906324) (lf 50033618231379) (lf 50033618231379)) (lf 2056315)) (node (node (lf 26939175854093) (lf 7527046288075924013086) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802505322663) (lf 1157555957258895398) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384969) (lf 747687708432056346) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 50029859676187) (lf 9371864823832450269238) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341871) (lf 135256306098294) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 1126030759733182574) (lf 6376054863) (lf 6376054863)) (lf 3547567)) (node (node (lf 270353) (lf 137449759055994) (lf 270353) (lf 270353)) (node (lf 50033081294923) (lf 747687707492532236) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090799) (lf 137453047332946) (lf 132507192090799) (lf 132507192090799)) (lf 3391869))) (node (node (node (lf 10403029131) (lf 6862900449926877265948) (lf 10403029131) (lf 10403029131)) (node (lf 131404458745999) (lf 1157555956185153558) (lf 131404458745999) (lf 131404458745999)) (node (lf 5704933397) (lf 1126010965704917012) (lf 5704933397) (lf 5704933397)) (lf 9298289549712696230074)) (node (node (lf 14161240211) (lf 7896044219945569435678) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 17248976946) (lf 12416639157) (lf 12416639157)) (node (lf 50033349713947) (lf 108861986488346) (lf 50033349713947) (lf 50033349713947)) (lf 3293461)) (node (node (lf 120409073901723) (lf 9372062982216054931510) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 9126969352) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 115459861659686) (lf 778333) (lf 778333)) (lf 3227987)) (node (node (lf 1324087980348211239) (lf 134151224229896) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 990906280989769868) (lf 115458116829196) (lf 990906280989769868) (lf 990906280989769868)) (lf 1153054011731607728) (lf 981891931754414110))) (node (node (node (lf 9887797121270329483268) (lf 7379481341585722294300) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 1157540563290570778) (lf 16174686381) (lf 16174686381)) (node (lf 65426780905495) (lf 945846091768283158) (lf 65426780905495) (lf 65426780905495)) (lf 69826975227999)) (node (node (lf 47832447049751) (lf 9371927861033094037534) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107355) (lf 1157560357452955718) (lf 12685107355) (lf 12685107355)) (node (lf 138003407855819) (lf 1125991177314582566) (lf 138003407855819) (lf 138003407855819)) (lf 3359007)) (node (node (lf 846764701413228684) (lf 9372026955618059157562) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630403) (lf 91268592222216) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 14093533234) (lf 1777873) (lf 1777873)) (lf 3539297)) (node (node (lf 11879653543) (lf 17248124940) (lf 11879653543) (lf 11879653543)) (node (lf 131405666967695) (lf 11007016974) (lf 131405666967695) (lf 131405666967695)) (lf 1135041812513849524) (lf 7895891089861657165840))))) (node (node (node (node (node (lf 1204357) (lf 8043483056850111528976) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 1157507577135939598) (lf 11879653541) (lf 11879653541)) (node (lf 131405532717199) (lf 91268994875406) (lf 131405532717199) (lf 131405532717199)) (lf 66528440148023)) (node (node (lf 95118293082253) (lf 7822230220953321111580) (lf 95118293082253) (lf 95118293082253)) (node (lf 1378133375436881971) (lf 134151224377370) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 119311441649815) (lf 1125990076863430678) (lf 119311441649815) (lf 119311441649815)) (lf 140204578824383)) (node (node (lf 100615582834835) (lf 7822320299542938452008) (lf 100615582834835) (lf 100615582834835)) (node (lf 138001528610971) (lf 13557309514) (lf 138001528610971) (lf 138001528610971)) (node (lf 8191345281055680184474) (lf 130852890460210) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227943)) (node (node (lf 17044242358287) (lf 9372062994310682837068) (lf 17044242358287) (lf 17044242358287)) (node (lf 598021) (lf 9127215112) (lf 598021) (lf 598021)) (node (lf 9445732885817342951584) (lf 1126030756914511922) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309935))) (node (node (node (lf 90169349832837) (lf 9372080975723843518480) (lf 90169349832837) (lf 90169349832837)) (node (lf 128655344124042) (lf 1157562552718147598) (lf 128655344124042) (lf 128655344124042)) (node (lf 7583965201) (lf 9224480000436622770190) (lf 7583965201) (lf 7583965201)) (lf 1144050111280234678)) (node (node (lf 1216014783430656015) (lf 9371900838335818137628) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 65425170161715) (lf 91270270042150) (lf 65425170161715) (lf 65425170161715)) (node (lf 9076798001593970114710) (lf 9076707893861119770646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 84628054252200188107194376) (lf 9371873826633658515502) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 15972966510) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 1126010968523882570) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 105014031999119) (lf 9150666042126304673878) (lf 105014031999119) (lf 105014031999119)) (node (lf 117661570228418) (lf 9395404812) (lf 117661570228418) (lf 117661570228418)) (node (lf 1958123) (lf 130855440597066) (lf 1958123) (lf 1958123)) (lf 3424633))) (node (node (node (lf 110512261111941) (lf 8043600154838469885976) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702671) (lf 747686058896179222) (lf 11879702671) (lf 11879702671)) (node (lf 133605092925651) (lf 1071947978161569812) (lf 133605092925651) (lf 133605092925651)) (lf 13946306041455445753914)) (node (node (lf 82209907429036952849072140) (lf 8043591150937750011934) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287310998) (lf 1125991174495322145) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14564368537) (lf 11007115290) (lf 14564368537) (lf 14564368537)) (lf 3211529)) (node (node (lf 1270064576834273307) (lf 9298086854736732602422) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325179) (lf 738667313829609480) (lf 17114325179) (lf 17114325179)) (node (lf 8523603999) (lf 1125991174495420454) (lf 8523603999) (lf 8523603999)) (lf 3260743)) (node (node (lf 99517413531813) (lf 141296371138568) (lf 99517413531813) (lf 99517413531813)) (node (lf 129206509478091) (lf 1107975677682827276) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773255855) (lf 16779214970) (lf 140203773255855) (lf 140203773255855)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 7895918118056491204636) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 1125988427595989014) (lf 3288702993) (lf 3288702993)) (node (lf 1098999269854716114) (lf 16778215444) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 14020102025499227422780)) (node (node (lf 46732801155093) (lf 9371783745845017919518) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 909835987185123398) (lf 12416622745) (lf 12416622745)) (node (lf 138003542139091) (lf 135250265948186) (lf 138003542139091) (lf 138003542139091)) (lf 3326231)) (node (node (lf 8043618172539944263818) (lf 8043708259921224646714) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548473) (lf 9224047651573859532808) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 16375922726) (lf 729121) (lf 729121)) (lf 3424597)) (node (node (lf 100067236446375) (lf 725162012774154252) (lf 100067236446375) (lf 100067236446375)) (node (lf 44535523106831) (lf 9076870017950147264524) (lf 44535523106831) (lf 44535523106831)) (lf 16577880275) (lf 1144026468625399884)))) (node (node (node (node (lf 1597587) (lf 7526983229984559317008) (lf 1597587) (lf 1597587)) (node (lf 11879653513) (lf 141296774037518) (lf 11879653513) (lf 11879653513)) (node (lf 8781650092566125297862) (lf 9529868302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1684415537855774774)) (node (node (lf 6346382602072256233604) (lf 8043600157037493141532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1482805) (lf 91270472278054) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 8781397859094644441110) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099197104318)) (node (node (lf 100615985488019) (lf 9371900847131911159852) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124085) (lf 134153975898186) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956382669815962) (lf 909835987386449990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375401)) (node (node (lf 52228882915343) (lf 9150548944137946316878) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459212463857270788) (lf 130851011411976) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16242262210) (lf 1098989373040967750) (lf 16242262210) (lf 16242262210)) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 7526974227183351070744) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686309) (lf 10804936724) (lf 11879686309) (lf 11879686309)) (node (lf 14027448465) (lf 91270471270420) (lf 14027448465) (lf 14027448465)) (lf 1693423836756377656)) (node (node (lf 783713206245908618) (lf 9298140883638609985564) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 65424633159703) (lf 909818394999078950) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385289) (lf 16375791638) (lf 5973385289) (lf 5973385289)) (lf 3285391)) (node (node (lf 828750302635278472) (lf 9372026949020989390894) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341815) (lf 16510099574) (lf 4228341815) (lf 4228341815)) (node (lf 16980353229) (lf 1108000968060878930) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 9372026973210245202010) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614601) (lf 738672811656265740) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 1099009164518998090) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 8043681219631762702360) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745419407) (lf 891801246972297238) (lf 11745419407) (lf 11745419407)) (node (lf 133605361344659) (lf 111055640870932) (lf 133605361344659) (lf 133605361344659)) (lf 140204578660539)) (node (node (lf 114908697059465) (lf 8855256897381701435422) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 141300532297778) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 1125990077131866138) (lf 1794139) (lf 1794139)) (lf 3408145)) (node (node (lf 120407194837147) (lf 9298122883533751631926) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 1098955284019249160) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 1098987171870195750) (lf 14967070879) (lf 14967070879)) (lf 3244363)) (node (node (lf 98967590600869) (lf 747686057956655112) (lf 98967590600869) (lf 98967590600869)) (node (lf 8634058124478159274122) (lf 9224119711366920847372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144045712696787118) (lf 3506559))) (node (node (node (lf 1155085) (lf 9297870667660967264284) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 1157516374034399258) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 738675011350642710) (lf 1761367) (lf 1761367)) (lf 139105067049149)) (node (node (lf 10182981046451145187332) (lf 8043708244528061857822) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16711622809) (lf 13288874054) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139035) (lf 891803996690890790) (lf 138003542139035) (lf 138003542139035)) (lf 3490073)) (node (node (lf 15944730714125) (lf 8043744288718243676218) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515697) (lf 90169080692744) (lf 1515697) (lf 1515697)) (node (lf 1827025) (lf 1126034058402283558) (lf 1827025) (lf 1827025)) (lf 3318163)) (node (node (lf 1384489) (lf 141298251169804) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 738672811790483470) (lf 52232104501263) (lf 52232104501263)) (lf 139104664576181) (lf 1144027568137027662)))) (node (node (node (node (lf 1409359877) (lf 7379517363785671557136) (lf 1409359877) (lf 1409359877)) (node (lf 11745468555) (lf 945844441963970574) (lf 11745468555) (lf 11745468555)) (node (lf 8781650092566125265038) (lf 9224263827654508593166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 136905775308983)) (node (node (lf 7527046286980775231620) (lf 8043618171436002656284) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387141674337476628) (lf 1343649) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 122609976533143) (lf 10066739222) (lf 122609976533143) (lf 122609976533143)) (lf 1056893)) (node (node (lf 819742003801809042) (lf 7600878309163263246382) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107765) (lf 14094180434) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 134153707487302) (lf 8389369947) (lf 8389369947)) (lf 3391789)) (node (node (lf 86441664369572614550798358) (lf 9298140911126400680014) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1468220762757857351) (lf 1126034056389017608) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16711753897) (lf 130855172161606) (lf 16711753897) (lf 16711753897)) (lf 3539313))) (node (node (node (lf 9740205143287027277828) (lf 6862900447727854010392) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12684992653) (lf 115459526115348) (lf 12684992653) (lf 12684992653)) (node (lf 14027399313) (lf 115459727441940) (lf 14027399313) (lf 14027399313)) (lf 16712114393)) (node (node (lf 927837191354310794) (lf 6862945487022662680606) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 135802102669479) (lf 11141390374) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973286937) (lf 9224443976037650251798) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 972878685320454280) (lf 9372026952319524274228) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309023) (lf 141303620681838) (lf 4228309023) (lf 4228309023)) (node (lf 6376087631) (lf 16510124150) (lf 6376087631) (lf 6376087631)) (lf 3473729)) (node (node (lf 270367) (lf 88520216551438) (lf 270367) (lf 270367)) (node (lf 14564270217) (lf 738675010679554060) (lf 14564270217) (lf 14564270217)) (node (lf 69826438094895) (lf 130855977467986) (lf 69826438094895) (lf 69826438094895)) (lf 3277179))) (node (node (node (lf 900812294652502148) (lf 9372080980121890029592) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040452239) (lf 1157540563022135318) (lf 16040452239) (lf 16040452239)) (node (lf 8929206032956583854226) (lf 909835981346619412) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9372081034555501134010)) (node (node (lf 7674638256168252833928) (lf 7527109338470707314718) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 2105394) (lf 3825541145) (lf 3825541145)) (node (lf 52232909840411) (lf 8781397861293667696666) (lf 52232909840411) (lf 52232909840411)) (lf 3522833)) (node (node (lf 102815008776339) (lf 9150666024534118629430) (lf 102815008776339) (lf 102815008776339)) (node (lf 516145) (lf 1098956383530893320) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 111061815083046) (lf 17114587343) (lf 17114587343)) (lf 3457359)) (node (node (lf 1368103) (lf 945844441561317384) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 7453376395475658784780) (lf 121509793849485) (lf 121509793849485)) (lf 1657395039200477232) (lf 918841536836894748))) (node (node (node (lf 42334217707533) (lf 9371720694350722990108) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686383) (lf 909815645750247450) (lf 16174686383) (lf 16174686383)) (node (lf 47834326425623) (lf 90170020216854) (lf 47834326425623) (lf 47834326425623)) (lf 2089087)) (node (node (lf 30238650343447) (lf 8855419026968287068190) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624193450011) (lf 134153707462726) (lf 67624193450011) (lf 67624193450011)) (node (lf 138003676356811) (lf 1071947981786038310) (lf 138003676356811) (lf 138003676356811)) (lf 3391773)) (node (node (lf 103914386186381) (lf 9150566947541339553850) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 1071946880395362312) (lf 2105521) (lf 2105521)) (node (lf 1810641) (lf 13556596786) (lf 1810641) (lf 1810641)) (lf 3473761)) (node (node (lf 101716168335525) (lf 945844441829752844) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 90169483345934) (lf 114912858300559) (lf 114912858300559)) (lf 1135043461982863572) (lf 6715299469142098378768)))) (node (node (node (node (lf 172037) (lf 7822320286348798918672) (lf 172037) (lf 172037)) (node (lf 102266259734666) (lf 1157555955648282638) (lf 102266259734666) (lf 102266259734666)) (node (lf 5436465169) (lf 16375726094) (lf 5436465169) (lf 5436465169)) (lf 1144050661371822294)) (node (node (lf 43432789811215) (lf 9371783744745506291740) (lf 43432789811215) (lf 43432789811215)) (node (lf 134153036562613) (lf 17248977060) (lf 134153036562613) (lf 134153036562613)) (node (lf 8191327264458147414166) (lf 1098987170796453910) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105597)) (node (node (lf 963870386419851410) (lf 7896134300734210031662) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107373) (lf 1108000967859552338) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 13557334090) (lf 8389369885) (lf 8389369885)) (lf 3227955)) (node (node (lf 105014032031895) (lf 9372026969911710318676) (lf 105014032031895) (lf 105014032031895)) (node (lf 118211393167559) (lf 747674506507747340) (lf 118211393167559) (lf 118211393167559)) (node (lf 16644636840) (lf 1108019662040252486) (lf 16644636840) (lf 16644636840)) (lf 3309943))) (node (node (node (lf 92918464454789) (lf 7527046284777389129752) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 17248976916) (lf 1433647) (lf 1433647)) (node (lf 185823237144659) (lf 135250937036820) (lf 185823237144659) (lf 185823237144659)) (lf 69827377979483)) (node (node (lf 44531361898509) (lf 6862972508620426952734) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322647) (lf 134151559979046) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 90170288652314) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 50031738724379) (lf 7896134305132256542774) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341855) (lf 137455329353850) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 135256306122870) (lf 8523604055) (lf 8523604055)) (lf 3178821)) (node (node (lf 1319071) (lf 725156514947497992) (lf 1319071) (lf 1319071)) (node (lf 1486237360290627659) (lf 90169349128204) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140203907735759) (lf 16376512622) (lf 140203907735759) (lf 140203907735759)) (lf 3416479))) (node (node (node (lf 1155211) (lf 7379409283991684235292) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715618958) (lf 134151224344598) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544200349672429731860) (lf 14093533204) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 9372076526007534436538)) (node (node (lf 115459056910483) (lf 8043618172535514284062) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416639145) (lf 135250735710258) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694811) (lf 111061009776666) (lf 67626072694811) (lf 67626072694811)) (lf 3326229)) (node (node (lf 120409073868947) (lf 9372080996614564446262) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564857) (lf 1107960283042840584) (lf 1564857) (lf 1564857)) (node (lf 778329) (lf 1098993768940060710) (lf 778329) (lf 778329)) (lf 3277139)) (node (node (lf 161631296618535) (lf 141303619846152) (lf 161631296618535) (lf 161631296618535)) (node (lf 120960038027404) (lf 130851279847436) (lf 120960038027404) (lf 120960038027404)) (lf 16577896691) (lf 963877534855512118))) (node (node (node (lf 95117487743115) (lf 7822203199355556839452) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879653521) (lf 10805788698) (lf 11879653521) (lf 11879653521)) (node (lf 103367511432038939215151126) (lf 11007082518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 115457138711704186634616894)) (node (node (lf 1252030385236410391) (lf 9372026940224896368670) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16845873339) (lf 1126008769299300422) (lf 16845873339) (lf 16845873339)) (node (lf 120410684874907) (lf 108862657577010) (lf 120410684874907) (lf 120410684874907)) (lf 3408159)) (node (node (lf 990895282853224602) (lf 9372026963314640552008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663171) (lf 1098969577670623240) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 15972810802) (lf 2105561) (lf 2105561)) (lf 3211631)) (node (node (lf 101716168335497) (lf 134151224262668) (lf 101716168335497) (lf 101716168335497)) (node (lf 122609439695047) (lf 1071946880798015502) (lf 122609439695047) (lf 122609439695047)) (lf 1135043461982617780) (lf 5829873768000938803216))))) (node (node (node (node (node (lf 1597573) (lf 9371648630159615164432) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 725164211931660302) (lf 101716168319113) (lf 101716168319113)) (node (lf 122609439662223) (lf 1098969578073276430) (lf 122609439662223) (lf 122609439662223)) (lf 69826975031351)) (node (node (lf 112711552868493) (lf 6863008536317934354460) (lf 112711552868493) (lf 112711552868493)) (node (lf 168228903354419) (lf 1107974029354909722) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804250415255) (lf 7305658333195195957270) (lf 135804250415255) (lf 135804250415255)) (lf 9445881521099734106334)) (node (node (lf 118207768879251) (lf 9372026945722454507560) (lf 118207768879251) (lf 118207768879251)) (node (lf 16845856923) (lf 17248632906) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029675162) (lf 16375906354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 34636696870935) (lf 9372081008709192351820) (lf 34636696870935) (lf 34636696870935)) (node (lf 696397) (lf 108860778528776) (lf 696397) (lf 696397)) (node (lf 1990891) (lf 1126035154961088562) (lf 1990891) (lf 1990891)) (lf 3342703))) (node (node (node (lf 1122313) (lf 5829873772398985314328) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 88521021014036) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 90170019987476) (lf 14027448525) (lf 14027448525)) (lf 2039929)) (node (node (lf 1216014783430770703) (lf 8043744272225569259548) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 30239992635415) (lf 141298384650278) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 9224281846451064619030) (lf 5973401673) (lf 5973401673)) (lf 3219847)) (node (node (lf 101715094462601) (lf 9371909855430677545006) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 17248927854) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 14094205010) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 122606218043535) (lf 9372026971011221946454) (lf 122606218043535) (lf 122606218043535)) (node (lf 1646665) (lf 134149813993484) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 16376217674) (lf 16846250187) (lf 16846250187)) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 9371765728147973521432) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040468655) (lf 1157516373765963798) (lf 16040468655) (lf 16040468655)) (node (lf 118211795902611) (lf 134151558971412) (lf 118211795902611) (lf 118211795902611)) (lf 1702428837122097210)) (node (node (lf 82209907429036952849072136) (lf 6863008537417445982238) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107986675685179542) (lf 1125991177113255974) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711885001) (lf 1071946881603321882) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 1270064576834289691) (lf 9371873831031705026614) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819292335) (lf 6124949611188743929864) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 7453376409769309945894) (lf 14967070935) (lf 14967070935)) (lf 3293511)) (node (node (lf 95119098552453) (lf 725162012505718792) (lf 95119098552453) (lf 95119098552453)) (node (lf 8043708269824413548682) (lf 1125990076192342028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144046262788374734) (lf 137455463252086) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3359103))) (node (node (node (lf 1269899) (lf 8043492070646436053020) (lf 1269899) (lf 1269899)) (node (lf 7583703085) (lf 1157562553255018518) (lf 7583703085) (lf 7583703085)) (node (lf 134154915848402) (lf 135256305745940) (lf 134154915848402) (lf 134154915848402)) (lf 1711438235534327868)) (node (node (lf 29139004465157) (lf 8043681222930297585694) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622837) (lf 1157536168196784198) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 137449289236506) (lf 121510733439131) (lf 121510733439131)) (lf 3408153)) (node (node (lf 8043618171440365453450) (lf 9298086856935755857978) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548465) (lf 738675010411118600) (lf 1548465) (lf 1548465)) (node (lf 106390194915959185433296928) (lf 135251071254566) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3424599)) (node (node (lf 11678318759) (lf 1157507577001721868) (lf 11678318759) (lf 11678318759)) (node (lf 61028197556295) (lf 90169483100174) (lf 61028197556295) (lf 61028197556295)) (lf 16846315731) (lf 963883583041880142)))) (node (node (node (node (lf 106662426919044) (lf 7895918111459421437968) (lf 106662426919044) (lf 106662426919044)) (node (lf 12416524425) (lf 891801246435426318) (lf 12416524425) (lf 12416524425)) (node (lf 8191291231262545068174) (lf 134149948456974) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140204444672243)) (node (node (lf 7526974222789667537028) (lf 7527109337371195686940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 31339638579221) (lf 111061680865313) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 9076545764274534137878) (lf 118211661586583) (lf 118211661586583)) (lf 9445881518900173848766)) (node (node (lf 118208171532435) (lf 9298140892434703007788) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124061) (lf 1107996569813041226) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 945864784405479494) (lf 1810525) (lf 1810525)) (lf 3424553)) (node (node (lf 52231030431771) (lf 9298122896727891165262) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630279) (lf 16375676936) (lf 1630279) (lf 1630279)) (node (lf 16712081609) (lf 9076707920249398837318) (lf 16712081609) (lf 16712081609)) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 7822122132363240767512) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879686285) (lf 17247387668) (lf 11879686285) (lf 11879686285)) (node (lf 14027432137) (lf 11006263316) (lf 14027432137) (lf 14027432137)) (lf 16712130805)) (node (node (lf 927828394321764490) (lf 9371927859933582409756) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407855638) (lf 1157536166049300518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 135249997512726) (lf 8120901717) (lf 8120901717)) (lf 3293443)) (node (node (lf 972865490711134344) (lf 8043618184630142189620) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228341807) (lf 17248993398) (lf 4228341807) (lf 4228341807)) (node (lf 14832738461) (lf 1126015366570393682) (lf 14832738461) (lf 14832738461)) (lf 3375425)) (node (node (lf 8191210140627843104910) (lf 9372063014101892137072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14564270279) (lf 82472767504396) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574799) (lf 1108019662308687946) (lf 69826572574799) (lf 69826572574799)) (lf 3187075))) (node (node (node (lf 756688309946753156) (lf 7822338305145354944536) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16040452263) (lf 1157533965952270358) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056162730178) (lf 409620) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 138005018534075)) (node (node (lf 7674566190327676371080) (lf 9297978755151535980574) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 141300800766002) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 7453232287984164061210) (lf 67626206978123) (lf 67626206978123)) (lf 3440913)) (node (node (lf 102814874558611) (lf 9371909859828724056118) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 9076428662987640897544) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 9076689888258703278118) (lf 14967038159) (lf 14967038159)) (lf 3260747)) (node (node (lf 94569275629700) (lf 88519813251080) (lf 94569275629700) (lf 94569275629700)) (node (lf 1679437) (lf 9395650572) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 3539327))) (node (node (node (lf 15944059559941) (lf 9371657643955939688476) (lf 15944059559941) (lf 15944059559941)) (node (lf 11879702701) (lf 88521021210650) (lf 11879702701) (lf 11879702701)) (node (lf 65426915254355) (lf 84672461881366) (lf 65426915254355) (lf 65426915254355)) (lf 1153060609606975676)) (node (node (lf 10182981059645284720644) (lf 9371873817837565493278) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1531963) (lf 17248600134) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 909818395200405542) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 85837127663781805736280084) (lf 9298122885732774887482) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 909817293809729544) (lf 1515681) (lf 1515681)) (node (lf 2105567) (lf 9224480013630762303526) (lf 2105567) (lf 2105567)) (lf 3375457)) (node (node (lf 10920724719606218145800) (lf 747686058225090572) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 61028197523471) (lf 82472901722126) (lf 61028197523471) (lf 61028197523471)) (lf 139104933028053) (lf 963886881576763476)))) (node (node (node (node (lf 73733) (lf 7896026197850478526480) (lf 73733) (lf 73733)) (node (lf 15772115117) (lf 1157540562485264398) (lf 15772115117) (lf 15772115117)) (node (lf 8781650092016033906830) (lf 111060204470286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140204310421719)) (node (node (lf 7527046286980976582788) (lf 8855274910680699322396) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025317) (lf 2105508) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068439) (lf 1125982378402398230) (lf 135804653068439) (lf 135804653068439)) (lf 1056889)) (node (node (lf 963857191877664914) (lf 8043618181331607306286) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107757) (lf 17248698450) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 1107994370991112262) (lf 6241869853) (lf 6241869853)) (lf 3457325)) (node (node (lf 86441664369572614550798350) (lf 9371927887421373104206) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179225630408775) (lf 738668413609689100) (lf 179225630408775) (lf 179225630408775)) (node (lf 16644964552) (lf 16376184902) (lf 16644964552) (lf 16644964552)) (lf 3211639))) (node (node (node (lf 9740205152083120300036) (lf 7379409281792660979736) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 97318390243469) (lf 1318932) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948497) (lf 1343508) (lf 16174948497) (lf 16174948497)) (lf 16712114361)) (node (node (lf 1187857) (lf 7379454321087469649950) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 17248337958) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120901657) (lf 1126034057328541718) (lf 8120901657) (lf 8120901657)) (lf 3416479)) (node (node (lf 1269787) (lf 8043618185729653817398) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 1157560360137310318) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 16778559610) (lf 8523604059) (lf 8523604059)) (lf 3506497)) (node (node (lf 270365) (lf 141301337702433) (lf 270365) (lf 270365)) (node (lf 972891882211819656) (lf 6125012663782550487052) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1648379043718479918) (lf 16376283218) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3342715))) (node (node (node (lf 900812294652559497) (lf 6420178592157042720796) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 105015105872015) (lf 10805755926) (lf 105015105872015) (lf 105015105872015)) (node (lf 8929206034056095482002) (lf 13288128532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 9372081034555501002938)) (node (node (lf 10403111059) (lf 7600896314765679738910) (lf 10403111059) (lf 10403111059)) (node (lf 8120639529) (lf 141303216980018) (lf 8120639529) (lf 8120639529)) (node (lf 67626341195803) (lf 9224119719063502241818) (lf 67626341195803) (lf 67626341195803)) (lf 3178773)) (node (node (lf 120407194820755) (lf 9372026953419035902006) (lf 120407194820755) (lf 120407194820755)) (node (lf 466993) (lf 9076437670186895654920) (lf 466993) (lf 466993)) (node (lf 14966972575) (lf 9076707902657212792870) (lf 14966972575) (lf 14966972575)) (lf 3162451)) (node (node (lf 30239724216359) (lf 17248092168) (lf 30239724216359) (lf 30239724216359)) (node (lf 120960239378634) (lf 108861046964236) (lf 120960239378634) (lf 120960239378634)) (lf 16175194321) (lf 981891931620196380))) (node (node (node (lf 42334217805837) (lf 6715398554930970476572) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686313) (lf 1157536165243994138) (lf 11879686313) (lf 11879686313)) (node (lf 65426781003799) (lf 891802896239738902) (lf 65426781003799) (lf 65426781003799)) (lf 69827243729007)) (node (node (lf 47830836387863) (lf 9150566932148176764958) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949019) (lf 141303620354118) (lf 67623924949019) (lf 67623924949019)) (node (lf 122610245001371) (lf 134151560003622) (lf 122610245001371) (lf 122610245001371)) (lf 3440925)) (node (node (lf 121506572230797) (lf 9298140900131284402234) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105505) (lf 134151425556488) (lf 2105505) (lf 2105505)) (node (lf 2105565) (lf 1071967769371164722) (lf 2105565) (lf 2105565)) (lf 3490145)) (node (node (lf 92919941079177) (lf 1157540562351046668) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967751) (lf 909817294212382734) (lf 131405666967751) (lf 131405666967751)) (lf 1135043461982863540) (lf 7379382255796850196496)))) (node (node (node (node (lf 9463472261) (lf 9371864802941729341456) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124076) (lf 134151224279054) (lf 128655344124076) (lf 128655344124076)) (node (lf 7583965261) (lf 135249460641806) (lf 7583965261) (lf 7583965261)) (lf 1144050661371822262)) (node (node (lf 43433863553039) (lf 7822320292945868685340) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 141303754293366) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571222) (lf 9076689879462610255894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105593)) (node (node (lf 1253401) (lf 8043708253324154880046) (lf 1253401) (lf 1253401)) (node (lf 12685107357) (lf 1157560358258262098) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 1071967772995338314) (lf 14832853205) (lf 14832853205)) (lf 3277107)) (node (node (lf 122606218076311) (lf 9372081013107238862932) (lf 122606218076311) (lf 122606218076311)) (node (lf 963883583378350274) (lf 76969169551372) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136355549610152) (lf 1126034060549767238) (lf 136355549610152) (lf 136355549610152)) (lf 3342711))) (node (node (node (lf 110510650499205) (lf 7379517368183718068248) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026049777679) (lf 135250735710228) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823505580115) (lf 137449960325140) (lf 185823505580115) (lf 185823505580115)) (lf 69827377979451)) (node (node (lf 26939175854089) (lf 8043564129339985739806) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968320663) (lf 141303620091942) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 891802896508174362) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 50031738740763) (lf 8043708257722201391158) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 1126035157578367094) (lf 12819325111) (lf 12819325111)) (node (lf 6376054815) (lf 137455329378426) (lf 6376054815) (lf 6376054815)) (lf 3342661)) (node (node (lf 1319069) (lf 1157502079175065608) (lf 1319069) (lf 1319069)) (node (lf 181424653697099) (lf 909817294078165004) (lf 181424653697099) (lf 181424653697099)) (node (lf 140203907735727) (lf 135255903092846) (lf 140203907735727) (lf 140203907735727)) (lf 3441021))) (node (node (node (lf 13624254603) (lf 7526983236581629083676) (lf 13624254603) (lf 13624254603)) (node (lf 3288719401) (lf 141303619960854) (lf 3288719401) (lf 3288719401)) (node (lf 134704738771155) (lf 15972810772) (lf 134704738771155) (lf 134704738771155)) (lf 2072701)) (node (node (lf 29139004497941) (lf 8855274911780210950174) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 141303753916466) (lf 12416639129) (lf 12416639129)) (node (lf 67626072629275) (lf 115459056353306) (lf 67626072629275) (lf 67626072629275)) (lf 3211543)) (node (node (lf 6862900449933387776138) (lf 8043681238323460374586) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564849) (lf 1125974681820758024) (lf 1564849) (lf 1564849)) (node (lf 778321) (lf 9076743931454231822374) (lf 778321) (lf 778321)) (lf 3293523)) (node (node (lf 161631833489447) (lf 725157614727577612) (lf 161631833489447) (lf 161631833489447)) (node (lf 120960239378572) (lf 16375709708) (lf 120960239378572) (lf 120960239378572)) (lf 16846332147) (lf 981891933365026870))) (node (node (node (lf 86321394720901) (lf 8043564128240474112028) (lf 86321394720901) (lf 86321394720901)) (node (lf 16174686377) (lf 17248239642) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215052822) (lf 1071946881334886422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457138711704186097745982)) (node (node (lf 1252047979033067543) (lf 7379517376979811090472) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001394393243) (lf 1157562556476244038) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855771) (lf 111061680865330) (lf 138003407855771) (lf 138003407855771)) (lf 3490079)) (node (node (lf 8117414157133615939724) (lf 9372081006510169096264) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 9076545756577952743432) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 1998898) (lf 1777825) (lf 1777825)) (lf 3244399)) (node (node (lf 12416524455) (lf 1157562552583929868) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 134151425605646) (lf 131405532717255) (lf 131405532717255)) (lf 2023543) (lf 6862891436130552741904))))))
set_option maxRecDepth 524288 in
private def p25248 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ec136842501921b3435b8715032224cc0e2890b062e08aa0c8c69b03260134428804b0322207a0c9c901004601b434f869b130a1a744c385810afa0ddc1ba83710526207c06980590326228404a851d0632071449982d305e6037c74c42f3836e1bda0c9c58106ea0ddc0698099120201b434d869d130e1a844c186910afa15dc1b8836b010a242c13383171372275c11587130e2e1b0435d86fb0f8204d451c817d0cce214409081370ab629640c9819b11d50a4e48080230aee0ddc1b580b70526071404b809100b605f2149c69b0afa0ddc1b889331d32064634f869b130a0b4c34e8987062a1a844c1826d0376240401186910aee0ddc1b584b70322037c450817d1d461adc39287bb05260bcc3f2c3590e661ae43d2862c85e71a6c34e89870d221f94475814b029a25844c082f30a2a198a3f2c69b0fca0cc40a789609d471a7c34d89851d430b4c34882958f4618b20c8c69f0d36261425b82d30d3a261c18a86a11306109413681bb120201b4348856f06ee0d8c14a87250d6e1b343738731018a048c1ac809901e606440d888ea9b9716946e54e9f8b020ddc1ba804b01a9240634d857706ee0dac74e89010302228274ec6a10d3e166274cc13510a1240634d8e99126616041bb8375038a0724105890b01aa240440f4e9b8d421a7c0fc85989d331a7c34e86a106e20d8c1468b2b0bee2b542ee8599165e07e474bcab70586256e154826a92af1bd43de86e692931aec3c7407d86ea0dac03e81cb003e08ea03ec58106ee0dd40078949038a014c03e806301a125261ba836b128f017411d490182d6089c038809713f51f86350869f0b3201342cb45d18046003a135c26b078b1a8434f859684d71a6c1e2893b04d60e1c4a4426b84d6009c2be8581076e1a6c2bb837706e228e409a8463108e048452c80d9091e04621e2cb2b078a1a6c34f869d129217d42f08b1708b628e21e2cb2b04d6009c34d87e10b0215f42bb837706e239fc1eb8a39026a118c42385e10242163452c83c51d0909ae34d869f12b6275c74b83b30d42255c13585d10f1a1ae43878947096e211c02681f112013a5e16b82d912020134423494793ae0ecc34d86a112ae09ac2e8878d0d721e9434f895b10331a4431645d18d361a844ab86910b0215dc2b785d50ba2107c20d84250b5a24ec4a3881907be032c20a426b84d609b4480804b10313a56136842501913a4e26f8b029d2309b421285d49d1f1ef43dd4045808a003a723ce470f453a361b583631c1a0c22745caff07ce2ce2744c06102d13a1e220875d80021d743c186aa8f5f066c0b047018e021b0e3d786c29c6b1c2c71a83989d0b123c1d24e8389b210fa740c697095214cc2b34e7f885e0eda0a9c3630ade06ba0a7c153029e003a73ec1bf02f9398e2b38e630ee51dbe2b3867d0f8e1dba73dc1bf063e0cfc1bc4e798bbe163273bc05b001d39d63a0839882cb071414d416382ca00240b14e738ade15c41bc4e718bc60b12737c06702bd39b639883589cd707ac1084e5f9cbe0d62734c5dd0c3d399e1bd800e9ccb178c30e4dfd8d7e1dea36fcdfd0dbd398e3158e618d721e923b1c7bd0ec51dde35e87770acd397e39787c78f921f1a72ec7b10dbd396e69784db1a492a8e21f814713db1d6c377c7990ddd27ae4f689eb06f12a865508aa306f11c9e0e081330afa0de237bc173052a1bdc3d387269cb3178c2c64e578bbe382a096c1c1025904ce0e081328d931b243d8874a9cab1d343ad4e538b561632728c5a50b19393e3cc86ca9c9b0df42d583cc8d4f0e5c3a086a70e960efa725c5a10b1939263408624874b0dec1d2439f86f60e7a723c7bd0de9391634c85d306b21e3c3c887348d5b051c37886ad0e9e0f0a721c75b0f671e643d94e4180ba08cc0464e3f8bc6188271ec7070dc31e0c37041578aee15bc1bb836302ae141c06c81ac9bf717946fd4e3b8eda1d1a71cc0191c360004358cde30ddd1abe00086b10d5d1ad635a870a9c6f1c2c1cd8e358d6a1d22719c7b10d9137d66fa81e09c63123c08e4def855237bc7104e2f8d421a7c2cb8599074e07b41cb81dd1c5b1d1c3b687089c570dfc2c64e299c460e6a713c4731c4b0e6c2208e238e821ec43ac474d8f321d32706c69d0d3616a47068e119c22194a710c2a90515387e23185f48e7b1cf43ab4e1d8afa15dc23146d78f5e1b5a70dc16d028925062da85b11281386615484731c11385e1448e07087d38563b6875e9c271e0c3ae4e0d9c1a38462ef8b2a92ab1a8434f869b12b625542d789429c1f07b40ef4e0d9c0615dc2b7850506fa382e2d4858c9c1311041458e078ebe1db43904e05847e0782701c5a91c030dfc6ffc5e70b1937f63d8871a9bf71a7c34d837106c6187430f8491058137e60b6801901e137de0ef8df58e061a9c38d828a9be7039451e4df18afa15dc2354def83c2373c38d4ded850e1c6c353870303bd37ae1538a629bd30a6c2fb471f8f061c7a6f3c3c11bcb00043a68de38f321aa24ccc605133137861e187518eda1d426efc3c31bbb0e6c6eb874a8e7b1ebc39e4ddb8d3e1a6c246861c9257016406580b083b707b40ed49298d421a6c494892b0b5e0f0a6ecc059001d375e3d887409327265c2d889929bab16242c38dd3891e115a6e8c399074e165a6e7c7b10e0537361f3839a9b971a8434d824f0b91) (q (ReplayFast.packedGroup 6 0xddc1b8857d026a009c34d869f0d4226bc25487710d9a1a744d8851d036e1fc4348804d008225f421185671d02031c29f89ad013223f4081815302b2003a099c6a10d360dc41b5826904ca241c0b28910821b1a6c35087310d3a26c418c81b70d3e26bc3488109020e042c47e826b059e0cd41ac869b0d421a7c2be837706e204d408681331046011c2cf41338d421a6c3f8826904ca09844838911125a010410a800e821b1a8434d8049009a208c1348906817f1cc437e86e70d3a1a6c35089b1063206dc082869f135e1a442c0837706ea0b4c08688530292157425484b3134e25f44c18109021623f4135833506b2066404c80d1104602fc350869b0afa0dc41aa82690176241c0cc804d11fa042409940bf8d361a8434f89af029212cc4be84a9134e1574373810d10a60b4c39886fd0d3a26c418c81b7020a1a444f38109021623f4135833506b2066413480bf120e01344df41498d361a8434f8ea1135d043616981b7096e037c09141058d3a1a6c35089b10d3e26bc036810510a606e425b82d9045224d418b82a5062e052434d86a1021a23f4082885303721fc42bb837706d605f409b805b029e0c54007897b0f72054419886c1135a1bec29c8194862b1a7434d86a1136208a449a831502921fc4348805b029e003c4bd8151135a14543208662862f1a7434d86a113621a7c4d78229126a052408688fd020a214c16c84b700da1fc4348837106c603cc07b80f5134e09ac16285ff0c3218a43d186b70dea1c4445886e900b6003c06d85f7062d1c460dc851d01be05ca374c57706ee0dac0be46058f221c42114c22906e20dac74d829a888b1a7c34d8e68853f035c73b414b8f4e1ba20a4c69b0d420414429837106d6008c0a4829b0325052634d86a10afa15dc1b8836b053d043640c86a10d361fc41b8836b06c6052c0a482c5021a003c011829b03262a720a4c8190d361a8408288530fe20dc41b58149001e008c00f829b088a17946ed86d4888b1a7c34e857d0aee0c5c23185fc82931a6c35083630ade0ddc0a58229057e06b409b85ff0d3e26bc082885305b212dc0dc806d0d3a26c434881491162147418c81711c8e18a20a5c69b0d420414429869f0296187c2ee85e5062f1a6c350857d0aee0dc41b5829d08ca0c5a0a5c26b10321a6c34f86a1135e041442982d9096e06e4036869d13621fc42bb837706e20dac38a800f0046007c14d893510a203cc0a5817d054b22c428e80df02e6255c091414b81e61a7434d86a113620dac40c87f10e2a003c1b88023053624d418a8729003e1a7c4d7810510a60b6425b81b90d2216041bb83750336034c411814b024628bc50189c50dd20a9405f86b9029b1ccc1ac414b8d421a6c34f89af10321fc438a800f0e5218144d3836b06e2008c14d8935020a214c34e89b10afa15dc06f80e5116226740a5814d08c611144bd89ad0cae19041418d8290a3064c52f89dd024228f238ac69b0d3e1a844d7857d0ade0ddc1b187150c0a269c087849f01b606b240cc37700b2214238ac69b0d420414429857d0ade1c5406b80db14c6127c40c47158ade0ddc1b18715035905262bb837706d605240be472980462a7a38ac0f30452075434d869f0d4226bc082885305b212dc34e89b10d2215dc1bb836b06c605f445886290a3a0c643d087a30d821adc39487bb0562198c196863b05270c244bd42298d421a6c3f8869f135e1c54114805d001e035c14988fd021a043c13589a70c4618145448adf1c1a3a345a082f712f50a4e34d86a1020a214c34f89af05b212dc3488293052b1adc14a42938d3a1a6c35089b106d608a438a87f100ba003c06b857706ee05f445883190a3a041442980d9037201b4348856f0dea1eec0b88663027618ec28389ac84531c5434d86a1020a214c3f8837106d608a402e800f05260a74223c6a10d3e1a7434d857d0ade0dc41b18985058217d413580f9134e111c450849e85271a7c34e82930bee2616350869b0afa15bc1b883630bba1784164849f1309206607c89a68e2b1a8434f837506e2008c00f82110b310a7e235829f062f26746f9893484531a6c350810510a61a7c4d78a4304521c543de8818845301b4350869b0d3a26c41198911062e08a240cc7a30ddb0b6425b88188d7b1bb435e87ab0c5926164d380f904d504164c18adb0d421a6c34f89af02062614083810501ae23f445889a704d6188c3028a8902723a344bd4adb930e1a8434d87f114b3017400749b98f921ca24c3c57d06ee0dc400f8134930b15dc1bb836b1306035c0be498386ee0dc42be813093030b6431481250f5625863bc86ec926701940074173863205ca149cadb157e0dc41b18a5f05820a4a368c6e90f4e1dca35dc6bb0da1242e306871b0f2f1ec43cb49018d3e1a7434d85dd0c3a187c2fb846d05420a3421e8e07050d23ae155826a91431a7c34d861e90a3016c0a9481f8d3e1a6c1b8836305820b0c2ee84990c391c9610581d08e2f2b54597837106c63a5a389c69f0d3a1a6c4d9860513511bde56f8deb15851b56350869f0b0215f41db85968d7f0dc41b58363058a078c06b855b86120892179c2010b310a4e153826a8323064454b422b8d7e1b520c8ce9d0d3e1a840c8859683271a7c34e857d0aee17dc2fe85e108c50646480806d0d361a744c386a11306064c013804b103e) (ReplayFast.packedGroup 6 0x124013869d0d361a7c4d987f3008e1a8434883770aee0dac002801f0326060445981b7008625fc2cf84210966010401e8855104a0b64136862d0f4a1e9c36780c900e201f448940438d3a1a6c1b5857706ee007c0c088b3036e0084013869f1366011c3488375008600fc42a882505b212dc13684250c5a1e943d386cf00ef0324038823b1225012634e869b0d3e26cc34883770b0215f41b8836b026a21541e2807701e608540c983b7009202fc011829a817f1a6c34e88550fe60ddc2be857706d60a7c0be88b301c2267c23180d9091e003c40c811680ef0f1434e869b0d3e26cc1bb83710afa04d442a82d90d2212dc31687a50f4e1e3436a8e9d00ee0e744cd80470836064c34e869b0d220dc41b5829b038a244c13385d480ef1a6c34e837706e215f409a88550d3e01dc2ee861c80ef1a7434d837106c60b140ac895c80eb14740b981950ccd012605f815100920dec34d85810aee0ddc1ba836b0302053c06b8103032227ec03a80d101aa066c007869b00ea00ec03b8293891e045a0a7c577017e0dac1bb8181029e040c1bb836b0aee06040c889fb00ef2c5c51c869b0afa15dc231845b114a01dc486414f82a201242b7837706c6036c081819113f60f4458384fd02c2053c0d841598d3a1a6c38981591351085e2ee890108b217d210ac1b905b212dc35e8122832b1f0c3bc86f882ff2b7c7048b1e82e317742c640bf817e207c2228716817f3a6c05f415981f2298a0a8c36b06c605c4184817106f6177c10a85df0c760dec0ca80470322107c2bb836b06ee05fc34e869b0d22056445988750a3619841338150842b16042bb8e5307b5065610b858c82930524457889d027e21ba0b8c19502e208520a4c14911ca04ec4bc42158aee0dac1bb817f02b21a7434d88b3115e22743208b32832b1a7434d85df0b5219520b8c5770ade14242d5850702df17840b2c37b0b19053e1bd85810aee053a082c37b01b217846e9404980c6019c082806b0b020dd41bb80d10aee0dac0bf869b07b606440ac89fb0092201a0acca7f13f605b451c41518f761adc3c585d4829304f409c88fa820b1a8434f8599017e07140c940bf86ea0dac11d40758092201c03b8812809301cc03a8874808f1a8434d857706ee0dac0828047030222c2023c1050d361a842c0837706ea0dc41b58363008e03cc02480d50e4e208c429816f032201cc4df812113c5012602481050b0215dc0b28215036e1a7434d86a11362147418c8027017e26740a4815902e20654429869f135e12dc16c815101be24d402380f3020a1fc42c0837706ea0dac039807710462444068823b00c600840e2800f088e08a612681e6842b1a6c3508027017e37c44ce416f8aee0124082858107b505961ed819082b31bd435b87a30d361a840ca88530d3e1bb44d74151836e05420a4c049008e03cc350869b0afa15dc2b7837706e20d8c09b81ad11fa04e409d897b135a14243288164817f012402380f30d3a1a6c35089b10632147434f89af0d2215f42bb856f06ee0dc41b184af017e04dc0d688fd027626b428485050c7610e433187bf0d721d9422e80e102b102fe34d869f0d4226bc34e89b1008e03cc18c851d0afa0ddc1b8816e8093011c079869d0d361a844d883190a3a1a7c4d7857d06ee0dc405f81370092009c0a4899d02df056425781b705b203840a8c12512ae05ba024c6a10d3601240a4899c80931a6c34f86a1135e0dd41b1836b06e2011c079872710a60b6425b8691052a01220a4c69b0d4202fc0a489ad09fa38720a4c4cd0291053e20083df078d052605f80690d421a6c3f885ab02920f2a05fc04701e61a8434e869b0ade0ddc1b88363035a23f405f89ad0276065442980f504d6053c54585a71ce2194a0a7c69d0d361a844d8836b06c618ec3208292817f011c079869b0d4215f41bb837102b21a6c35080bf0b56053c4ce80e1145102fe34d86a10fe2054403580bf001d065602380f3130505960a781598262214a0a7c69b0d420d8c2b7804701e60ddc0d688fd0fe215f407b80f5134e09ac221814f093d054634d86a106c615bc02380f306ee06b447e813912f60dac18484fb01b902fe34d86a106c615bc02380f306ee06b447e8187036e1a7c4d786910afa0dc40a88159133a12bc09880bf10a6009c07a80e1130209ac2ff82c482b31a6c35083630ade03cc1bb81ad11fa1a7c34e857d0aee0dc41b5813110a603dc4d384430a0e127c23285e31bd1054602380f30d421a6c2be857706ee0dc4010813110a603dc4d380bf133a03062218462817f1a6c34f86a1135e0ddc1b8804701e615f4098885305b216041ba810501aa208c34e89b1063206dc3488049017e1adc4f189c50e6203041ac414f8c3216320a4c105020716042bb83de808f011c35b8102826701ac007410d80c6003a081c7bb0d3a1a6c35089b106321474348866680931a6c350858106ea0ddc08280d510461bd434e89b10a3a06dc2bb80bf009205ca05fc6a10d3615f41bb837101c204d4429404980e60f7c0c840478d361a8434f89af0d221e8c0238853096e0b6431640478afa0ddc1b88131020a1a6c34f86a10b020ddc1ba80bf1046035402380490b3d02fe34d869f0d4226bc08689a7017e24d4099814905ae040c48341498d361a8408689a70d361a8434887a30d3e26bc254862c8207))) (q (ReplayFast.packedGroup 6 0x2d0453386bd08f620923b4c26b16721a8434f85810ade103458989411d161da23f9ce0d0fe5214611e84b28fdb004400746678cce1ae608a8619022d056634e869b02b1106e1778e0887b715dc2b7863b0a0616040a9840d008622bc1f38acf1426018c35c85770ade18ec281869b10ea29dc42882f70b5e25e2021c3db0086106a3f5c69d0d361fa43f5863d0fd9106e34e869b0835248656b82a9166d247e03180b48ebf02e405241539b96054c55b4743803e0a7a0a9c5a50d361a842e383e10b9208f412a85810ade103c0a98e2f06fa05c457b47119bae1c6a381c69f0d3615f42b7837106c60b0424e862282a7372c55b81530b021a6c35085a50b8e15bc2e48255081e08f41f08dcb06e20d8c16186cb1c5e2bec57f8acd0552078438487030eda1ec43af871b0e2213f420f82ef1be91c46154826b0d3e1a745758e21008618fc220860112b11b2e34e869b060e23ec32c41538b021a6c35085a50b8e15bc2e48255081e0df411e83e11b96054c0b88abf1c5e2bda0a9c3770d361a842d285c904aa054c2c085c70ade103c035837d047a0f846e5869f0afa0dc41b182c30e2228245558a6d0b2e0e9c1cb87410e861ec43cc86a50d9600040538011030a291c00780d90936046c3f0c7e102691c4634d86a10b4a172411e85c707c238bc7068710923b137421f4915854211b4254491386fa1632388cafb15fe2b343888a72922311ec1cd470b8e160f0c3968752921f2b0c11f8b3691df23bc04d8820921b1a7c34d890d133209aa486c6010c0e250a483c3770b020dd4069801f01a11aa635480008ed3241c25447558eaa1e443b4490989fa0f32301c9150d3e1a6c49286031241241e3008942920308cc1ef48fd81b204723cdc7830f351ed63c187b491f7140470646f78dee2642475c09906c60dd412e856f0b0210542be849b0f161e941f7851a91672bfc4598b4091cb23ac56148af91ca22bc57948eb955611cc55948e587d60fbc57348b388e62c82458c56f0b02026420a8b3915e62c2c45883e9104522c65798473163122be1f48b0a9143045c33380ac913b020411d465183361944057487590ea3a4c53d487589ba136453b486f8aee15bc284885581b6140a368c6d11449107e20f80430d3a09ac20f863f12a5214e1b1837105860dac59c8abb166e2b5c58582a910a62c6406d830915060bdc20f485384d61a7c34e84d912a6254431f86011c112146350869d008e26ac31f8972904b16c42d784a890471a7434d898f132218f44c444478d3a1a6c223804312e218f44b7477f8f321dfa40cc4db13111ee6350869b166e2c4458f83e709b21ee23f9c7f31d162c4a409c4d9100f37941e147f396822c845458b1309b6389a3f8c9ff1482006459c8ac916821a841b883630592299c23d82ad0d6e09ac2d7894a8f7f19dc32447bb89be0f0a3dcc993123d111e34e869b088e25b2333c98706ee16041ba86668f4b0d8c1b882c30d3a2ce455d8b3715ae2c64154847304d6253431f863d1c111e361b1837105861984135869d16722aec56b86e9129a18fc6fa46fb86c60dc4161866104d61a745a08b3715862b7c58883e70df618fc4a2478b86c60dc41618af315fe2bec55586cd15991df6154839b15c61d0c3b2c6770e631e643bf85b88e5300441b18371058609ac37e867715921c9e0f087158d5e1c2237ecb4115862b7c37e8a888e272ce455d8b3715ae2a0c388c2a90dfb0bdc6fa46ed82b602d2374cb3708f6296a373c6e70dda2bea373c6e90dcd1bee35086fa8a371a8434d851b12391bee6fa894104d51be611e8df48def24f4301898c8deb1a8434f89a50c06252a376caeb08ee293a374c47308f62952330c661148e1bdc1558aa68dcf2c7c23a8a628da7192472184408da30d8c1b882c3143a28245118a0d0d9b19dc4ad46c181ae066c08e46bd96822bfc350857d0ade128c533847b0556252a35cc0d7033605a235bc39b0d6300043a087b10d49199e01d80d48ccb1ec473a46618dee0aa41568a4a8ca30ddc2be8371022a00ec09a462996222b9c34d857d0ade12cc52884a308f6249a2f5c6770b71175657f857d0ade128c533847b055624f22d9c67711d5146e4c885b1131512ce0cd80b4895f1ec43be44a99c6e0782223c9a10c7e268a222c46d0735108655b8b2f05522b5220fc69d04d624dc31e89388087190c320804288370f6c4cb863f13290f6e34e869b12ca25a431e8966878b0a840f04355921218fc487432b8b6a16cc0234317813a027c45f4315830a029c0008de30d950b5e0db80e105aa0492169c5eb0b190b3e1938180854b09e40684295865619c2133c42f0a42161210ac6990ba5065634e82e70be218e20c0c1bf0301064618c866482fb0004358814082e70b6425b85670da2048a0acc5e30ca9054671a81de829f0934112410385ae07c205fc5e51bb501f606d8e768087010c59540778ef21b4a024c26d084a0312021c69d0d361a7c4d986a10d220ddc2bb836b0092010c1e2807d030222cc05f885505b212dc31687a50f4e1b3c03b8e9f0b3101de0db8027008e1a7434d837506d62094027826d084a082c03b40bf8fc2012203ec0490d3a1a6c03e87e110a901f60368049004e1a7434d869f1366011c34881b905b212dc31687a50f4e1b3c03e8e95104901f634f8049078a1a8402585988087) (q (ReplayFast.packedGroup 6 0x11e637b8ac3121e38ba223c92115750f8e34e826b128a18f449f426386c60dc4161876882ff16040a9856f081a00f41bf857d0aee0dc41b18063058605fc284886f02b30564251844716162cdc59c836306e20b0c55d892104d619e404c86910d821bdc3c686e907c61bd413185d304821e241edc7c90e3105fe1b183710586018c2c081530ade103401e837f0afa011c1ed80db02fe111e1b1837105861b0437d86610dee09ac1f3867716250f6e2c081530ade1034031804706560d8c1b882c3007a0dfc2be836b0612089411e844706ee128c06c800f0e520aa456483db155d111e5a08b1107b70f9c02143778dee0f9c5898aaf0552107a195c36306e20b0c1b58ae3154e2b7c567867707ce09ac48680430cc21df44288308808f0d8c1b882c300c616040a9856f081a00f41bf857d06d62aec59c892110a6107c184804702ff128c0acc651001d011e1bf84570bc22cd201ec69d0d3615dc2b7803d0b52011c2f181590ca60c1c4898504808f020c2be856f093600f42d481530b020dc41b182c3008e2bcc5668afb15560aa4706826b0d96103437b89550b5e180437a4047808e00f4025c8fb0b521a7434d8e10808f00f42d4836306e20b0c2be856f093618ec0a986a10d3e0dd44a087f300ce0c1c112825d0b2e166436083a703da1b9c3308150807b2bbc350869f0d3615f42b7803d0b0e16ac2cb8599074e07b4023861d0c3e11b424e811105420afc025817f02a22b220bfc15307b60caa025c69f0d4216642cb85890b0215f410d8822808f012c01e85ab008e054c025803d0b561afc49e857d0ade126c2bb85030b0210341ba836304ba146c47288b31c5e1ee411f8473142d012e2c0856f007a1a7c35085990b2e16242c3869b0afa018c025861d0c3e1274088882280971a7c3508599009615f42b7849b0aee00f42d585030b02054c20686cc807b00f4041c6a10d3e1664025c2010da900f60a9808316722b2401e8a2507de111a01ec083159205fc0258703007a253423c408382fe012c1be817101060ddc26783ef1441133e55f8e2f047e28821bbc37d02e2054c59a408380960df40bf870306ee15f41b8808301ae066c2c687e10d71020e041817f0e06012c01e83e106fa05c41b583630612255c11e8e2f157d020e0bf8703009600f41f08153157638bc11e8478807b01ac1be83770b0215dc2b7837507920f3428380d70336003c74e80af010600f223cc06b06fa0dac1b182250612035c0cd8913001e199c056404b82a6012c23c8b391592289449e844688f3054c1b18375009609742bb856f0a061604206817f0e061a8434f857d06d60cac4ab893d06121fac03380d70b2e208c2cc447185420a2a025c58102a615bc206817f0e060dac1b1806300962b245898e8b1c5e08f411284b30611012e0bf870300c616040a9856f081a1a8434f857d06d60d8c19583db0612066c05785970b32012c1db432b8d421a7c58c8b0b09b20cac23684410eb21ec43a08dd086571a7c34d861d0bba2cd20bfc1530b0215dc2b7837106c605fc20a8629008e0df403583cd0a0e11c4162832b16722b8c5a08a2507de1752238c6a10d3e035c4ae432b82a63a6c2b78581082a2a642be849b06e20d8c16286e7114224e41f78a0d144616cc50240478ade16040a984150afa126c1b883630d7e24f40238b411166206437b87e700ce0b1435b80d70fd9011e0a986bf127a15dc2b785031d36160420a857d09360dac1b1832b00861fac373895b0612019c06b800f120e2a7c34d86910cee11cc23c8471008e265c41089b7099e10942b387750f221e3c74846bf8aee15bc281857d09362cdc4588a1c8c5315bc0a9817f0afa126c3d286d111d60fbc4728447847e38ba0bfc57d0ade126c031862906fa1afc2be856f0936054c350837106c61e94161817f15922b8c5a088b3055209ac412894a82ff0d8c1b882c302a615f42b7849b0f4a18a4031857706d605fc36085070612255c22388e51c9a253611e83e11c5d05fe1b18371058615f42b7849b0d3a1984373826b129a19dc31f863d02fd257674e8597124f16042be8823808a0eda314c1530b0215bc1b58363081a208c0a786290611208e2bb856f0a0616040a9840d0afa126c366c37106c61e9416186cd0ed32b245718b4105521da2366c36306e20b0c493882307ce2c443668ace904715f42b7849b1046010c37386c11d19256e588847316052566031824d0169053e031814e92af0f6c4a9c06b04491bb61be86ed07991afe126822506d60d8c35f8308928716a46ff48198b0215bc2068b131d1615bc2bb85050afa126c5898b211166206454549418b02054c2b7840d0afa0dc41b18abb15862abc56483e70b520b0c37b8e0109351bde486869f0d361bda226c37f089a163249ec8af07ce284a49cc69d0d36263c4b1863f132124d6224858c8c530dc41b188750c520b1201ec03d01a92286035837d0afa15bc24d863b02a616041b5836305de0c2435f8415079a13344508677163e288c496c3ef1c49228634d899107de1b4c50b46bf86e20d8c126887503ce0b1435f819b1142003a314c067049a12ca195c58102a615bc206863b06d60d8c4118447115e0cac1f3830914262c44033824d0cee18a2493c5770ade18ec281857d0936239455783e710451aae355800090eb09340f546bd84d6) (ReplayFast.packedGroup 6 0x50a411c1ad01692086190826f06f120664fb89f506f11fce53d8a7906f11fc615482868fd7126c08b443188621f9e13d851a8fc30a340e847c9822a12fc24d47bd88e60e623dcc42b07411c66011820b07661c623d8c1f903cd1e9e72f867e8f4b08243d1c29703a11e660118dd88f23082c1d9859a8f1f0e9c23683a28f1b0b0c08a47759bca1ac43ba478b802e2daa3bac3e71b9a1dd41e14789803e003a0f2ce6b03c91dce2478e85074610a43b94783802e1aa23b9c3a30ee20ebc3b9477d8e3e1aaa04bc017003a2d62049c0970006024a3bdc2e108950fde1fb82cb87560e82163c2cb06ba0b1a3bcc01d185d1dd6266846d0ee11dce27284f10b091dc62f384568edb07fc0f3476b83fe0acc0f44769802a1aaa3b3c28d050d1d1e6eb8dcc8e8310c428d473b8856146a39cc3c30e6f395421f47358e3e0a2a124c24903f6079a399c161037e05dc2c246598eba10f232bc6590b0e195a1c9c3e707251cbe15681e08d171a2c1ac472d899a0f0a35ec6bd0f391cae345872a8e5300643574723899a0f0238cc0cb00a51c4e0f681e88e1f0fa46ee83be8e070e6437fce2308791bf609080150df703fc37086aa8def1abc39082868deb1604379c753077d1bc600a85808ddb0184374c19b01591b9e16e82c4860b0bfc18283788dcb1e8c74786628dc707cc0f346df802a1aba03dc0b900f51b7600b8b608db711cc23b8c768db319d42e646d5878611b4368c3e107491b3626d83a107460f8423683c31caa1a42365c0b900261aa4314807a8d8f1684362c37b1cf11afe3bb87cc853f0dec14f46bd9c2a10f2359c06101ae003a332c665059d1a9614386df01fd1a8e14586890ea50a7e011829e8d23136c220468f87d20e6a0dcc60d088219d4266865c836f01a43764173837205ca03ac1b700e91a36034890885af12c416b41918d2a0642316c6970c5918ae34b862a8cfb1a4c33e467f8d2619fa061c1bb018503260dd80c8818b06ec062412583720492091c1b90245198e34a86628d171de437f45818e5a1602344c72d0e451a1e39686e48cf31cb436e46738eda1bca338c76d0dc519be3b686da8ccf1e9c3b346618f7a1daa328c7830de118e63c186d88c531e6436346038f621b122b3c77b0acd176e3ba85668bab1dcc2b345d38ee2159a1acc73706b116ce39a835880031a8c00045818d660002167c6a50001065e0da8196818f06ec0634199836a0662044c089059d0a5634e8294854b070c1524049837601222adc0231c8103560e180d4819f070c06740d38386034a068c1c301a105ee0df817a87930df41e441b1837a06c20d6c1bd0359146e35085da88a70dfc229445186fe1142227c37f089d0e8e1bd83a287430dec1d0445586fe115222bc37f08ad0f361be83cc826b070409a412f838204ba098c1c102610f1e1be83c687970df41e544b38d3a19ca23cc69b0d1d112e34f8638888f03646ea41ab837a06aa0d7c1bd035d105e34d868c88231a6c34543e38d361a221bbc69b0d0d0dd634e867086e31a74337436b80d639320f7c1ef06b21ccc1b1c7a70e1d0cae1ac85671bfa1ce2135c72f06b1098e1ac873b0e71086e0cd80ae82ff10241d2415780b2032c048415381ae066c7444087819602b2041c0610965011e1e18e550881011623984d91c49010620b856d082100f604180411bf600f2020c03d06fe250c0418040808739bc284404182a61e2c01e837f02a616042b7837506d60d8c021806b0b56010420a825d1212156a020c0430b5601ac01e837f008a0f3449a8153007a010c0358047008a0dfc2d5890907920f341b583630612088c112823d010e0dc4161837502ae198474e8119001e01040e3821082af0d8c1b882c304d6255437e86010dee16bc37a408786c60dc416180d90896055c0578661010e09ac37e86770fe10116023836306e20b0c02185ab00d600f41bf836b008a13f41848225047a02ac226800f02fe24d408e417f8cc21ca2022c04300d600f41bf86a10d3e15f42b78045094603644ae4045808601ac01e837f0b560f2c350869f0afa0dac1b1817f0612036c2cb8599008a39fa0bfc04706c60dc416180430b5601ac01e8225015623f41b183710586198420f8ae30d7a2b22023c0430b5601ac01e815306d60d8c02384fd06121c4c0acc23d0449011e0a98abb088e2ce41b1837105861a8434f836b083e0c242cb8599074e07b40a8846d0d821ba2021c03d02a61a8434f869d0b0215bc1ba837106c610340bf85870b2e16641d381ed0586010c266804704ba1b4445785b3072e1d1c3b6870902b21bdc3018443047e17d455f41599586243c0ee40478aee15bc021850900ce21bc1b18371058616040a9840d007a0dfc2be81588087054c131836306e20b0c34f86a102fe16642cb85810ade103401e837f0afa011c36888af07c6010c330821b01b2208a023c36306e20b0c2c081530ade103401e857d06d6018c23c804701b2036c19584a30df60c241bb447980c61a7c35085990b2e00f41bf892682ff16040a9856f081a00f41bf837506c605fc12e86d1115e098c28d893502a616042b7840d06c60dc40bf82c30da222bc23c45b3966e2c2c4868dde8a370d8c1b882c30d3a1a6c1f1844708f211b41cd87410f621d2c28d8b11121e2494494863d1245146e1bf8603047e2afc267c5e10b19)))) (q (q (ReplayFast.packedGroup 6 0x27bc1b783610e02200406082c90b3a18bc4fe40c1903a213401c81c30382015c4de89ef0e022004002836f037a0d8408b80c11096116c4fa897d058503062bf8579018121360e081bd106e001400181bf02c2213409d89e8903b00e40e181c100ae26f44f78701100200142bf81bd0af2038409089e5022e11b440e802d120a0544231848f13e520762bf836f038615e41b0881d08c6205624882c29003070c0e088ff107e00b440a4701800a06f40e08700807327bc00281bd0382278401c8701854204544f282a713e100e60f68003038606f40e088010fee20dc01c823d013602b44ef403980220dbc1b4837306c200e40ecc9bd004227aa01cc0390e020762400c1ed000a15fc1b781bd06d215e41b983610382038406f89eb004207244de89310242118c4f2811708da123c0a889f28423009c002857f06de070c0de81bf0af20dcc0e08801105600b4438887b047a222415081e3042227bc0e481d913c2220c384812101ca38ec4f2889f022e118c236848f073227ca444c1c1037e20ac0de885d000a045444480f513c921ee0df81bd10ba070c4008003015a21ec04d89de94c7180c1674a5f85c60b6c0f44a5b82be29562928180901f0ecc1d047fb901e03d43fd4a5187d21ada527c00b04fa09c405844a584da109410a44a1894a15ac2504a4b86fe0dec25d849a948f162c00382990bee0ca40e94a438ab206c211cc4c109720e8a11bc237047202fa520c06508020f2251ec5a3080a0f2215cc2b903d51f8623a843c83ef07dc01087b103a21f8451cc1e9068e0b6c01e4a2f80ba28a61198222944b148c1ba4a23885a0352510c223044a08c41168a1d849602fa50bc1f905c207a2509c2130f611dce11987728f2300843c849e385c202fa3b9c22104461dcc4f14a0d8ad20f7a326c54b0c9a1042504c5ab069e0d144a94a058b560d1c19f89529407195c32e85df096527fe2d589af06d627ee1d083a5133f151c4cf49e3804608cc49c89bf13c6074a39cc4d90e71243e487866287ef00841058791039e014c1fb84090549278e18d89e293ef169411049e7860e059a4f1c271017d2776297818093af074c17181ce938b008410381d0937f08cc011893905c6074a4dbc25903d526ce0e7832103a126c60fc81e8935f01ac1e443dd89b211021ecc3dd0aea0f624d6c2310ab6008c19181d29357155420b43578aaa0d5a4d4c2e90229269e0908038808f1364023499780c609342d28997029d2696112831d0441268e10081e6934316942e6499f8976099a4cec3eb0785266e17e8222932b079c4ca8224933301ac2d58953132f079c4cac221067e0b744c84993844a264411040418692155c0208413036210a408983a28d930f0c36480a6927f16ac49f499184ee0c7405f498f89be19224c6c1f90b3919e633c87609317070c0e0802103ee013a4c4c1c3037a261e12680ac930b11d47124983849e07aa343c10107361a1c3a449818d0218724bfc4fb0795056e1a1854d02b606b244ec279113925161538908819f03540678273128921be2d08e788acb15842b185650c7e0ccc437497d81b212442f2845292f70ca41ba44cb89960bb409a4979899604c24b8c5bb0a3525be28d896386ea16844a8ce790965208624c83a48bdb17b4192858d0b420dd23b9c05d04420d0411147338a42149c22a403d807a20822e3c03d0ee5161601e8732860b00f41824267807a099a20fc03d1cf50de601e8584817f00f41bc404b803e04a42b7403d807a012c05f4217899a0f841e6403d883e2ccc01e85c712a22c9c4b1821692d313341b54967847e37d24b1c5dd165525764aa88f892b704ec44d4951817e246e1be8e5292331df414548319232246c31e89168f971f2c10a481f87c20e5a2e3c0bf0b46171a3b7c1ed03a11c5e20083cc8d43151419e876e8d3f1da437080fc8d3b151419e832a8c03219407a88308afb178c705457781b613fc0b0456f8196014220dc5a9060e088a05fc0bf166600f420d8b1708430dec4a1441f9d362a5a20dc439017e2ccc34f869d0afa15dc59585df1c3d085e59786770e2d064e2f08e50817f18ec01e8b070d3e15dc2b780bf0a062c5c26c8a971d362cac56a881f042e2cbc210871712a2107c300841a817f00f4350869f0b2e0ecc4eb80bf002e2cac54b81931d360a3456a84210ded085e34f869d042d1a9e1f386a68437018410d490d8b5224324abc499058525564bb813911592536247845692970b0430f4157803e055a4a2c0630441250633b86d2918f01a427e83ca81f3236c46380f9106924fe0358222927b0fa435349398466008c0e749358bc6127a3f0c0210fc124a61bd8e0a8c1319dc3044927855212a23f0c1f7039d1a6e0f687e08b8f1a8434d83ff0b8d249616281e892471c841454921847e0772489c03f01a9243e74785d280ff01840af807f0159243603383070449242638a81de8f9725243e543578b8a11e20ddc1bb0bb6175435d814b018e0d5c09249078a3e142247ec2750a3523ee1a681ae809b013417481348d631ac41cb48eb874e166a472c0b5015e22ce13980d491630f9c1df48af83f21ec40f481d105b60d1c16248a18aaa1032437c6631d1e39b23b3c2a10ecd214e15081e88f23082c1d98791039e0e8413d873a8ee313fc06d877090a30aac145407d86fe01f2412c6ab0ca2) (q (ReplayFast.packedGroup 6 0x19fc0f786be829703e409c8331038606f4408830f037606cc0a68359029601dc01788e709a2165447b44d78cc623e2268c0f9027206cc198830f0fc900be0178423024a11f60b680c8866306f434c869711ea164447b40df805a09a406f812481f306fc07c88ad037e15e41b483750966177c3eb826505e316a432e42658ae20d84325817113c903e60de81bf10ce0cc40e188050376160c32f831101f222ac178865708fa0994130826d10e621fc45485bf0fcd11f625b82d90d2a06cc3f240f98cbe03e41aac65705e3027459840f98cbe15fc2b8836f06c203e423c8411089616842ef865a81f3197c0de81bf10ce06ec04e81c10c1e184c308888d023603d453280c38b52196a04ec571037e0d8431d809d0822105c061860f0c26184407c82f106aa04e43eb8e5086ab06f43ed8e5085e306f40e0811b11ba25b449b80fb14ad03e631d857106c210442ff84170af20da41ba81bd0366070426884dd09ae0bc417a853f0d2a186c09d835501f2236c25585d50cce11f230dc1bd0382046c0df885b110e176e07a8a5685e306f40df85da818702742bc83690c760dd40de81bf01860bc42edc13f027a190443642f18c7615c41b084110bfe105c0e181bf0b620bc41aa813b0ffe109420e88970b7a2242178c2f105e916ce0e181bd101209b446f45b1837a06fc470813b113114fe0de81bf12b50d560e181bd1012109420e88df0b7a235a17ac1bd037e0704414813b10690bc626b84d1055f06cc0cc4123809205b409140c38c7615c41b0809d082217fc20b857906d20dd40de81bf01860bdc17882f506aa0abc455813911ed0abe0dd85ff038606cc0df869705b212dc31587a10f521eb44dc894904c616c40cc85b30272150c29f8189100a228c45382af04c2171430d88768b6716b40e181bd1022129413088f50b7e22fa2d8c5ad038606f42d881391022129420e88f50b7a23b22d8c5ad038606fc40284a5083a22a42de88a286ab15e41b4863b06ea06f40df81ef0fae2ca4158c5a502e107be09c851d11f106ee0de81bf038220e409c883283331a5c16c84b71cc5030e2d681c3037a06cc0df81c111ba206c4bb8895109225d434a851d05b212dc31587a90f56252425289730b7a25942a1841d0eed02762bc83690c760dd40e181bd036606fc2c181c102921a4c4ae863d11ba206c4bb88951092151428e819903de0994136826904c20d544b9890310621f9c2c885930b8225d44af8965096e00bc211809d0bb606ec35d816d018507be0df88950af20da431d837512ee147418c81bd11ba151419e81c11092070c40d8693036607bc13187ad056225cc2d889750b1e257c21184b5065516c60e08849096e18b2158c1b304c61e540e184a5103507be0de88dd0a8a070442481c310361a4c0d982d505b2240c4ba859112e610942ca821512be1e4c25a8776833315e41b4863b06ea06f40df814912ba18f42c183730b5a146c4b985b1033220c2063c0c70d7616ca0ccc57906d218ec1ba895d0c7a160c1b985ad0a3625cc0e1881b04da16c433b81bd11ba06fc44a89770632151419e81c110921a4c0d98361033209740ea81ef1206078c49b80f5059a09ac4dc82b083df09b401682d503dd06662d681c31036160c1b9851b12e609b40df88950632070442481bd11ba06cc04c824d03322ad46fa8ad2833303d4166868b033125760de81bf0c8618fc4ae463d837a06fc31e895b92b6238a536c23906f1299e137823a93eb116c61d49f3898a04d24f5c5a50b952796208886f08f1277e2a981ac935f16ac4d7497d84f203524abc5a504aa0892364c3eb047e1b22498c3a308520e92482c3210535109e1e58427079923fe35586390e3e03c409e828891830fac40347af800a000c3d748b78ab21042086c02102191a361be80db0d1a13f42c38456913f094412280be85cf17d417385fa9113116c21f48838b460f3243dc01f1bb11cae21f8e430c8d0be62d5835b06062824501419786620be4395819690e307e42cd484d800a023a425c46d1c4920fe1b781bd06c2070408a8957022d20ee23b8e08906f11cc23a8a60905706f40e080d7057e045240ec475054e3822405c3a7100307b42ce47f7838606f405747358b560df40b847018e022ba2389c1c3037a1004057470189fa29c237dc36f06d20dcc1b0881909fa27a201cc3a900710a4e15381e0850b06f40e080d90525084631785f683b317942c640df8296053201cc03900462a52060c62f0b3900e61b781c3037a06fc1b4837306c21bec01c880b10ba1c4c45b89e101be23040e489ea80730dbc1b4837306c200e438081d880730dbc1b4837306c2030401c81d984220762060c36f06d20dcc1b080c1137a262c4f540c193c21bec008821101821df44f880df05091c4e0e181c103da00b402b89bc8df7070c0de81bf03821fdc4158837007203044f8883f0e021cd415f89e50df611b41d189f30e260e5c00181c3037a0f8404e80af13bd1d161f080ae8df7004437d4735838206fc41581bd106e1c04060883f13e22134266800506de0d84162811708da38244fa848f13e60e64389c7350e891c060028003037a06fc177813902be27a2060c03905421c4c00281c1037a0a8408a89e5018200e40fc836f06d20dcc1b089ea818306f40e088b701ea20ea01cc9e10386070401c8057137a) (ReplayFast.packedGroup 6 0x2cc2d680c900920bd403985b1096e06fc42d8517036600bc3bb87930205048e2d680c900920bd403985b1096e06f40df80b310b6145c0d9802f0eee1e4c06f810391be16cc10a40e188f2105c30b80e10b4e1632070c5710b0610342468b00805f02cc0de80490a6a235c06f85b30a66236c17a80730b6212dc16c81c3101206fc42d87d90ae20da42c1857906c2038423c84170bfe185c31587ab005e234c1ce88a10b4e05c4259865a81c302cc0de804905ea01cc2d884b705b206fc42d85170fb2027403b853f0632048a06fc58306e616f428d4073819206f405987d9009206fc070807301be14cc29b88db024a0522064c1bd01661f6404e81bf06d215e434986951376052413288e280e706f4059804905ea12d4469806d0b1e16cc0de80e1038620242ca88b5005a0b5406486cf06c607c2036c1bd038620240df885b0b0615e4036807307be2352070c1bd03862024212842311be163c46940df809206f40df80b310b6145c0d987770f8601240de81bf0166216c28b82f5013a06f40df885b06d215e40c888e3096617bc46c80e1146d02ce02482f5038606f40d981bf06d215e409d85390ffe02cc0a4869301be225c212810306ea12cc50185a7029616c42f785f11126220428884b101ca174c519876309b611720a5c1bf009204ec06f8539037a02cc0a486930af20da408183751406169c17a82d9096e070c0df87ff112e10940d985830af218b43d587770a260f5c447410381660d5207cc7cb0cfd037e0df80b3009204ec3e9809d0b060dcc28d8077018f195c59840b3838606fc024813b0ffe06f42c18373018e225c28d814d0b7a21e4059809b1431031e0df804902761f4c17a809d0afe15c41b781bd06c2070406f80c70b62078c0928887023603d453286810205031e2d681c3037e04ec3ff842504da1a6429c82f5036612dc06381bf0fa6145403b889a81bf012409d81bf0ae20d8423c84170bfe03e42d8814b0a2a226c32580de8297012417a81c3037e04ec3ff84250a720aba07cc1bf02761f4c17a81bd0382078c09288870236176a06fc1bf0fa60da42bc85150a22226c44982d30965031e3bb8793042901260de81bf018e2374024897301be0cf419c8149029a245a06fc1bf018e22540de88dd0fc6160c1b9804912e6146c03b8955063214742d681c11092037c4ba84b705b203e40e1881b013a06cc0a581490a8a19fc3e687cf0eee098c20e826112ca170448b414b8b060dcc28d81c3103606f446e81b3029a16f448b896504c2150c20e832a82471b94316407786d215e44b140498382031c42480df12ea03e43f181bf112a070c40d81bd11ba06cc1b48579009225541ba8e570965012613684b705b20c64024818f031a06241ac807712c2048a024c3190a3a109413684b705b20cac2b3818b030e08ac024816d02e5037e07c80c70fc6070442481bf112a070c40d81bd11ba02742bf836f03660da42bc819501be0b5416682d1120624dc497859103c625cc0a484250a8a052c259844b0b2a25542ff895f0a3a12d4350414b838221240df8895037a23740d985f30be225ac4aa85190962243a07cc0c70fc606f446e809d037e0da42bc86930d2a26ec0a489550c96254206fc0c70376065406f81c1109206fc44a81c3103606f446e809d03660da42bc83591cda2584747814b120600b416b896b01f212cc4aa851d0321052e06381bb032a037c0a541bb8fc606f446e81bf067a0cd40a481e3126d06560df80c7112a06f446e83690af20c4c18c892f0b7e25520a5c1c1109206fc44a81c3103606cc1ac802f0b2a257a017c96100ee12d401740f98bde255428e866281bf070c40d826904da240c2c88972818f02740e181bd036606fc0dd80f902720c3c3ed8811018e15742b18561096212ac25a84b711e223cc47388f701be04940a4814b032a098c134826d1172164c47a4195837a0b542ca88b8829715fc1b781bd0f9e1f1433e85ff089617bc26b41258afe15c41b783610c22040e4f2844a81bf06f43ed81bf065a0ccc46581e30291031e0de80f90272070c40887db061e06ec04e81b3037e052c45c802d04d20b540ca8149018e23d434c842501be0cb446581e311ee040c06486cf1cc218b2081c2d504d200b40b681250dd6181408140df85aa09a4016835901be01dc23e40c7838606f440881b30b060dcc28d85bd029a23b405988bf083a0c5c19789b5018d06560dd82d5038606f409c881104d200b418781b30b060dcc349833301be098c1ac816d0f9e01dc064855f084a19fc47a85ad0a35052e0de80f90272070c40887db037602740d981bf06d215e4198814b06a60b3416c82d1119623dc462859111ea10940f18149032a17fc30a88f30a7a19f43e6877703de16fe2f884b2832b06f40df81390fb6078c0a481c310221094187857f036606540f788f90cae2cfc33187c10f8625243bb867b0949078e2bf857106c2184c4f2877a829703e409c81bd0fb602740df814b065e0cb419988bf119605240f185bf09a217541b78361058517563408b3089a315c41b084d08b7f0da42bc837504cb099425944d188f2105c2f180c2829b160c1b985bf0a35052e07c81390662070c0de8811013a06cc0df83690b0615e41b9814b04c209b445f88f512e2146c2c985ad0b8216fc47388ed0292280c211854106ea))) (q (ReplayFast.packedGroup 6 0xe8a18bca4108020e8418b83a48dd70fa440346e5868606b2367c3e91bbd1afe18182248d77035c66446a1984e036461a469d98ba0364614469798ba036c61546678cce036c06c8c6e8d27349c06c8c7c8d1716041f486f28cff1d4c458467380362efa326c01b0c99199e65480d719bd198e2ab81ac888b0f84222465b8d021972326c01d1735192e66c80d7192919062ae8e230fc105ee0bd831f0c7b0c9c111462d803600745d2462b803600745d541b783c6095420281b68c2f1c2439086168c37116c630461780120cf2309ce33014518460a386730e41157e004855f0799183e23d82ab0d0d181611e83e1062917ce00e8c2c8be314041e645ef85b60a6a046c0cb011917b62668e088bb7002410bc6b7042e3a1a2eac2b503d516fe3a4876107b507ce24381f28b7b30ac06b8c288b67093407045b198fe035c663459387520e5a2c8c2ab1215163e10088528b0b1a243db45758b0223fc3b0843e8adf11d4332456789b60bd20a5c14b00a515962b48575081904b6096804e8abf0024065855f0a9a02ba2afc0090abd158e23a839a8ac311d471487e08abf032c49580af069b0d340d6455d88ea0e62098c473073504b609681310992014a2a2c4b908c5150e2b48573093914fe04680910a5e39f229cc22f044514de05f8e730afe127229ac549120d14ce24783a28a63017c196837907e60f2228ec3cd0792151c29085068a330ff41964055800a0ecc02a4517837e070c046432183f602fa174c321063624fa0dac1b505d11456703843c8a270d7c1b681fb124914361a7861e8a170cfc05f432d87a60cb226bc3a90731135637381e689a708040f444b7867e12da268c2b3135207a225bc34103d511ae2b4856b08d512d6340865283fb07f40f444b38a9a06aa258c3e7182d12ae13980d2894b12041d783a2866b017419a447d869e105a234c24f1349119e33a861e88bb136c1e04425849e079a211c3ff083b0f344fd83c888370ebc24283a287ef147c29383ca87b70e6c10b844084830f6c120436380ba07dc19a89e303e50d661d983a286af136c6f3435589320e8a1a9c4690ae6119a19ec28b067707840acc2ef02b10ce61f08968866b08d4091433185ee1374704432d87aa0de2195c507005d0c6617b84dd1c2d0c5e4cf83cc862711d432c430f845e091c11042f58eba10fa174c6930d390b661fb880e85af016c2c242d5932a07aa03ac31900e901ee009807a85a7168472c42cd8496079a067c97d019d0abe4cc81ea852b007c2b7426d81b22532132c997136d098e137897084c3169c4bf422b80c6262210ac063130d07de2f18e4883e7178c4c041ef849e26820a4c5ab0291078e03189568377019438941b386a222da0ccc351148506564c581f68323019c20d418f85da25e20c6c3450c99062e296897a831316ac4a9404d89920132044c52b0111061e298829482e713342368456829b07a40f581f503e628720a5c2e90261052603583ca827b0ca42948374824b0a640e641238b52266a081c50d0ad2142a07cc47b0731038615f81ea81bf152c20b40c989b63a1a063c1bd0382001408b40c58cb6195c2f1835681671014441409f8cee183204ec20b039d00be0de81bf02c600bc53e40778c5e165a039c62f0b3101b637f839a809311cc493402f838606f40df809d009200bc09f813d0ffa01b4434826d084a01cc03b85ad013e052419980f8813f01dc2d68073037e0124017813f038606f409e87fd00da21a421286990fa206cc1b48579013e12943c987770a2a1444436886306ea12cc32582d280ef02741b4857900ee12cc063857906d212cc268409f837e06f43e881c1104e12ac25b8865024a21aa03bc073037e0124017813f038606f409e87fd00da21a4212826d0d321f440e08827013a06cc03b886d0a2a0c4433187c30eee12c425584b710c6219443585f3024a21640a482d10ac901de2bc836906ea0124017813f027a01dc2d48a0280ef06fc0de857906d20dd42ef87d10c961632039c049005e04fc0df81bd027a1f442b883610a6614dc26a84d30a6a21940a4886101c206fc024802f027a04fc0de87d106d215e40398311061a21b442c85ed096501ce0178049027e04f40de81bf0a6e052429a88610b8a215c19785ad0382209c3e8853310ca049443582d903861ff40368869084a09b40d98e4480db0124017813d027e06f40df858306e6146c03685370a6a05242de886080db0124017813f027a01cc03681bd037e1f442c183730a3601dc43683110a2a1a5404e81b3121d01ce0de81c1037e209c25a84b710ba163c435406d805e06f4024813f027a06fc3e8858306e6146c03b886d06221a542d681c30ffa0704413809d0366157c20e842310c2217406f85c10b1e052442b886b0666098416c87a6805f012404e81c3037a06cc0df83690b0615e41b982f501661f6442d8809019201cc2d882d9005e157c212841d11be235c28d80df0b8225bc2d68149117a14fc19d826106321e9a017c04905ea01cc2d884b7036606f40df80b310b6145c064802f029214dc3bb87ab05b218b2017c04905ea01cc2d881bd037e02cc42d85170ae206cc1b0802f00da11e42ff819880db032402482f500e616c425b81bd037e02cc42d8517036600bc2b3822b0386202409188d70206053445e8261013e01b40624103837a) (q (ReplayFast.packedGroup 6 0x237600e8580918b383c0e848a18b4e39e2449cce701ae32c243fc45b003a00243b0873f111210f4266846d07960e8c1e783a70719202652b80d714f91e3e4048ca08e6f2cb43b98be0820f001408387371142116c43f878e90af1aac38f8857128921fe23b889308791e3e077878f10fd228639b810701de2282449c2a71125228663188a111b91cde083873701de231422d8d67055611dc21e875900aa39745bd88d3824203fa462c737188522be1e88bc890ff01545c84107820e1cdc0778d551b5201544508b889013035c66e4107820e116c00e85670e6e03bc45b86cd1012035c02a88a116d1202602a88a116c51b3665780d719c9041e62c873701de310c2de84db0d9a21fc45082d916b5015640483590416041c02a48a18552001400b88918d5e1c24390889090ff21fc00b86d490ff0ecc5ae473781de001435280d70ffa1ec40fc85790ae2073c282887e8d4b0014457461b800a28dc3fe40ef81de1a9439a8db681df186c00686a510d61cdc0778b73114234ca39bc009152a108a30dc6a50e6e186c079891b0bba20243c78b8e90b7177429446a58d4a216c69346a590b6234c30d8737116a356c15388c51b6e1774450862f0dfe2e2c3b18529024211b414686a4918b00342d288c490b7239c42d8d1c81df1cdc30d812101de34ca473c85b116a1cdc00e867991be34da077c6ff0e6e116c00e85dd0c5e14a43b1828d08da03bc33c843c84c700143fe87b103f2160c0e7826300e5238e0fc81d090b71cdc30d88b5003a03cc3c788091726237c5c4478f88b6007400281210f1e1da40f6863910b607423c7c7690002384c361843d0f1e269a45cc0170d5d1cde30d80f3116222e434b445d89b61cdc22e48e1854e24623c1c2f709ba03ee3c186ab1d0e1bbc38f80fa9173003445c88d691bf136436ac5810da922e630d88b9002e237236ace870ea61b5246ec0f3186e20245ad48b99172161c48d863b001a316426c85a518c20e741d288db88da3a1a46cc1ed1271234e30d80f3000a1ffa45cc8b918c9186e30d801d0d3a186c00e800d11a6235e2c685dd18c1234e30d8017003a006c2de88b911a60d541c588d707662d7a469c017003a006c1c588d311af0bdc26e88d5923a1cac3ad869500ea1bbc0a248d3987e20245b246198c320d6245bcc8b01ae334a30dc00d0c3622dc462c58d0bba36da45bc587123622dc41083e10c3622e43338dbb1b4622fe6f287ba8c3722dc00688bf0b1a178c2ee88c50c3637143aec75d1239231606b8ce2917f161c48d88b71172208406b88c5117d232e26d8806918b0f8400685a5118a1f3c1ce8da6918b00341ce8c60917f339c2de8cdd09b222f63ae88889173161c0068e0a916f32a445888b5001a002463e8cb114ae16f422d880916c622dc6508423195a0e741d2846d0cb122de22d84d9087e1bc43b048b5801a15f2458c13701b90cae1b0857906d20c2419548ad89b63562455c3d1175d22a60028c7d0ffe322a453ccab01ae3382451c4c308c52286006839d101d226e2a884168a5318bc43485f70a52118a1cec39d02e1226664680d719a911c623888749107061444186aa8c87190c30647cb89ba0bdc3bbc1850f961aaa1cec587112e18bc1ce861d8eee187244bc62f00ee167413f873a912b1abc30b48938eb21d846e786891123077c34d87f0911f006c357488d80362f92443ce150c2d220e37081009103332c06b8c8290ff084c017487988ee1454428487799f2177467b42d5849e169416a48738bba21a2436c2f7051521ae2d38e5890d318bc2fc486787fe168c21183a50b1a14742b8857f126921961458861847a2176177818890b70a34077485983be215e34d828683b70a340ed48538466074a424c62f0c3920e62d48224906b0f844d7480984160ecc4048054900b137c1e042d984160ecc49c82d8822304440f447ff8ffe2012419c62f03a604f62fc813d0bed20c62fc85f70cd2118a414c3ab0a35209e05f889f0602087240dc2fb046a0872408c00d1cad20260c7859c900b07e43fe81e903a2073c4d983610b060dbc14e87e700e60b123ffc1f908491ff63d881f903a228e40e747e5855a077a3b1c6210c3a1d8c1d247e38b4a1dca35dc34508f114b629683de821f1dcc119851681c3093416a4095821e0252026c04d01c21aec410855711f5108e2d184228f2b197c3ca47d9847a076e0ed81d08faf169c6ff4795851a17ea393c2a70e4d1aee410804d015603821ddc34f0b8a26aa159c6bb190107f615981fc809b0afc24c804d06a905ae177828a821f102412a817f021e247a091c231024501360f4804d023505561198bde82870a9c37b40a7847e029a051c2330f8628a204ac1550f2902461e780050012024404a80b702d6028c1dd814285d30ba452f829a8fa712341d24407880e0fe41bc44938926101c1d246118c220a2a3e8c4db0ec21d4c36a86908f9f136c1e18e5511111f3628083ca828f032c04740fb828e03ec14547cb8ca2051a0aac1e304aa10240aa891e8f8b0ecc36647c384420bbc37c4519879a14641e547c187620e8a3dbc18515450c5e0dd83168f5b10040dd89fe8f5727fc30282ae8f530a9c30b47a1854e381219ec7090e420cf23cac0090812078c0bf8255016a0d0c4ef479382b6247a3bbc6210ec70d2c4d547138556027a37fc3af0906) (ReplayFast.packedGroup 6 0x271230bcd4b0552185a443c00d1cb23662131c73708b6007403a800d0b52098c72c8925110d1f3e3e7886f07ce358a443ce571a79098e44380750b520154006800504c633b2443c0750b521cdc22d800d1012221c453ce591a6915d603a85a9087204dc39b80dd08b600740b6888f0aea19643558617050611b431c82a102fa03b607681831127047c08d480980aa34423f8c7f1101238823e6ce2307311a5e6eb8dcf072e1a5c0ee46698cd2240239bc075001a395c630472588e6176a370c22b049a053c1148221060607fc4c84529800a098a28ac5290a2917c62d387cc8b7b169c2f84515820e15bc39b845b00aa14522b7c8b500e914564858d98820f041c23a856f0cb10c4e370813f0201098e0ea8e790b7901d603a82630626224a234c4730a2a10f43ac87611b9e1a2440487f0862711a4392801d08b60c4a392c26318c91a5630583a70c4e1672234c69504c711a400e82628a53007402a838b070a190462b446980ea14a4325895308d214a413180750e4a1e3c26c88890eb21d6c6eb874d114e0f9c45448a78b4a229a454c39707020ef2404c28d05062312392c5ab08d1145623985151c41163e146872488d3254c294826308b601d400688a901ae2024159858f02e233846658469110e23ca404c00d000a2024671817119ca221c3fe8cd28b1f00341598171199611cc443843d19761d646eb879709ae027c2c78b66915314a4131845b00ea0034656817112ae22044aa88871151255e3528c8b110e32ba4aac00d195a05c44408473110e10f464587591bae1e5c26b809f0b1e2d82454c8a901ae25542348cd292ab001466a85b115021ff24a9c52900ea250602a8c9901ae336a294c26308b60c4c4a0826308b60c4c2944927897218823ffc5ab1a3914a629487fe84af0aec12b81ea8fff03cc02a80051a961ffc6884529924e098c22d890b054e01546cb858700aa10e42d585a51b3214a46c4828d09b20a1c7038888928301546b8492784c6116c189826308b601544858903801a365c0b88d9891af33e43928b7e8b7b353468a8af50ff9098e39b8075189e16f423a892711ae1c24390879d04c5216626c83e71309098e00285a518c230dc62f871318c6098c62182a710b1235e6278475124e1e7407987a911ae310c48180f312821c4c3528c3892831a9461e48d7801a235a493ce3b1c2a15741c187e0920700242348983049e08940f383010dcd14a631788690a5213042bd807711ab167413f851a8e6f015462b410787160e14320407580ea041c00e8c64820f1cdc03a8c6511aa16ac2d28dc1020e36aa46ac07518ca116c39b8925001a37140b88dc6910f11cc154888708791e5619c84408e6f01d434ac0551b3505562d1817080eb01d426e8c4f003a116c444876100ea00246818ad30ace25346ba8bcf0b561dca03ac8e705ee137403a801b0716235203ac15500ea249c17b84dd026e11a462f86950dd711cc4a04695826e11a462f82f709ba002434a86eb07ce1eec39c874f08b21e542c385dd126e2faa03ac07511ce310a395c7950d5501d649384dd05ee38640aa8075003a116c44483190e56159c3b0828d0cbe253439b42118bba084239bc7370b0e16ac2fb862f1b511cde00489030e6e34d2481c00d02e101d649384dd05ee38640aa8075087e0e2c1c383570d2b0034481817118c501d617b875b0ec21bbc3d9894d0c8e1a5403a814492a3007445e494d803616020aac2f709ba0014630845b11120c643ad828d0dde386c699815503a524d62ee862f0be911a62d2800908d2093c112893503d51e5638f87b50f2a0a22493c055124e315a3cac7950c8d252664f8777182524de12689a5126d1b6e68b86db05560cc241dc2ab107524de0a78875126b0cfc184492f855611dc441492789ba22243ad86ef08b601540028d111ae20bdc18c8e1b051a214c5eb456f870615ba492c4730cb11d7626e84db1b21041e1f387ce80ab10e40778055020d0e7622d8566820f041c077800d1b020e74627845b124a395c3ae8d82924b03bc6bf48eb8ace35d21cecc4f19b2116c06b890b1929041e08380ef00ab005c02a410781de00342be86ab1c26313c6c1800d08b6222421e84d908da35fc083839d074923662c087d0916315441bb48958bba18bc3b1469d9b06173e26c8888820f002456984231ae901566818055170903be08385cf01de2254153869c8f871f0c11146678b0a1922077c89501de041c6dc82a9001a199c6938db71cae36ec17b8e210e361c846e7888f03be23645ed4895820e349c0838d5b020e001458a87fc8d3b007434e8d268d2f07b447545cf8b9e03cc45881070d2d215e14681ed1bd91a7600288568b9f1a74083c0ef020e22542e7801d08b6242c69a491785de3882487cc031cae2ffa485c4770cb1241e22d801d0acd240e2d58c5891ff0bdc47048f98662220c60548a38bf617dc1fb88a291ef11dc15586ab1d0e1b8438f8101027e214247ac2ab08ee0cc2478c5df1a79173e08388950b9e23c469b88e788b6239c48e48f1820e23c22e7c107001a382c2ef8d328b6f173c2db48f398e6035c65d48f198fa035c6624895820e30da43fc7151c09186e4f68e1a820f03bc083861b0b5621fc0048c63146e0aa444a87730c59186e08385ab0c3621fe00e858110fd186e30d8c4291db0aa470248e78ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9a123c37d10d5084612380be81c308ac03180e0821f08f441c40fb849a08ac2ea84668193041c08780c9003a0e2c1c4845d18aa0dec6d38e5701f6043c064801b002e0e2c1c4845d0022007462a866f0632137417b869710762c3c3fe40fb821e03241c5838908ba369c00e8c5501f6076e1bd857c81f716dc18c40c9821e03241ab88f71b5103260ed80fb070e0dec064886f0b6216141084387821e0d5c6c441db81f6076c1da837b1cae11a41abc567070e0d5a234c10f08d2355c47a8d5888d3043c47b88e105ee36ca1dac1db11ee36620edc0fb03b60dec2be80c886430ecc2ce40c98b6e0dec2ee810f056216146d580c9172508462ee810f16e6032468e41db81f6043c07982110642192c0ed8d46864303cc3258d0c8423176c3ae84691b2103ee08780fb0422236447b8dae84231e3c07dc0fb021e365c10888d90f6d084646c8d2081f7043c07d88f70d4903ee108837b0afa043c07d8da68423043c6c686470c89043e083810f06fa015419082110022006c00b800f00be1dca159c4c10bf9084608783b50eae0c8410881370b560acc28a875b08ee0aac4418331184114562d5813701e61c9423b82ab11060cc439b43b5821e08441be813701e610e403585ab123617a431d86e1076a219c28a81f903d20b34162836f14be285c20e81cd0b320fcc3f34515921e24bc69e43b58f1e0846083837d10d60154190865f0022005c1c583b50a2a08445c9451596aa14545ca465f86fa043c43586cd0bba18bc0b885a30cbe16c43b18d3708da1eaa32fc65f0f06366a366c32106fa21ac6e28783171d043e0838055021e004400e86cd18ad043e087837d0fb21fb43d68e570f9e1f2c23b82ab11f11f2e6b787cb18111fb63e788f71a9d1f663c787ad0f9e35ac4978c068f1f23dc6ce45b789ba11a2087c32106fa01ac2d5857d02e21e3c2db80110036005c0878b4c8b6f16dc3d687d90f9f1c543e747d99ada1f2c60347cf854e238443081e08f1f2ddc68a8d3f002e1eb43e58bfe8cd31d5c68a432186fa01ac19080550042003a190c055064200443668d10864301ac190837d00aa1e3c3c485ab06fa04dc07984391cf219a4407835907fa0fcc24f85730a0e0f7c0a4478f91ee34f230cc4330fcd0c861be805500d616ac2be891b02e21fb4190819509a6186468a43218b6e0d6423687ad0f1d095e114822b04ae07fc19047b783f208a45868c190a521f2c2be8db08f5713747434313854e11d43558e87062623823c7c78f0f96220c1538d6c8f1f301c61182a706611dce5a289bd0ff91d9e4078359076608042a7859d097a127a3adc75b0f962cfc3d5475b984a1e0c5ab475786fa2282370c5a90dc11cde1598c148e4b04dc1be85ab1cae368415984dd05ee252238cc05d0ee51b6e0ac88508d9b0dec09946a59b5e159c22d8c668d2f137417b8515123a20ec3b0868905160a9c6048cf917961c645bf466f9a46349417b88788cd303cc36d8d18819318bc45c80c90ace1c8423684590c421d9c434465f9a2206545c3464b8c5e178c064856708da1164732862110d21a0c16d82c08c8f353468a857d054e23840a1800b000e1abc177828d10721c243ec40fb8ace03ec22d8c6881f7136c17b88e101f61f145be44698422116423446458b6e176e2ee84db0ace1164434828d02863544234c2f708d116de6cf88ff1a9916c631787b103f2263403983ab11f9163e105802103a1161640783b3112d15be03182228a53001c3fe41db854e16a42be800b000e14a42b7888f05de1c243908839050e08f40ed44678452093412b89928633007462d42118c5e177417b84dd123a0c643ad8761051a1ecc34482110516197c15084670c8915be00d88e08a2b0bdc26e87b688d317744348935051a197c14485850c8d0ed61be8932862f10041d242b380c624da03ac065062d015628a80550c9615bc2c780550a2a01d400283b50e6e116c23486cd08e610f43ac8dd709ae373415986a50ffa065406b89c885670034159886f0b6111a639b845b076a15bc2c780550a2a01d400680050d9a11cc21e87591bae16dc2348dcd113221bc6b245b7801a0acc4378dcd0b610ed61da80550a2a1e3a2bac5b70d2d0ed61da80550a2a192a1dac3b500ea169c00680050bb639642ba86a48bb7163c1da873708b6015428a80050bb611a445b45db801a01d42d3851500aa3964366458f80aa14544a043b58e6e007403a85a700aa145400688091cb21c944404263876a012a02ac26300aa313c00e845b11d501561318c4f00aa35c400e80750b4e00342ed84731cb23602294c10f17a9098e03a85a90a52098c21c813701ba01d400680050ae914a603a85a9001a01d472c858f0a52098c39b845b003a001433484691aaa1f3c6b246698ace36a230bc5a9021d163e03a85a900aa240c294873700aa185c70a888909b63622294c005001a01d421c813701ba098c2d385290aeb1ff40fc876b06d2074473c829c8a530024002826300ea169c08785290e6e116c0068e590aea11cc234843d0eb21d5c6eb86d709ae163a2bacd670aea2f822c7cbc916f6163c6fc4529801a01d42d3866900aa14a2334c0750b4e098c39b845b00aa00140048439021e221c30b8d970cde385444484cd0796109c334828d1bf22f5a334c5df0b4e074c33488a2916b133444448a9852e) (q (ReplayFast.packedGroup 6 0x283c08a82a1018e15c41b4858306c20bbc0a8813706120a2c390875102d6133427d818d15ca103c0f787e3078505ae09b85ed00ed0546538809915f210e42b881c3037a160c1b08465099a1c0427f840f15fa10440f78af10fc619dc4778252818f01dc06c836f037a0d840e08151022d026e1698077050a03640e181bd06d20dcc0e087eb0006031c0b5811508da1124150809b0f56008400f820100ae079c1d382190476096412785a904460bbc145871b1bae0e545088393143508661bf8571037a06fc2bc850902be08642c647ab80ee0a1416987eb02d6031c23684490b060dfc2bf83b70f5600943d8858d10e216ec40047ab80461eaa04dc2a1002213f440480230135202627e82a100222024010809a90130dfc2bf8583076e00940fc858d0b36168c40047eb85a601dc06c837f0fd6202400747ab8f5616043a484d7139520262b8857900ce04cc28448018b060dcc28d42d386d20d8401782d306121fae70180768f1b0dfc705477d80ee03641b781c3037a0d840e082150f190b4e0de807701b20b4a2f6c02f06fe0da41b0894306110e563f1839488cb06f4169c1bf00ce05820b5c07701b20dbc0de83610382031c0a8c8150229026e3be828b05de00bc27d836f06d20dcc1b08aa105ee29a203bc09b00ee2c6a09dce870d5e1334390816b005d026e0de81c102a2035c04d884d0275026e169857d013504ee08b811508da0a8409d42d380ee054406b81bd037e07040058161022e133451d801d11b505460a8809b048e0caa0a8c077150a2c344838a3a813701dc58d809b071e01543f5407781360e3c0a880d70fd605442ee80d700ee213448d87d680ef06f40e0815101ae045408b861508da0a8441585dd01360e3c03b8ab110ae20044ea4077837a070406b8115022e11b4150858306e604ec001800b05a6146c03b838f0afe070c2c181c1076e013c1058a9482a30cac04d838f10221fac1958811037a070408a82bf037a07041958811022a0a8431785df01360e3c2bf85710b0615e448d8e570a0a001c01782ef02a20edc2ce81ed05161c6c6e781df156905462b885790a0a00bc17781c1037a045c236811505420cac2ef809b10ae05444048e08813717b406b809b001a11923f5c57f0ae206f40e087ea8bdb2bb404d883f037a07041bd8115022e11b42f68e57109917b6150837b0276119672b832a827706f40df815f02c20bbc2f6409b946e20fc0de81c10136035c54d8af5053e27f408a811700320a84236845b087a1d84344828b05de00bc2668e868137026c54240e3899a0bd204dc83f038606fc09d8a9b15ea026c0b6855b13f9026e54d85790afe11940e181bd037e0dcc1b081c108b6200c431882f01c60bd426684db161a06ec2ad836b143e27f41ff809b017221f44ed898b04b904ee1b4836f053a15e42bf846508b604ea430c77d051104ee0de81bf110a230c09d81391c2d20fe0de81c115d220fc15080ef022920fe41f8a34909b019c195483f81de2c6c41f837b10c2219400181bd037e0a2c177884d02be2284195486190ca0a1c146886090cb00743be486191c62a4a195c571065520fe077883e90af15fc1b781bd06d2070408a811705420afc30a846d09322ac4574815100420a6c418415183860704027805103da0e9c0a8480195d2009c2bf8583076e0ea44008150909b00140018571037a06fc2bc802f02be1412413c47508f62c723fac01514c500ae15382ad15b900a60e181c1005600a43fa47e3904e2b943f18af0904f0fa41f78b0890370f8439c4809955a2ac426d8a6a8fdb298452282a914911f9e0e181bf001221323f1c3e707d6283a3ecc1c3037a0f841f580af13811f5e2b881bd037e15e40b0815f060e140a0f2c36f06e607923e7c5830af2240454a47cb88ea3a1a25ac5e309691ee600e801b13c11ede02a8b148f57005c00e89c284b315c40e181bd0b0602b405782590819198626682ef005d0dc61b88a250e4a0dd22e9c27d01a906ae1a48119035513862e9866109c10fc61c883f08f1f079c160443784e60882140c43705011e0e193821c8f030174119821c840708b410181ce8ee70c04112472588c21b32285c2db0a15094e2f586770e4902560318095001d084612982108ec71d8c6668cc309b233023b1ce5b09be137468d475f94da10523aec75d1ac2334426f8d528ebb1d7426e84d9199d1d764568cd68eb710ac2e088fc8e6f01ac2d582208e4b19243da87808dc31b8408146e384861b8a31ec0670c7a057a373cc4708b6357224fc4a1093e12ec1d046e18a0e14844d7408584f2021411d4663815a198c058428185020342366c5e108a91a961a38275017d1a5e2428135022912d62d084b48bef0f441e043238bee188419185ee8cdf0eac3dc85968cbf13743bb464b9c9e1d7a323c05f001d19163e78469802211a230bc9450d36050a2f8c7090e4221940f045db80c2209a1dac05b076901fe002807e8bab018c37045bd80ba185a2dbc37d0fad16c600a89a68a7301743f141b78b4606da07dc06301f514c602d881a8a33017429c430f80ba0c3a28ac0690be1099603485bc845708ac13244c1847e1c9a1dac3b509ee1462234c0550265099e1d7826688cf13340b443b58a3213ac298413386fa04ca18cc063001e162418c438783a6215c0e7431990ea08a40a780fb067e) (ReplayFast.packedGroup 6 0x1ba07bc1bd037e019c2bb87d6805f0544016802b005e0504513402f808600ac01686af0e4216043a987610afe0dbc0de83690af20dcc1b081c10b5205045428197005e0bbc5378851150e07943f9846308b610f442780f711d107961bf8170832f1c8c53a4141837a06fc03383070aee1edc0af402d805606fc0cb86a90dde00a401683d1028228040b687d51cae287a0a0c3d1008606f40df818510be05b451b402d808628cc508816d030a0504330802c832f2a540e181bf0ab627e204ec021013905762ad8a9482a30f4458240f589be379a04dc4df0eed01c60328a3c80730ea4358402d830a2092015c0430ae206f40df85830072019c01582ef02be08543f380db00aa26bc0c487b902a203bc11e81970d5e1054384824f05262ac2015c039005a01c40158b0480e3026c01c8067005a01c422484cd01ea05744a88a2c82bb019c3eb8043107616ac4a88a3f02e228ea07ac03900ce026c3eb802d00e204dc09d804315a216ac22486fb00361abc3908851163a05c458d409b807200b403880430ae2160c2bc87e701b6057402a850302a203bc3dc8189135e08f4470819704322ac2038c067037a06fc0a4816101b60154580406f80aa2062016c03900ce01c40168011003a026c4f0402d80e20ee4016813b123227c2016c03900ce085402182a113f200b456982a7156900b60e181bf012600b4037821303c901c601c80710542006c1e8832a80e3070c0de803900360f4416480670772085402181bf0656103407a880d10be01c418688ba881b070c0df81c1105a1fe4038883d061b084c0f542c980ce0b246f2830c8657019c354874d12320c3657083c1037a06fc26684d902c2036c56842c9808623845638de7037a06fc26684d902c2036c55842158ae206f40df8579005e21540af41bb8cee253a09cc64b0d5100e61b08369061215c42bc802f0a12062411e89af07c201ac02181c3037a070409c8a6f0072006c18a8a0b042a06ec5528acb0d6205ac1d383a903da015c4e740398086070c0df89f1005a01bc047809700720c5456581bb141504e61b08369061215c42bc802f0a120cac09c82858bc2246a0cbc043038606f410a8727156904e61b08369061215c42bc802f0a1226bc09c89fd027700b454a413980860d841b483090ae215e40178509031208f41f081c3037a006c5428b3d062a0bdc50f88e1042a2af2015c0db0055031e12789f68137070c0df809a80df007c03780c68087010c52b402b837a06fc015409b811e01be3e78516805b070c0df855a8053018c014402b89fa01a40b040298b5200a40158e791c062b642d48029005639e40e181bd0fee0f8410a8043005a291455486e70ac22ac2016c029005616a473c81c3037a085404d80ad047a1fdc1f08e59005a191458d402d80862934232840d095100a601481c3037a02b412a8791152900a60e181bd042a16a4021806f00520dec0dd80af015a08f473c8a5d06f600b42d48e7907c204e409d8e59054e078438487070ea21c7c59d885105de1cb4017413b8b520dec73c8b0c827316a41bd8e7915b100b65528043148a0dec0e181bf151a156c2be89ef1582380c1558ab108ee004c09d4029805615f4014402b86fa026a014c06f0052070c0de8215008615fc2b884a3050a1c24390879d09fe00b40158aa505562b02016c4ff0b5218ec0e181bd042a0dbc1b08043059202640df802d05de08940f1823d03c22a945608ab908f6183414388c9111619ec1868139032d00b61b7836100860b24016828b15b900b60e181c108f6214440b8843154a00b40ef44ff838606f410a85a90086298452284ff03c208f41128917149113fe0e181bd042a1192142c28500dd119602187ec850b0a14357440d808620dc4138a52805301bc0e181bd042a2b2c014802f05de010c5268aa9054e1034491402980de00a42068708805311240218a4d038606f410a8aa915960a9c1b78361058216a42be8af908ca077c39080290d5d11261be800d06fe1f5c22444658db61cba206c6df146101be02189c7037a01bc0e18215139a273c153840d099a13ec23289d2813715c40e181bd0b06026c0574465838606f405780ad07c208f438581e0881b010c4e381c3037a08544e689cf054e00bc17786f9015901be02189c7038606f410a89cd0b520dbc1b081c113aa01bc01782ef060e0b044e789c9054e0a2c344840d13a606ec4e884750b7d103614587211c2a136c348861101ee2112037c1c3037a08544e68043138e16a4266806f0a0224344e789d30fae09544ec87d91bc21ea2037c4cd13aa070c0de8215139a010c4e385a90ae20dbc1b4857906e60d8428281bb13a214dc03782ef103a273a037c043138e06ec4e88475038606f410a89cd044a088c11e87450086271c0e181bd037e070425486b70ff61804008806f081a26f2224c5710af20df41bf8504881b070c0df87cf011d0e56531803687270a8448442d388b61962142c013002a070c0df89e10ab628aa12cc46d0cc90866127841483df38d40f0416b8e2a07720a8c05515a1031e0e181bf003e023a021c04315a500e64f8801f0072273a04dc0ad04aa103203bc0130b0100e62bf8583071e0edc01c404380ee07040de80d9022e0dfc2b881bf0af2026c01784490f1a394c021409b813601dc14281c1037a036408b84910efa))) (q (ReplayFast.packedGroup 6 0x1ff61ef83c8869713bc1a5426788da099c1cf47fb8a4e0f7a3fcc347067e0d7c1ad823b043916be14c80be8a0f032c2d7407180ca01c405984050a42020c05a81a70a0d1fde15485f08d1f11cc34747f399fe330468d80c918f100f61228251007a174c2b74495892a13123f6c1e107c208f404147eb88da1b02080c18508ea04023f3c4cd1c711f8e00f854a8fb3007461b47d7846a01742bc46478652299a25dc4bb0939152e1be8646836706cc0af81690a4a152a3eac4730e051f3e20181bc8f830154693415b82b6053c1f082ef09551c0615382ab19f112fe25f82948d2f00643554597868602b20a6c2b50299105e504841682b716ac1b5895902b6053a271c8d50b2d0d2e27181bc81bf18bc29486210696037a33dc697023909be13782730a7d03fe07f8e3d03c10d4602c8839066a0a4a199c62f00e6167421983b683330d440cc431186220cca157c0d9055d12e606d84b88c27131c33d456d8026184a16dc2310e0104ee06b813a832f15b40cb42c9861e0b2213fc2db04fd103606c840c82ab0df40aa45298bba2122211c05d084513fe06b84fe866f0cdc29447b9801a1632101c021040516f601185bc838303640e0421585ba08523dbc40907411c462f28710861f169418745538bbe20c2192c62f0bba17d419288728aa318842a8861e8a870084099427d8c4a187c2a1827d0aa612f40de47b180120b523c7c00506d11aee2a785510b9912c62588c1a8cd702bc20586ba85ff19ac17f45398a721e3c6a784751abd1e3e23b847b1a911aee1fd81bc880f154435d427f86360cfc203827f0f1d13a62a484e907e606f23d7c02904490aee26d88c0856b0aec15a80be8ccf199c42847ab8b560df40ec47a98bca115a30dc4dd0c3624723d3c5ab06591e461d483e70d61198e02c80cb0cc51e361bd80ef001d00ae00a802a8efb0d9411a853c84f709ec03944b989fa01a446383c70b0e0ff41f9845508ae06c425c852b0379195615481de8c9f02cc32781e2869b02bc1a680b085ff0bfc32a41a98016102c0d4825b0169142628481cc84fb15b42bd849c81a7000c2a4854d016902a606980a904fa079a3bbc6210c3e0d1444d40e785ee137c1e1874f0ea6194438f81450512039c2c045f98b0e17e23b4c5db02a60c7c0c0411182220e8a054c42d01511d7e239843c8e9b0e241c5845c8e8b26b429f4743802e00745ad472d8bce0dfc7254723803a006c00b8b428c2702e430982ce8e3311b408e471780ca1c5a388c0050e1f1234385c4570e0f114c1d289310a92147c11c81bc876b0c6c1da4701845a02fc1a2834f04491bee263844a8df3167441485988dbf09c41b6835f0b520862261c4c3124d12ae488871110a102a605484aa87ff0ffc0f246db87d60f441df46a593ae00a44fb4591815a164405a459f8eb6167a0d8c1610362059a29ec0670446088418082fb0a791a6618381e28cfb12143e0454180d214044f3453d848602fa0d6c351035914a629e854084ff09fc16e80be8833169c29443f188320fc233dc57b097a0e8c20a46618a92104a32dc30906820882325c2a90ded085619f82148c7f0dfc1be854b8a96140a31ec00d0aae153c08b460780360bd2300c31d06070c0c05f4199835e1d0c0cc45ed8a9a06ba0d8c343036106b62ac81ac8bb71ebc35945af803e01640ab8327011d1506303867c87e314ec1f843338d320ccc2d7863f0a821e9a2e9c31b068202fa2e3c06705a903162d58265121a140418380c48b2310b42e9458388e624b22bfc01700362d122bcc36706b6088c10e85a504b9069603181a5033602ac11289a506110abe213848f055e10041fe845107ee0de22bbc59110a115c626384290379156e2a9849a8a73321c6478473191114de17b8860835706ac0d7453593ea34aa294c4e907950d561d983548a2f0c740b3450b87a235d2284c36706da0a72262c5490749043e08b811d098a043a27fc19b022d1036742826d091e070420d8549081a24c427381bc89470a9c0f08e3d020110de15f8499086d11962ac835108c716a42d2841688930bec31e4437874a0e8c0f581e90b2a38fc1dd8622884708bc121821c883b178c2d0865a881b114c29a8456808f0fa40234211800e1632014c0290421101e01486a4876b00a4285437980521d7a133c02904cd0dce01483b486df00a4294436980521ff216ac02905a90d8e01485da86c300a429c432d80521c62195c02908390c360148406860b00a419642c980520d8a157c02908450536014814c846f00a411b42a580522882149c029113d08660148992842b00a44c841e5805227fa0e1c029055d00f6014803c838300a42e341bf80520c120dec02906f102fe01480be81670194059419780c2068c472415d87d21ac20a8c4730e1d050600f8e7681a3034415284368277066c3608135822e043e16f813481ef179472840eb8d5e1c84428406f87d20efa021c5e7089d00be1f387ba805b13641e040298052160c2bc813b07bd00ae09087690c7203aa014c02900221ee40e181bf00ba023a014c02b005a14540218149135e00a426684fb07c200bc50a8a070192282a017c04300d600bc2c0876106c20da41b783730fe62224513402f8eee0c54177810e805b070c0df802d005e01bc0ae89e880df00bc015836f037a06fc1b4837306c2019c07b85770fce) (q (ReplayFast.packedGroup 6 0x1abc3ce80db0136359c1558d650bc205bc2d28d63118205cc04f40819c060202234c5dd1065119e2b5848486530e0c33f418b83160ca2137c36704dd02a621680a8855f0abc74244438ad6184a0ccc559033110262a384c487e3147c22143db86fe133a042c32701090c8e2ee83228757005c3c8421f99f6020410f8cc51aca178417b84df100e0f841d2819f08c21caa10fc0db1aca07a62f080950e16067e24083f0807f169401f410585ee1a8c3dd409b8bca036c387408199e60204662809b091e0e941f08105117e34fa04dc3b903d2026c0cf8bf517da300c6008bfd05ee137c329409b891a179404d419f83d234dc0cf808918f907a63d8852d043d026e3e989310135067e26f88c11af9026e222866108d6104a044c2f7013502061dc808106fe036c033800f0b8e123c2dd83a512621dac2c384130cc214f40cf81610112129a040c06701b614b425283ab0bc207a4337832106fe036c0078081091210221d5c0db0a5a144c1bf8067001e129438584890eb602041d5866f074207a41f0863707b60dfc06d8067001e1b340d88025011205d405f84b704960872040c1bd01020092223c48f12623a1406c86610a22104a0f4c44b0ef607fc0f4409581b60252204c4f30a210256273872480f70f4403d408180b6036c2b4817709ce06c201fc37b012a10243db806304aa27ac0588221086600fc040897c8877018c41c427384e6127a20cc307198901261f3804887eb030430c807287e312241f843ed8bb614ac3b44273833609ca13dc5d904750836106827a86a30cd4181835087cb0f941f684ad09c10f7e0c1846687b71334403435d9252326a087c5e704da123c2788453022e043c4f9835d0bd90f5638a87e4879b362c2068ca28797043c229434f8d6a1a240b1433b88f60ab43434259874e0962189c62f0a52245430f42f980521afc05f42a385420adc15e87c3050708bc05f426587de08fc257417d86f61e220b1c2a90676388206ec37b1cad02ae00e8c30806316dc018408b941a1052018cd270062037428a82650a0205f4183890d032202ac045816282fb075428a83d50a0209942d38335060e243417c85191406171412e40f18a2a1504045819081db05c4664405f85de3a22018c64d02fa00c406e85150a0209941fa83e106fa1adc23a83df0a5e176c63e4031814a017c5da801b17e205f42d3863b00d632f413486af0b02332c38485f10b7e0a84151846d00620f2a06ec05f0b4e0df473c8cc8818b0a9c23a84a8814b1404183890d0322191c062834f0cad0196156887e80bf10e4052806500be03b409b837d01ba025a076cd030916169c1be88a680cb19340be8d0309160c4c032824719050196052817d1a0601942d3824709162f1461e845b111e25340b686ab0be216fc31c82a101da0a0c078417d8c9a05f2182c0c918ed05f60528d030b4e0df40be85a700ea122c68b417d8bfe178c18240ed82da11b400086d71c7205f421d80ec866f006c5cb40a588d20292134c06b03e30f243fb40a5879a340c2d385810d5e1c24035848b0be216fc15180a50b4e0df472c837d1a7221bc69e40a58b4e18ec1be80311cb23002018c6a91c9e16043c3892107de08fc35880a5006209a40f8870d0f8e0cdc2dc43cd87b601541e680110a95100e1f081e487b719341e6cd0309160f342f188f0879b169c1be830582ca0c121e4ce151c7611cc1ed43059cb2345a131cd0902e2341a06ec87b04c6037202fc05f0b4e100c1e483cd09ea0c12201c05f0806111c18284188a8b0df42af887a8237060c08d43b1876215ec2a24485890a04a408b45458a8a0d62327c5a706fa193a415c48b1b3120a61fe84f506d5122e35787f688d7122c235844e8c9f193c2c6482780c609544fb4825847e17aa411c3810ae920861e88574843f1694127851313061db4162835b067e08944a3821e8eb708044d183b3101e1d6c2cd481980ba1e22190c2010641205e15586f6902b22e439043f1837a0eac1f84445891a22520efcdcf1bae1a042d081df03ba0a8411e81f7088a173224cc62f0bba20542ee8165104212642e18528902b208424c861c8cff0e2c0ae45758b0219fa257c4af0ae901161f3804490231e5c167480d8cee24ea3f0c3e90b251d9624781048e0f1d9438243f187e20e8a2ddc48f04da0364383434d88ee0d3222cc28d08b21f821a6c34d013d09d62ee80730c5e059413a85bb0df1202e23984d690130aa4448445988b221ca37fc6ff10b51d566eb8dcf0732202c0ef4545897a138a082c5e101b21c1c08243f187e20e82296c5e50e1d13962728724879707dc663414b8796109c296405182960142221c4430a89129e24780d908a10dde25383768a77068c057447f94b605a21f8c48106190dde29d839107e21d5423f41ab8aaa0dda08bc1ab022d200602a80ef1af51f3e72a8e828e7b123c06c813486530ca451281488e670d9c12e428985ee0a22223c3f50f9d101e03484fd118e0f1c22384068ccf03647184135826a0472293c5210a4e1142329c6770ccd144622b84510bc211aa25cc23f1bdd0356032834b037a0f1c182873301b60352203c40109710d363ce867111a5030e2d480c3080e194a06ac34d01aa22cc1af882289c3144427042738d66018404180af04e6244a275c06909d60f3221fc43f0e7a0e32133c2671d0d) (ReplayFast.packedGroup 6 0x1d6c11488750eda0b141ad8349123e0c342f78461012e17e43138595074611b4408860a84db018c126822910ea06543b682c5096e0d243c0859083d30f841d383a0835719dc0908846822f22c40d583a481d719dc4c740d5894a01042008075062e0b2c40785870912035203ec0db03d20102029c5f7129a1d4a020c053008216ac0b78c1c80d30bdc40a885080cb19dc2bb405380820dec035806500a601042d5806902de338a029c0410f5601ac1bd805300cb036408b800e80a70b8402083ff00a604dc14f826d046601f40328c95195e0bdc1ff80eb17623234168c01b091503ae25c8c8a80cb03ac6c083ff1afa350c03280fd80362f3a075c3ff05ee03f46b382a712ce2234470407d853e0b1c029804107fe01f46c28cb501d63722136c06b0b561cdc49f83410e66196a07ec5ab075a005c00d832d05b22d2a03ec29f058e014c03e8c971b0e3514032801d18a501f6029807d1ade32e4153887f003a31aa03ec053008216ac17080eb1922122c154807d00362eca075c053008216ac17082ab01d60de424540eb8556061409b8053008216ac1ff82e1158a0fac11e826d062a03ac40b86a9059e0f841778e4f1cba0dac4d7893f145e028407e84ef096610c40c58bcd05a2105c46788cd01760c44468426d80a609b21f5c737031208cc1778bcd003603aa1bcc07d0c550a7e170829f0e220da4170406980820ffc27e840701b601a4346852708a20fcc1fe837880d3010403480db080e13f42408489036214bc0de83f3085e0e82029c5b70083014c60b804100a613242f08da6879b07444d98633053901061f58053071e01041e685e11b5901061f584210082114c22284e088a7014c65287651b5d0106020823f08a60fac0298d7511da1c143bf85eb07c23a14650445387d610840298ca70eca36c21f5c0531aea014c17082d90082369415387a1014e1c241f586ae80830b8402080531aa9111e00e801b17450fae00b801b16910f1635787090e4214421a5c01b178d0b2e1f982ca866f004419b81e485c30b8448d82af8bc234ca08bc0050006123c2dd89310a663a142c383fd055e13f408b834a875b0bdc075435d8df6166219bc60503850b860298d1c84db0074625410f802e2dd207bc01d184d028e00e8c3c80a71084029407d80ba028a029c053091a0d6407b4053821e0b641bd8053002201f406c800f00ba1c8a087c10f00fa076e2478358821f0dec029801100fa0364007805d0afd020600b8b6c80fb043c040805300220cdc03e8cc503b62fcc5fa8c0318020bdc71083890e421d4440241db8eb602040298b51002a2f9a0e0c1c1169e00645ae41c1802600545d440818102043e16c80f78e86014a040c053010210e41bd86dd003a006c3508819175902060298779095a014c040801d187d0206008864d00fa33140c282f709be020435682ab07d634e2040c18505ee137c308407b85520e1a029c0810772111c029807b17dd029e0118233070d02060298c1c80f701ec0408053098a029c0298c0c814f0a9c4a2814303da0a340e8800500421c2c236848480f717842c38053098a02046078945028613cc0ac405380f6076c04080f700a6043c6df80a7195d043e02980f701021abc3848dbf0f4213d2029c0f700f6179c04084c503820b841ae848f01b209b43b8845309ca1334278810f08be0f140de8021075a0e7c1f0842d0786014c3a581ed1b9e19546be435d8bce0e3c3578709192a23b41ae42e181ee01ec2628081055a1abc25387210e4e2144404823d05de000c41c41c185c201ec0e08cac85c3020415684e701ef1cb403dc3b901ee0b8403d84e101ed0f1611f899d0d921d2c0c18dcf078a199a053c6a91c9e21fc05382a10306199a223c5e1081903de1dc80f7088e01ec64a80f700f602046588cab095232ba07bc0f7095d13862f285bb195912be03d84af09c21d9464a44e19afe12be257808100f61382288c64b0caa0a340f681d10a03000c0b144f380061a6a270c6af0e121c842c08753195a37142dd8e851b86161c1f081630f76019c671407b89c20ee403d82e11afd138603d8081098a1c4430b407b8102138403d84f3094e020227ac4a709e70ab46c0407b8102131435486290d5e1c2447082ef054e21fc6df88090e5e000c0108023047a08745c68bdd044e01ea273c87f1b79138627080f786f603da270c4e10b4a0f6c6bf44e18102131427385a502860a3447082f70d5e1c8438484e11b8d139e04084c50b4a0f6c0a1828d0d5e1c8438484e102b2019c67444e182c61f94001876e814f0fac05344cf9a12130469c44c986f63942170c48d05c214a2262cd0317f634cc25680810eca31f4153887f1a6112be2d2816e895b0dec0c98d3289530fac11f870711d90b862f2848d06f616341d2893105c1129e43f8d7c82b323840ac8726890b2fa437e8b5288272e4437e8c62822f132408b42e18aaa170c2094089804601f2040c3b901020224020c2d9008102266a1808105b20ee4044804183f212944d881e706d21c4414f876b1d0a1d9439e844b008217042cc429f936207e40f383470a260b14170824f0df1022670185810ea60224040829f191635a46698e8507c21eea14fcc0505b2322c5bd8e8508360a7c1f0873d1792060c2b6446b8b0e0cb204dc3d1100902266b48c0501360224669409b980a)))) (q (q (ReplayFast.packedGroup 6 0x1ef4076c3830ebd011601d8d371a6a011468e403b86fa16ac01d80ed04c616ac03183c901f600c42ea8cea81f71e7407082ca81db00ec2d5837d0c8a03b407d845281db00ec06480f30b560e3c25080ed014a0d5c0ad8cca81db16ac03180e1031100ee68185ab06fa0f8c01d81f102e2320201dc34d088a16ac031803b026e09e407684dd05ee0454236811d05420a2c38d87210e3a33cc6eb8e150f6637d448e8649070616d41cb411589ba04dc1988e2505420f8428e811c81db018c04c81bb01da045438c42798b56113a08ac5ab054217c43e1888f178e08d415140ed8b560df403185bf129a2f1c40c8b79187e0ea422d8702807711142d5837d01da16ac031819b089200ec23686c1140a0adc05f829304f21cda01dc5ab033611241be893300c616fc3448451022a00ec1be85ab02e22ddc1d485350e05114e0b88cf684f309e4056403b824e00ec14980ac88a30a8415b828b05262172222c4451a69113e0d381a50dc20daa222c26919e50f8e2d580e08597342c67582ad0595085e03584730b56085a078c47501e104be3b5812e8377321467d85b31805062607982c70e0216ac23a85bf0d6a1a2414582ef031208f412881e107c633e40dd8cfa887705c4695442f80c6093412b82fb0f06059a210c5a9060e24340cd8153089213341498e25056e1faa191c171030f161c29480df0c5e11940b081870645105e094848709fd104e2d5837d07bf05c4699435b8b5601ac1ad836704ba269219dcb7918062f1c67d823f027106ce2d5806b06d61474370856b0a9a04d209fc9850c1e12ac09f82ef198a019c0d942ab87ce0fbc5fb41b3930a0f7c307405f81e60b1c206847500ca349467d83e7130a0cec25584cd0306017a032c2ab071e03cc250867700ca253c17781b2881b350442c8d2281e31c4c1e4879c809331cc0248c78814b03c4052440789ba0bdc37541f183e231ea134c5ab04d107c62d5806b190607c463943f980aa3402032c47b00c90f1e1e783e1078d0fb61bf83ed08a90fae3ab8d3c87b31d3446543cd88e60f321eac38b00d905461c48150879b10f43a38758875b16043a484730f7a0e0c32c43a387ce1ac41bcc3810de90d5e6368cbd0c8a32ea1aac45b18650d360188cf28643005c01c431783361f24360431587de2fea188c6b107522dca186c4910f5104e6009813885c32de400a8c3e85a718d427142cb88e6027a14dc6750e6109b63178776843f0fbc41241db88b61f520e8c2ab069907063b083dc8347054c0cd8495034506ae2d486c51a65060617d818102c1068e281852502bd050617d821c81ef0b6407b814106b211b43bc82d3185d05060208d7a81ef0b64075c1a301d6050407b8d2302f2348207bc0eb01ee33740338c3308b60d64236843d0ffe0d3c3b0417986f605e20d1c0eb0eb633ba0a0c0411a3503ae16c80f701d605045e083d106b2203c23683e1077e1d3c70981a30879050602080ef06f6050466241a388b630da0b1c6af0e121c840b1418f852610ea0bfc35909a61854190414780c2010410d83a5015e068c24f40f781ee051c16c8cfe828f063c0a34179856216120a3c17901ee051c0d5835905b205fc2368d2505520cc20d5c0f70b520b643628d20833f116c17b861a831f0b6407b813700820d543f9417f85b2348a0bcc0f70eb60b64677414781ee010416c8d1a825f02fc12582b8822f01642908525028d03de3e280eb85b201a206ac74d06ad01a6693804180d2123c020831700d2103420d8e850b0e035421080690082069439e40d583b601a60208069091a0e8c0bf87110fa61794701861d01aa03ac2ca83cc81d70104034848d02fe380c22240d5808201a424683a309261f4c2f2817f1c0618742b8837b0b1a14b40048d330bca18c4230844f0a4617ec14d890506b60c6c231821d0c4a0934160402b82da00aa044c8bf1a6d01f60bc816680d301a46c0804100fa09b416380d500d200fc0448d4305b21294701812f022e03ac6bb8c93170631346bc82ad035503ae16c84a5025e380c06a8c95008200fc15683d9170a03ac1e8884112760484628867718a503ae5e88bd303562e7a044c0410112008c1198143039e1d0c0f68d4307aa325203ecd0300d301a4075807d01ee32ba0a1c02100c608cc065874481ef010403182d901ee05642c382d9054e25140a181ed051a0744002870b08da104a07bc2a7014e0702075c069008201f41368d6681ab1eb4020407d9a6a01a6020803f00d203dc0ea82c700fa380c08b80d5008200fc70182a9014e0f6465082a9115632ac4068cb080fb03dc0348041007e03546408c791c0601f46428cc505ee03ac71040f780d2010407b826d191503de06a8069008200fc6408e0300fa321466282f701ee31e410f847101d71c743d980eb195505be031824d10ea1db43fc82c480d3129403481d5058e05bc16c812f0556010416c803f1c06045c0c78b8f1b7a37140d58c60831f0b6415580a70e4617847018041128a050c40481ed051a00140e6870b0462067c1b884610bf505be7018d3300fa33140b7809711c20bdc69b416f8556010401f8359101e0ecc23683f909c6189c0c7860b052a1e6c32686aa80d301040b782d904da380c6b48d6516f601f40348cd2853f008c429416f81aa380c699816f19de17cc10f416f82de0aac02084a5049a) (q (ReplayFast.packedGroup 6 0xe0403c4025802a029441483ff038604cc66388fb0496090c19b8c7f086e134423c80bf066a05ec012417d802a30e20bdc1c30486092c03581e50b5219f40fe84e9017e052c17e865682f308ac0444137809a010409b41738e5a02220b7c0151a6101f627681bf00f9059e00a8d04809b17540264165802a344a0afc4730371056e3ab8d32809b0134034822b009a00ea040c0810da9051600a8d3a809b0154026413f87520e5201dc03b1a1d04d612482b481c3159409a408f8a42023a026c22b026e038409b80631cce04fc026824d038603dc12b853100490136126876d03d605bc1628301009904fe09b824d038608ac09f814501c303840a7c0151a5103866628015045635f411580e11a75051603182fb034504de11580d28243048434f412d8196007c096404f8196007c02740f988f61a5407c40ef86ba166a068c5dd07e2037a05ec4eb0ff900562d68014815732fc61880ab073902ee06c830c80ff1b14683401581a606ac044801500823442026c24d0a6201fc21181a10eda02fa00ac13701a60dec00a804d1a0230bc6858cbd09ba015444488191c261a5c5de404d81a6056c026806911ce30da026c0d3002a03dc61f804d19f600742458d4102f234fa026c15b028a300c61f8d2f01a6005407b813700d616ac0f281c305d20ff41f983bb0496090c47d80ef0192007422d817d190a05ec0688bc703fa0134233816d017e35040de830b0a1e0fdc4318885114a200c14780bd017606d42378658828b034c0a78015826e00546808c2f1a16020465e84dd117900560a280d3026e0054662806902be025c0b2809717ee0e745f34165857603a4619415f85c2300c15d8d24802b0514069837b026e057c61a8d2f16e2330c00a82f70d561c7c2d5828b05420594678848b087634d20b2c0ef0b5601ac6618bf903860cac3c6824b07fa0cdc0d78c7b09a219ea0afc14501a604dc69b815b012e057c0748c2d0192122c6138c3d093230ea0afc09705ee13742d5806b03860cac11e83e104a6057c32f80e9187a013461340e985ee13742c086af0d561d84390865101d224720afcc01019201345f6415b826e33120a2c0d3026e05143b18069012e1b5468e40e185ee038443a82a105161a243e887fe828b16ac200871708121b82074c14501d20a2209bcd27026e034c07b85ab02b60ec41b9415b986e0d64236845b087a384c34b8bc0829f1eb407b4137812e04dc069867900d104fe11481fb025d04de04b80d31a3a340c2d5813706e615ec69983af05a504de09f87ad004a053c0ad813717f233c42608c7a82b72dac5a884c116c104de09f87ad004a053c1ad815b07c20ff419d813701de057c26687350a6a0bd20afc067029227740d8415b935e0dac26684f704cd053e06b8132827f019c174814f004a04fc1fc8132829f019c2d5832b03860eec12180e106e61df42b9844304720dd42fe814f0bd205920a7c2b50906188a09fc0250f1904de09b8cf91802133c6414137826e04fc0e8870110fe30b209fc48b18e504de5f381d117d904d62a48502822b019c0c0816881ff08f41f0813881a7022468840939bca00ba044cd31007602242d485e70f7200ec04983a300220dfc52c864c81131f6401d80d301b6024c66283e70111034e04980d3007603fc1f3837f10320c4207fc0c510422e5a078c3d10d4d034e049803b06fe034c43d88211781034e1d58b72815311ec38940939a6600ec2f0891b1a3901965288173100d01261f48064807734c43e08d27007601240548092818b208c0ae40a9848e0c54054801d187a11cc1ea40a9875a0faa024cd0300760124049c2ab17f6024c1c28389127a3472049cd1d00cb0de40ae405f86521ce2024c0490b560df41ef85ab00d634d40788d368093104c01d804900ca017c2224065990a320c2038c6c80bf03141f7838f00be090c09780650fc608d449f81b3063e02a404983d3082a15ac2a78557026903166018bf1080e3002024c049088901962d5806b071e0194266808b82920dac213808a809331f402485ab00d61dac29e805f0486084c097832702ce1334032ce271a69017e3b585ab00d60ae410c81e680930f841f789af06d6300c60084cd08e61104375875905de375c3cb893f101618242188b510c4e0bca022c1e106260a6c382403b9a4e340c01d804508ea032466280490b520c1c486814f047a017c1f380c519e5017e486823d0b520c1c0a7806319de0a9c25181ef01fe060c1d383a9023e1124744815f16de0a5452a4049807601140648cc50092017c1f388590ac2116c61f405f88ea03cc690862f00be33bc15387550e361d6422c828680bf093418c8257085e0c94069851f0a05012623a80f300c6017c206824d027e0f841f389591a4a068426a8064808b00ec022804918fa34741f383d90842331207dc22f0441012601d804500c6012463c8c8507ce13641ec8e25198a320423685dd0c5e037c30e87e906450126024811507ce0f64662819b0892018c69985dd0c5e03ec11282210eee08541fa41158076347207dc25105260adc360889b0c3d012603187ff07ce0f646628d331a6e061c26c884a808b00ec02285d50b52018c07d83e707b233144868115047a012464141158b520e3c0cd8307121a11240a98293099a13e4712831708da0b7c27f40fb9a4633bc1a787490ec2) (ReplayFast.packedGroup 6 0x1acc608414b9b6e056c2d58135003a35fc2458dc281871ca43fb40438b5604d403585e709f61cb4130842702961fec061804282cf1e1410f415b82b6059c0ea8db700aa0cb414f89bf0b120a743cc831b0fad056e6d3816702b605f45ef85810ea61cfc6db845b07a219641c683bf08da0e9c1f0839f1b2d056e0be8bdf0b021cfc6db845b07a219640ad86f2833b1c8c07b817a82cf369c6bf804103aa059c0d585bd053e26fc1b08939053a07b418d87d70f02067411e81dd014e1c241538751196e32cc638802f193906ae0b3804102fa2f7c0d78d97104206aa0d7c5810ea6338c04d8dc480d30bdc03441ab8e5a36f20c1c0411b3614dc66d416782ce35fc0ea80a7054e32b414f89bf033a047c14e41678082365c6bf817d00ce036c1bf82cf1bae003c0108b8f024232b40b387e11839059e5c782cf01b6066c0b38dc305520552090c067054e2384393812105de08f40c1821d046211fa0d1c729179d06761bf80d90f31023602c808c8223008c088418f84120732000c00110fd06260ce847e830f0164065825b015a068429f418189b23a0c72a83bc82ff16642ce85d7076d05f600d801d174d05ee00d801d174105e610583f5013905b622d845c82cf179424883ca82bf1774357872110c20a2c146815e82cb1f3c01641638922178402b845682a313340a8415f854221cc261885a82b70e441c641559bae373c3f6859282a3160439f83a906420f1c1c6414f88b6051626c8606826f1cec3a089ae826b0dfc0ec413380ce00a404b4131854e37da08fc06704620bec2bc411b854e0cf208bc0630526025a067c063016a02b421680ce812f089404b8220822308dc0e7410f8c02063a01ac2a70069040601485cc81db08b41028508807b00f411040df80c6399a01ac5f108ea00d205cc2ef047a1e02051c939046608141b140a18052169403386a5044a025e1168301017d01f61b2807c80bf035c1f640578bba037a026c01f022d01260208800804b05e40124047826e0092019c04d0049004e0098bfa806311cc1a781c0802703246938013004a00c4676837b002a33d4019886f19ed00ce0128031002633b400a8cf507fe33bc6168cfb09b217cc45e4031802634440b785a51a661b1401883ff1a3900c61ff8d33019203dc04b85a507fe0dec0b885810ec2237c61f8d0b1a82222402b8162802703246938013004a33ca009c01300620fa4019847302a21ada019c0a3009100c604480c91a66004c01880330d021b3c23685288063011c0188d0a808f011c02f80311a81017e04485a507d20ee434782a91c4e38ec19e805780ce1d8a023c0890bba16940b8862f001634dc1f4804709b211b41e186210ea20282018c3e900bd004e6998057006233fc01885df011216840098d2308e60aa4437800b067a0d3c3e18e3b1c2a1e7c098815f0c1a0f8410986d8802700c45478a9101121a040098673059e077c0f680c104b214a2009c6810062177c2d0863b061e017419a801301d631e431882b70c3d015e02b8d030112169405c8d251a4611cc1548331198a019c1a787490ec203b41cc40b984d234d202bc05701110286150833c806f0bec3eb40359c2a38ec3ca839a8067133426d84190839004e153833d08ea38ec3388e150ac61574080843d07ca1102000c46d0542000436186a91c9e02e40098391006e00d40eb811f02360282009c2a10026000436180b9027215b40eb8183112600ca064c04101923442075c5a905f10326157808900ff169471540579a66055468e40259a062fec012807f021d009603f8025011203ac4c185c700ae0a84662867306960fa4082407f804a02243968d2700fe1d0c0128133011101fe012815b01120324662807f00920eb469140c9804a056c04480c90b021d8408885e30d0204d431785290c3e11b415f869118f104d60248d2082230224088813384021092088c5810e920124691880b16dd01fe69986810bc61684317807f026a187a087c6af0e4234dc01280890b8e260c66282a110d903ae03582d480cb0fa403240e98c5e17842fa832506e103966bd82171b0102ae2d1858c8103168c1ed407987de164a034c4df1c35015e02e82d4804b344402080571a020094685806919fe136407b808080d3015c1ff816680af015c055802501d601a4072805b05aa005403c810f1a3d0396055805d05aa331403480e502fa01e407440eb815603ac07283ff0082005404b814f02fa03a466340e5804a02ac02e82d5028902ae055805780ae03da055c57f015601a446f8025002a15fc0558069021e300c5e38c3f16f202e435782cf0e42180c03484251306171c0f682a1198a00cc14380e50acd043e46f8d3a815715fc01280ab07fe01a46928c3301d2171c66240ab802a347c5fe8b7501562f0a063c24f084a260c0638215044903fe1e788350271015e020817f06b2080426983b30ece044408580570b361f8c14040eb8386090c12581e50b560ffc3be8373017e0ebc22181ff0b3d02ae0e180ff03c901fe2ef82fe804b009467e80250b5201fa012c025014a1ec40b240a5800a0024020878c80f300540874025804a19a4686816500f21cb4687407982ca093c48680aa804b30dc5fd80410b52009403480eb012e05bc2e382d5084a331402e81ed00f21b1429a856680f3025c5b78bbf02da02e435483950c52))) (q (q (ReplayFast.packedGroup 6 0x1d403585ab02e2012402180951ae2011404584cd1b0235f460685831af5011603a80490156001c02185ab06fa05c402240499ae2001c2d5837d00ea05c407e804901c900862d580a1023e04cc01082970c6e0824036817f0b3a062c15940499ae201d40038081009216ac1be81711b02068c6c18d7d02ce3032024cd71000e16ac1be807502e200f4022810d00aa35ea022cd81170a35ec1d481da807b01d41428006804716ac059840503c609540c685cc800f001c62c800700ea00f4024802300ae03dc3a18809008a318a02bc07518ae08cc1b08939013a317c0f6804516b60f9c63185931c5a1952024c00700ea01241bd804101ee2e9462e8b5b07a201dc3a9802d1cae3192024c03d000e2e9462b862d07a215d43578c5f00fe16941e28c62807b313c003c049007a35d415480a7000e016c20d8049007a010407b874300ea0dec72b8d750552015c5ec8da51b4636ac43f845b033e305c66e813b08da1af404f405b800e00f4020804901ee01d41bd8e571aea015c5c48ca11b4a368c0e88daa80af012401e800701ee1d0c6ba85a50789012601e800700820dec03a80dd1b52177415880490006126437f81c9039609d4039821d04fe09b2024c007007a01d402480dd1b52001c01e837b00ea0ac424c846900ae07141c382a7194101266ba803d800e012401e404586c20a7c2de846b008a0d7c317805f01521e02024c05d00460dec024800e807b001c1c78075033a0dec72b803d00b61bc43b0875300f2116c32c8e8308da2f8c1e886d1077d01e6378807500820dec72b80490d5e1c843cf875317b636ec1e8809b07820efc66f83e1024232a424c83a51b720aa4710846d0c85016e003807506f603dc72b80411716116c5a58145172500f600380f706f601d472b8b8500821bc43b0869d1af5001e0038023007a016c119807900f636a203cc03d1ae9016e03a805b02f21d0c2ee8007008a18bc054835f004601e4234805f0f0102a61a3850c80f301d4011805703da011431785dd0d060e4c30f405f8bba0ed4136405b86c2001a02bc3f5039d011601187a5046e04440e982050b5d00f601e8007046602743a1893903da0a7c1468861017205aa01ecd71000e08cc04e8007003a00f45c283a902ba303201ec075127207b414f8299137e01741198023014614fc05b813f170900c602d80cb081614ea003c0311b12011402b803d006205ec2d48007078a3662003c17b00ea2f5c1e885a90afa18bc6c9800b000e0034523816d02b21e9406b8cdb193202fc0df818880af011401e803102f616a41e2837f0afa3662022c0311ae100f6018803d17ae366c0a78d92807b00c40bd8d7100ea17841bf8e5117ae366c6ca803d170e00842c781790c2e0a346cc8c99030612a40d5403d87a201d42f086f101ea1d4c66d85f70db6036c09084cd1822017c64c403180ea00c4223804500ae025401e802102f220246d4403d80ea02542d485810d5e1d24384872101fe36946d48b8900f215f401e8c16812b177c728800b000e1e9406b812301d5015e05e80450062111c03a86af0e42015c66e8bd91b56067c17b8da311c238846508da901b2058a02bc6af0e1216043cf82cf1b56369402b8da90552202405488ed0042328460b81551711015e6d285810e920b3c03a81d502f209945c48c1709ae02542368da302be015c08382ef02a6328205ec0450062169422386af0e121c8407f8da900ff169403f8074807b001c01e40ab804202aa04ac0db06fe043404a85e1026a18bc074816301a2117c08a833303421194104894a80ff0ac4005810e80db0a5c0c740459aea00c603a80e300fe007422d856701da2ee40188bdd07ce03141e6856100da2e645f08baf08da1b042ee862f05420adc02280bd047a187404140ed87a203b2018c5a500ea07545dc80670142001c158886f17c200c45f1410f867a0a842c580070016169431787a5148e187c16d86a4817708c4092407f81c601d4316807f0d5e1c2439080bb07a215d46da85a501fe36e42ee82b10c5e057c108800b148e0bbc3d287ae817718b403f86af0e421c242c0874900ea0dfc2f083d10aea39445928b23017636fc1548e210fe2195432581e100420a3c148825f065e2e3413587e1048102ee1bf83d10aea01d42f08e510b021d4c2be8dc107820efc037809b099a12c467080bb01b632ac0868121171903fe28087f080ff18b403a8bdb0bc201fc1d18bdc81c703f40718bcf0a16116c076c6590b02041c2ba84730ea61cfc379806f06ee0e32050c5a50f4a028408f813281c72f3c07e80751af6142c1bf85e10aea39446be403d8f4a00f2050c8270462028201ec063007a035e11686df039d02ae10180ab007b018c2d4803d0462043a01ec03d03a502f62d481910462045a055c2070f4501d6630815b0b560cb40ad80ab07fe16ac0ea807505b202f41138dbd17be30745c7823f01fe1b2a05ec737127e0d0412e82710a1102ae6cb815b06fa16ac0a58d7f04d202ac72c8dc28157052c5ef8d7f015637140cf8ce28157056c2d5814b1afe00d4134817d01da01ac0558137195a035c22d80e31b8502ae0ad817d087216ac035837d03aa06dc055811f0bd204cc10486330b3216742c085d7074e1d2440f80bc81c706bc071808a835f0df42d5858d021a066c35c84490996045c10485988357) (ReplayFast.packedGroup 6 0x1ac2d581f9013604dc01489b1015224fa014c1f90b32284c50b82a4804701041bd8147032e0e841d2843504e5008650b8598803f31143df8c48801b31cc3c58cf908f61992005c87b000f1624196800706fe016400a801300160db4011800706fe01642c5837b003e209c0f180c500a201f409e80808017001c1bf805906f600c4187837b06fe016400380350062008c1be875d0206331400580210025002e05f800b0b1200a411280d100fe0d143ed81010b9210ac043837f00b200341bd837d180a103c0c2854f023a322a01ac00b0b1200d401b830f00521dcc05f4037800e0dfc02c8014806b0dfc02c8021006d008e00980070046030c028803500fa00ec107804e80770dfc02c837b0256154c04040358046049c01a40238016162401180fb06a100d6003837f00b20dec005804f00761b7c1a882b7015e00c60448cec803f00c412a80230096049c01d4007808a004c01a808f000e007c025c0cb0b1600c401182b7024e18cc046847d0c3d00c6065800b0b1224ac0d280ac8043002c2c483650046269200fc007011e004c0658035001a002c00f882703c608d4010401f882e00c2003c007011e004c01a800d06f6105c01880d2800f001c044805e800f023c0098035000e012c26381f2800f00d4047801f057a004c00582c90196125c0858113009e02b40038271009a031c20e401f811e004c065803506f6002c00f809f00e2121c0578497024e0424056800704b609bc02680bf0cda12d2057c04f052a162c34085950c3d027e0fb80d2811f004c065803506fe01641bd837d0076049c094808f015e156c05c809f1a1a348c23982a90fb902e60cd807906fa33141bf81030ec61f7c15480d51a5902be1bf800d06f6002c057811d0a9e126a01dc0cb06fe0164006804f052a023452581190076023e05e82c2811b002c0d3863d015d01fe0058589134a08941a180be8077003409382dd023100d601a803b002601f61bf858b06f6014406686210aa2127425d84be80a30bac176804e80770dfc02c837b09420b1c01d805100760dfc02c82c718f60dfc1bd84a100fd00ee641837f00b20b1c1bd84a10076023468b403b86fe34b201ac37f00b20dec04784a1058e00ec009807d190634b41bf837b06fa02346b98da11b1e0a9c26c87df006a008c070892a811b11d43ee82a71a1101f61bf808f00b20b1c1bd84a100a201f403fcc7708e61f741548c7480fb0dfc63d405186fe0dec15687dd08f611dc687403b814e014401d80230cc500ee0288cc5014e0dfc1bd804500fa0224182803a80fb032c1bf858b001616241be825b03521a1405686e50cba01342824051814e032c1bd800b00a20684056825b01a5014605380cb00a2008c03f4051814e032c00f8051014e0234006800b06fa0d9c283807d07ad0236053808d017202fa046c37b06fa007c0ab808d0a5e05d409680d3030e02fc52783fb07ad023e1bf80590b160dec00580dd01c6004c065892b015a0684160827d121a0dfc02c82c101960034005801f011e035c4d5830f017d023e00580e502ee023a072c37f0b160df4281863f0a8e1892071c0dd00260dfc2c5837b0016032c33180ad017a06b413e40dd8026008e0058589003e0a4c11a80230445035e0ba8517011903460058589044a2694110833f0505031e06380cd85be0b7402740c7867e007c20f80bf063a0232062c0cb00160c6c06185d30b2e02fa061c2e505c6013a05ec00b068e0d2405640b984ee04b205bc44b131902c60fa8a5f039902a61da81cc814f000400940a5868209c412e40a1921a342a04fcd530002346a010c021061102760418a230dd1026e03580c6812b16f40214015802a33d2045c2fd060502061a984a10dce14e43f74059832a00ca018c0cb00b2066c10d80310cd60fec02682d680ff0184058407b8f9a0f7203cc05f00f200040b94079800202240098255121a331400080d51a4d017e02f8077800205ba03ac00100be034a038c00101a5017e00085ad0026344401f8d3080b70eb41c2838b0fa9015e12a81e30c9e101405980710f25006e00d801d173901462bd842900a1012613d85ca808b0004681403d8002331201ac103009a00c42814023863e0232010c25b0b2d001e0de80cd0cd5000600387a7000100662d184050a8900060008057000e00645d282d118c500666278001804200040038045014a150c02b80410f5a0064168801d183e36e40248b908033007400c40218002001c2d580750d8a01140008057000e0ffc2d5806b0f5a2f8c5f08bdd17320d3c11f8787080617aa00cc0070b56015c00083ff008a0f146df4001800e0114000801902f620aa000c00700d6011400e8019000209a402a845b0a860bd40a88b908003006400e80070002010c2d58045078a36e200cc007048e000602280070032030c00080571b3100665eb800180ae001c0228023007a000416880451b7233940cf8dc68003008c0038045018600f4011801900ea001c02280570b5601ac0108db91b7e00d402a845b195e150c5c883a900b61c0c0008c1e80b7066c22480cf08fe045c109806c8043001c03a81d50041008e003804500ae00f45ed826917c10086011802080af001c2d5837d02e201d2022c007008a01041ff80fd0f5a0b645e780071afa30346bd8b85009308fc22d813906720bd2022c00706fa)) (q (ReplayFast.packedGroup 6 0x3472003c0090006000469380090006000403c801303c60bbc01f800700ae035401e800b16f213645bb881d001e2d82005c0030002004c00581e301aa00f41808827063a09542d28049001a102c208823b041a34ca008c04500050016001805f0012001400180011a4d00161d48027002219040048003000202240098057000a035401e86991a66003c63e4011800600041d4801501aa00f4008845b004e005c61d800900060004044801300ae003c61340178006000404485a50026095403184750aba01ec71d811b01410056004800300020224009805706a9004600480030002022400981e300ae116c183803d01aa30ca006c27b0b91002600180010191001e03a8002800b000c0008d1c8007000c00680088007000c0048005002e00440fc89b100360734150828d0dee35fa001c00500060b5400481f9000e0b34002800305aa00244d88009000a07e437182c5003203bc00a851a800f001c058401b8bba001400486e306de07e406080731ca210cc28d4019800a002437181f9017604ba00ac57b086602da006c369000900260238004800f008450b86191319001600a800d0052002400280251aaa001c1f083e907ce301400f800b03c6095441385a505f60122003c00d00120e3c018800d005217cc00a8067003635940128d550b02204c40387531ad213341df85df0d320c1c178802d000e22ba00ac015001a004a00ac00d0052006c6b28009071e00140128d5519d600c42d2869903c609546b4800f05de1364639847510761b4c7048cf910ee19d415086250c3e1aec25e849c801f066c03385a503c6095441380350602033c3768083061e021444e840b017e00ac0078a250a06162c28f82e6801b003400d800900b60052006c00d1ac500560068d65001200946aa83ab16f605e46b3400d804a35540048d6506c2003460283e90052047c00a88a900461d0c01c8b46801b35941b085a50052019c00d8255104e003411688a900321d0c00e4029804a355400d80d519a500760128d5500121a646b484d90f96322a004cd4b0012006e6ad8005800a01046a54005800a0dfc0c98d64800b358c00d8d650bc201041bf80251aaa00c4621801d000a30140198b7b075203c45e4829f137e0a64051401b8052358c66980251aaa00bc00d8093006e35a2017c0251aaa16f414f8d69051a00bc3a787530e3e23741448c40805301040184025805200942d583db1ac900160028064806f00143ba4035800a1122019c0050219002e002800a801f0014007402d800a05a2015c00502c100960128d5b005300a4023402580560092010c1f5004100ae21c8029006500960048d4b004a1cd46b2402580b6359a011c099014e0f44037874b1bae0fa42c98b7a803f00cc67a401980c20272006c00d012d005e116804a802b1694099400d80ce0132003c00703310026004800d002a005c00280df06f61e640088019173a22bc22d816d176e06445e684d9030207a421f4019807e018c1e880190ade08841778245003e35a4045806d1ac9007e1bd84d9005a1d3c6b28e130f6a05c4444801e80330f442d48c4308b605946b44015802a0022006c009001a005200bc7ad1aa9005601f8014801b005c3d68d551aca001406f81c706f61e640868c4308b600fc1bd83f51c16003200bc00506f61e6408685870f5a35546b281710bbe003422d8c42801b22bc22e8cd31ad2206c0114009802600241198c05044e00340028543180a2dec00285430e862f243658581079e1d840a488b5188500366aa80f7115e2dec3658bc88013004c6028009001a00646aa80170b021d843a9802b004a064401a83d1005a35a201acb9d0b9e2f32015c4db00a60e745ce40259aaa01045db80530db61d7466a86c71ac90066006873707fe24fc05282ef002e073414688611a85003616c8b7a801300141bd805d0ba2004a002c055000a01140028001006a01040698013001202cc2d1844c80130014000803501b63314009804101a6013c153800903c6209c2d2825505de0c7409a800d0c760c241a180b507c2041468684ab1a4500360028001006a010406985a5026a004c0f182ef009e0a9c004811b051604c471d871b03da1e5c0028001006a0104069804f054e1cb468c80f91a8100160068005006a0094028400d988600ec01a80db0082003401580d316d600643968cfa8033004c65d804f01e60bdc01b8d55003202cc3f38bba806f0bdc00980e709be0f8471c8bbb04aa24aa015c051006e00740158d5516f6010c02c8bc90d521bbc0348d6880b3013c35486ef1c9e036c1198143180a0614048868a808735542de804301563592021cc05115e1a2a01bc02b009e001401b87430b5602541968b81168e0bdc39488610e420a34428813511ad00de00e802b0b1e0a341058939008614dc6b4402b81b6334a006c03500a2036c02c800d19a60ea45e4804f000a00ac34d8036801b01441d480270019016602883a9004e0164006c04101a6014402780f30b4a04d4006405984660ea40278005039e07b401b403b806a014401d8d4280a301046a58041000a002416a836901a500d669380350002356a027c04f00020154349404f809e036402a8d5b009e036401a404f98fa00141b48c7d0002322a026c2310281012e118814c80770014012c369004900de3fa85b0806b1e3c01940298dc6) (ReplayFast.packedGroup 0 0x1400080770005000600880070012000c000801300ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25248 : (runProg 6 (evenMask 217) (s25248,get4 s25248 0) p25248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h85 h89 h98 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s25248 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4758,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1025 116),(R Z6102 u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2016,(R Z7093 u18 18),Z2016,Z2016⟩,Z3005⟩,⟨⟨Z285,Z5116,Z285,Z285⟩,⟨(R u96 Z1247 96),Z6334,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2217,(R (R Z7317 u18 18) u58 58),Z2217,Z2217⟩,Z3248⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5362,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u85 Z1506 85),Z6602,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2341,(R (R Z7515 u18 18) u89 89),Z2341,Z2341⟩,Z3498⟩,⟨⟨(R Z723 u74 74),Z5810,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6817,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2484 112),(R (R (R Z7725 u54 54) u89 89) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1091 u81 81) 85),(R Z6160 u58 58),(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨(R u48 Z2047 48),(R (R Z7166 u54 54) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3049 u115 115)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5164,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1360,(R Z6398 u18 18),Z1360,Z1360⟩,⟨Z2239,(R (R Z7372 u54 54) u118 118),Z2239,Z2239⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z567,Z5563,Z567,Z567⟩,⟨(R u96 Z1556 96),Z6652,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),(R (R Z7543 u18 18) u58 58),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3560⟩,⟨⟨Z764,Z5855,Z764,Z764⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6908 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2718 113),Z7796,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3858⟩⟩,⟨⟨⟨Z181,Z4993,Z181,Z181⟩,⟨(R Z1172 u21 21),(R Z6232 u74 74),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7216 u74 74) u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3115⟩,⟨⟨Z365,Z5237,Z365,Z365⟩,⟨(R Z1407 u89 89),Z6442,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2279 112),(R Z7403 u18 18),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3341⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5683,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z6712,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2409 48),(R Z7566 u18 18),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5958,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z6954 u18 18) u54 54) u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2823,(R (R Z7845 u54 54) u118 118),Z2823,Z2823⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5065,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1209 32),Z6286,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2168,(R (R (R (R Z7284 u54 54) u58 58) u74 74) u118 118),Z2168,Z2168⟩,(R (R Z3179 u54 54) u58 58)⟩,⟨⟨Z472,Z5265,Z472,Z472⟩,⟨(R u96 Z1446 96),(R Z6530 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2319,(R (R Z7479 u54 54) u118 118),Z2319,Z2319⟩,Z3427⟩,⟨⟨Z666,Z5724,Z666,Z666⟩,⟨(R u96 Z1646 96),(R Z6765 u18 18),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2461 48),Z7617,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3706⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6034 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1977,(R (R Z7029 u54 54) u118 118),Z1977,Z1977⟩,(R u113 Z2927 113),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1030 116),Z6120,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2022,Z7105,Z2022,Z2022⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z290,Z5128,Z290,Z290⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6344,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2226,Z7325,Z2226,Z2226⟩,Z3259⟩,⟨⟨Z545,Z5459,Z545,Z545⟩,⟨(R Z1515 u89 89),Z6614,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2345,(R (R Z7520 u18 18) u89 89),Z2345,Z2345⟩,Z3505⟩,⟨⟨Z737,Z5823,Z737,Z737⟩,⟨(R u50 (R u34 Z1731 34) 50),(R (R Z6858 u54 54) u118 118),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u113 Z2516 113),(R (R Z7771 u54 54) u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3826⟩⟩,⟨⟨⟨Z153,Z4910,Z153,Z153⟩,⟨(R (R (R Z1120 u18 18) u21 21) u54 54),(R Z6176 u74 74),(R (R (R Z1120 u18 18) u21 21) u54 54),(R (R (R Z1120 u18 18) u21 21) u54 54)⟩,⟨(R u112 Z2061 112),(R (R (R Z7183 u54 54) u74 74) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3075 u58 58)⟩,⟨⟨Z336,Z5183,Z336,Z336⟩,⟨Z1375,Z6414,Z1375,Z1375⟩,⟨(R u48 Z2248 48),(R (R Z7378 u54 54) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3321⟩,⟨⟨Z600,Z5577,Z600,Z600⟩,⟨(R u96 Z1560 96),(R (R (R Z6678 u54 54) u58 58) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2386 112),(R Z7548 u18 18),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3572⟩,⟨⟨Z770,Z5862,Z770,Z770⟩,⟨(R u34 Z1822 34),(R Z6915 u74 74),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z7810 u54 54) u118 118),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3862⟩⟩,⟨⟨⟨Z185,Z5007,Z185,Z185⟩,⟨Z1181,(R Z6250 u89 89),Z1181,Z1181⟩,⟨Z2121,(R Z7225 u74 74),Z2121,Z2121⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z379,Z5252,Z379,Z379⟩,⟨Z1411,Z6448,Z1411,Z1411⟩,⟨(R u112 Z2286 112),(R (R Z7408 u18 18) u58 58),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3384⟩,⟨⟨Z645,Z5692,Z645,Z645⟩,⟨(R u96 Z1604 96),Z6723,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),Z7598,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3651⟩,⟨⟨Z923,Z5970,Z923,Z923⟩,⟨Z1920,(R (R Z6966 u54 54) u118 118),Z1920,Z1920⟩,⟨(R Z2835 u115 115),Z7851,(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5069,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1218 32),(R Z6294 u18 18),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z7291 u58 58) u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3190⟩,⟨⟨Z478,Z5278,Z478,Z478⟩,⟨(R u96 Z1456 96),Z6574,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2329,(R Z7486 u58 58),Z2329,Z2329⟩,Z3434⟩,⟨⟨Z670,Z5731,Z670,Z670⟩,⟨(R u96 Z1650 96),(R (R Z6788 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2472 112),(R (R Z7626 u54 54) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3721⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6042,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1990,(R (R (R Z7048 u54 54) u74 74) u118 118),Z1990,Z1990⟩,(R Z2942 u89 89),Z4632⟩⟩⟩,⟨⟨⟨⟨Z35,Z4779,Z35,Z35⟩,⟨Z1036,Z6138,Z1036,Z1036⟩,⟨Z2026,(R (R Z7140 u54 54) u118 118),Z2026,Z2026⟩,Z3031⟩,⟨⟨Z296,Z5140,Z296,Z296⟩,⟨Z1313,(R Z6371 u18 18),Z1313,Z1313⟩,⟨Z2231,Z7331,Z2231,Z2231⟩,Z3264⟩,⟨⟨Z554,Z5505,Z554,Z554⟩,⟨(R u32 Z1523 32),Z6624,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7534 u18 18) u54 54) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3512⟩,⟨⟨Z741,Z5827,Z741,Z741⟩,⟨Z1770,(R (R Z6876 u54 54) u118 118),Z1770,Z1770⟩,⟨(R u116 Z2672 116),Z7775,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3830⟩⟩,⟨⟨⟨Z160,Z4915,Z160,Z160⟩,⟨(R u85 Z1126 85),(R Z6198 u74 74),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2070 112),(R (R Z7206 u18 18) u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3082⟩,⟨⟨(R Z349 u67 67),Z5189,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1385,Z6422,Z1385,Z1385⟩,⟨(R u48 Z2255 48),(R (R Z7391 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3326⟩,⟨⟨(R Z614 u74 74),Z5610,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1575 32),(R (R Z6686 u54 54) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z7557 u18 18) u54 54) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3615⟩,⟨⟨Z775,Z5871,Z775,Z775⟩,⟨Z1853,Z6928,Z1853,Z1853⟩,⟨Z2796,(R Z7816 u58 58),Z2796,Z2796⟩,Z3868⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5028,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u85 Z1188 85),Z6264,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2131,(R (R Z7244 u74 74) u89 89),Z2131,Z2131⟩,Z3151⟩,⟨⟨Z403,Z5257,Z403,Z403⟩,⟨(R u32 Z1425 32),(R Z6506 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2305,Z7416,Z2305,Z2305⟩,Z3395⟩,⟨⟨Z651,Z5699,Z651,Z651⟩,⟨(R u96 Z1608 96),(R Z6734 u18 18),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),Z7604,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3668⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5994,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u34 Z1931 34),(R Z6988 u89 89),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R (R Z2862 u52 52) u54 54),Z4124⟩⟩,⟨⟨⟨Z261,Z5078,Z261,Z261⟩,⟨(R u96 Z1232 96),Z6314,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2197,(R Z7304 u58 58),Z2197,Z2197⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z484 u9 9),Z5293,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1476,Z6586,Z1476,Z1476⟩,⟨Z2333,(R Z7494 u18 18),Z2333,Z2333⟩,Z3446⟩,⟨⟨Z695,Z5742,Z695,Z695⟩,⟨(R u96 Z1654 96),(R Z6799 u18 18),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7700 u54 54) u89 89) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3759⟩,⟨⟨(R (R Z1015 u18 18) u52 52),(R Z6058 u89 89),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z2002,(R Z7068 u18 18),Z2002,Z2002⟩,Z2985,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4848,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1083 85),(R (R Z6150 u54 54) u118 118),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u48 Z2035 48),(R Z7149 u58 58),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3041⟩,⟨⟨Z300,Z5145,Z300,Z300⟩,⟨Z1351,(R Z6388 u18 18),Z1351,Z1351⟩,⟨Z2235,(R (R Z7365 u54 54) u118 118),Z2235,Z2235⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z562 u67 67),Z5540,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1535 32),Z6640,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),(R Z7538 u18 18),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3536⟩,⟨⟨Z749,Z5836,Z749,Z749⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6896 u54 54) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7789 u54 54) u118 118),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3854⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4932,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1138,(R (R (R Z6216 u54 54) u74 74) u118 118),Z1138,Z1138⟩,⟨Z2083,(R (R Z7211 u18 18) u74 74),Z2083,Z2083⟩,Z3101⟩,⟨⟨Z354,Z5203,Z354,Z354⟩,⟨Z1403,Z6434,Z1403,Z1403⟩,⟨(R u112 Z2269 112),Z7397,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨Z621,Z5661,Z621,Z621⟩,⟨(R u32 Z1580 32),Z6700,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2405 48),(R Z7562 u18 18),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z5934 u54 54) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1871,(R (R Z6941 u54 54) u118 118),Z1871,Z1871⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7825 u54 54) u118 118),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5060,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R (R Z6276 u54 54) u118 118),Z1193,Z1193⟩,⟨Z2136,(R (R (R Z7267 u54 54) u74 74) u118 118),Z2136,Z2136⟩,Z3155⟩,⟨⟨(R u65 Z447 65),Z5261,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1432 32),(R (R Z6522 u58 58) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2312,(R (R (R Z7439 u54 54) u89 89) u118 118),Z2312,Z2312⟩,Z3417⟩,⟨⟨Z659,Z5705,Z659,Z659⟩,⟨(R u32 Z1642 32),(R (R Z6750 u18 18) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),Z7611,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3699⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6014,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z1973 u98 98) u118 118),(R (R Z7011 u54 54) u118 118),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u116 Z2873 116),Z4212⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5104,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1241 96),Z6322,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2206,(R Z7312 u18 18),Z2206,Z2206⟩,Z3224⟩,⟨⟨Z522,Z5305,Z522,Z522⟩,⟨(R Z1490 u21 21),Z6594,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2337,(R Z7499 u18 18),Z2337,Z2337⟩,Z3456⟩,⟨⟨Z707,Z5746,Z707,Z707⟩,⟨(R u96 Z1658 96),(R Z6805 u18 18),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2480 112),(R Z7711 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3763⟩,⟨⟨(R u116 Z1019 116),(R (R Z6082 u54 54) u118 118),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2010,(R Z7088 u18 18),Z2010,Z2010⟩,(R Z2996 u114 114),Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1027,(R Z6104 u74 74),Z1027,Z1027⟩,⟨Z2018,(R Z7094 u18 18),Z2018,Z2018⟩,Z3006⟩,⟨⟨Z286,Z5117,Z286,Z286⟩,⟨Z1255,Z6336,Z1255,Z1255⟩,⟨Z2223,(R Z7318 u18 18),Z2223,Z2223⟩,Z3250⟩,⟨⟨Z539,Z5368,Z539,Z539⟩,⟨(R u85 Z1507 85),Z6604,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2342,(R (R (R (R Z7517 u18 18) u54 54) u89 89) u118 118),Z2342,Z2342⟩,Z3500⟩,⟨⟨Z724,Z5813,Z724,Z724⟩,⟨(R u50 (R u34 Z1726 34) 50),(R Z6831 u89 89),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2485 112),(R (R (R Z7726 u54 54) u89 89) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4900,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z6164,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨(R u48 Z2048 48),(R Z7171 u58 58),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3050 u115 115)⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5167,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1362,(R Z6400 u18 18),Z1362,Z1362⟩,⟨Z2240,Z7373,Z2240,Z2240⟩,Z3317⟩,⟨⟨Z588,Z5564,Z588,Z588⟩,⟨(R u96 Z1557 96),(R (R Z6673 u54 54) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R Z7544 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3561⟩,⟨⟨Z765,Z5856,Z765,Z765⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6909 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u113 Z2719 113),(R (R Z7798 u54 54) u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3859⟩⟩,⟨⟨⟨Z182,Z4996,Z182,Z182⟩,⟨(R u85 Z1175 85),(R Z6240 u18 18),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2110,(R (R (R Z7222 u54 54) u74 74) u118 118),Z2110,Z2110⟩,Z3121⟩,⟨⟨Z375,Z5240,Z375,Z375⟩,⟨(R Z1408 u89 89),Z6444,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2280 112),(R Z7404 u18 18),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3351⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5684,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),(R Z6714 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7583 u54 54) u89 89) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3645⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5962 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6955 u18 18),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2827,(R (R (R Z7846 u54 54) u58 58) u118 118),Z2827,Z2827⟩,Z3878⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z5066,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1210 32),Z6288,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R (R Z7285 u54 54) u74 74) u118 118),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,(R Z3181 u58 58)⟩,⟨⟨Z473,Z5266,Z473,Z473⟩,⟨(R u96 Z1450 96),(R Z6532 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2326,(R (R (R Z7480 u54 54) u58 58) u118 118),Z2326,Z2326⟩,Z3428⟩,⟨⟨Z667,Z5726,Z667,Z667⟩,⟨(R u96 Z1647 96),(R (R Z6774 u54 54) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2466 48),(R (R Z7623 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3708⟩,⟨⟨Z967,(R Z6036 u74 74),Z967,Z967⟩,⟨Z1978,(R (R Z7030 u54 54) u118 118),Z1978,Z1978⟩,(R u113 Z2930 113),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1031 116),(R Z6126 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2023,Z7106,Z2023,Z2023⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z293,Z5132,Z293,Z293⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6348,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2227,(R (R Z7327 u54 54) u118 118),Z2227,Z2227⟩,Z3260⟩,⟨⟨Z548,Z5480,Z548,Z548⟩,⟨Z1519,Z6616,Z1519,Z1519⟩,⟨Z2346,(R (R Z7521 u18 18) u89 89),Z2346,Z2346⟩,Z3506⟩,⟨⟨Z738,Z5824,Z738,Z738⟩,⟨(R u50 (R u34 Z1732 34) 50),(R (R Z6864 u54 54) u118 118),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u113 Z2518 113),Z7772,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3827⟩⟩,⟨⟨⟨Z155,Z4911,Z155,Z155⟩,⟨(R (R Z1121 u18 18) u54 54),(R (R Z6178 u18 18) u74 74),(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u112 Z2064 112),(R (R (R Z7197 u54 54) u74 74) u118 118),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3077 u52 52)⟩,⟨⟨Z346,Z5184,Z346,Z346⟩,⟨Z1376,Z6416,Z1376,Z1376⟩,⟨(R u48 Z2249 48),(R (R Z7388 u54 54) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3323⟩,⟨⟨Z611,Z5580,Z611,Z611⟩,⟨(R u96 Z1561 96),(R (R (R Z6680 u54 54) u58 58) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2387 112),(R (R Z7549 u18 18) u58 58),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3595⟩,⟨⟨Z772,Z5864,Z772,Z772⟩,⟨(R u116 Z1850 116),(R Z6916 u74 74),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 (R u85 Z2726 85) 113),(R (R Z7811 u54 54) u118 118),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3863⟩⟩,⟨⟨⟨Z186,Z5014,Z186,Z186⟩,⟨(R u85 Z1185 85),(R Z6252 u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2122,(R Z7226 u74 74),Z2122,Z2122⟩,Z3133⟩,⟨⟨Z380,Z5253,Z380,Z380⟩,⟨(R Z1412 u89 89),(R Z6498 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2287 112),(R Z7409 u18 18),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3385⟩,⟨⟨Z647,Z5694,Z647,Z647⟩,⟨(R u96 Z1605 96),(R (R Z6726 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R (R Z7600 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3663⟩,⟨⟨Z926,(R Z5974 u18 18),Z926,Z926⟩,⟨Z1922,Z6969,Z1922,Z1922⟩,(R Z2836 u115 115),Z3884⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z5070,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1219 32),Z6298,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z7292 u74 74),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3191⟩,⟨⟨(R Z480 u9 9),Z5284,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1457 96),Z6576,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2330,(R (R Z7490 u18 18) u89 89),Z2330,Z2330⟩,Z3436⟩,⟨⟨Z671,Z5733,Z671,Z671⟩,⟨(R u96 Z1651 96),(R Z6793 u18 18),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2473 112),(R Z7630 u58 58),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3735⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6046 u18 18),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1993,(R Z7051 u74 74),Z1993,Z1993⟩,Z2978,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4812,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1070 85),Z6140,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2027,Z7143,Z2027,Z2027⟩,Z3032⟩,⟨⟨Z297,Z5141,Z297,Z297⟩,⟨(R (R Z1329 u18 18) u58 58),(R Z6374 u18 18),(R (R Z1329 u18 18) u58 58),(R (R Z1329 u18 18) u58 58)⟩,⟨Z2232,(R Z7345 u89 89),Z2232,Z2232⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z557,Z5508,Z557,Z557⟩,⟨(R u32 Z1531 32),Z6628,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R Z7535 u18 18),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3527⟩,⟨⟨Z746,Z5828,Z746,Z746⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6877 u54 54) u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 Z2673 116),(R (R Z7777 u54 54) u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3831⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4916,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u85 Z1127 85),(R Z6202 u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2073 112),(R (R Z7207 u18 18) u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u116 Z3087 116)⟩,⟨⟨(R Z351 u67 67),Z5192,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1394,Z6424,Z1394,Z1394⟩,⟨(R u48 Z2259 48),(R Z7392 u58 58),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3327⟩,⟨⟨Z616,Z5624,Z616,Z616⟩,⟨(R u32 Z1576 32),(R (R Z6688 u54 54) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3616⟩,⟨⟨Z777,Z5872,Z777,Z777⟩,⟨(R u116 Z1854 116),Z6931,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2797,Z7817,Z2797,Z2797⟩,Z3869⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5053,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u85 Z1189 85),Z6266,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2133,(R (R Z7247 u74 74) u89 89),Z2133,Z2133⟩,Z3152⟩,⟨⟨Z404,Z5258,Z404,Z404⟩,⟨(R u32 Z1426 32),(R (R (R Z6514 u54 54) u89 89) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2308,(R (R Z7418 u54 54) u118 118),Z2308,Z2308⟩,Z3397⟩,⟨⟨Z652,Z5700,Z652,Z652⟩,⟨(R u32 Z1628 32),(R (R Z6743 u54 54) u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),Z7605,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3670⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5998,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1954,(R Z6991 u89 89),Z1954,Z1954⟩,(R Z2865 u52 52),Z4148⟩⟩,⟨⟨⟨Z262,Z5097,Z262,Z262⟩,⟨(R u96 Z1235 96),Z6316,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2203,(R Z7307 u18 18),Z2203,Z2203⟩,(R Z3210 u118 118)⟩,⟨⟨Z512,Z5298,Z512,Z512⟩,⟨Z1479,Z6588,Z1479,Z1479⟩,⟨Z2334,(R (R (R Z7496 u18 18) u54 54) u118 118),Z2334,Z2334⟩,Z3447⟩,⟨⟨Z697,Z5743,Z697,Z697⟩,⟨(R u96 Z1655 96),(R (R (R Z6801 u18 18) u54 54) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),(R Z7703 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3760⟩,⟨⟨Z1016,Z6066,Z1016,Z1016⟩,⟨Z2004,(R Z7082 u18 18),Z2004,Z2004⟩,Z2988,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4854,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u85 Z1088 85),Z6154,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨(R u48 Z2038 48),(R (R Z7163 u54 54) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3044⟩,⟨⟨Z308,Z5146,Z308,Z308⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6390 u18 18) u58 58),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2236,Z7366,Z2236,Z2236⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z563 u67 67),Z5541,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1546 96),(R Z6642 u58 58),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),(R Z7539 u18 18),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3555⟩,⟨⟨Z761,Z5837,Z761,Z761⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6903 u18 18) u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7790 u54 54) u118 118),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3855⟩⟩,⟨⟨⟨Z178,Z4942,Z178,Z178⟩,⟨(R Z1147 u118 118),(R (R Z6222 u58 58) u74 74),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2084,(R (R (R Z7212 u18 18) u58 58) u74 74),Z2084,Z2084⟩,Z3105⟩,⟨⟨Z356,Z5213,Z356,Z356⟩,⟨Z1404,Z6436,Z1404,Z1404⟩,⟨(R u112 Z2273 112),(R Z7398 u18 18),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3335⟩,⟨⟨Z622,Z5679,Z622,Z622⟩,⟨(R u32 Z1581 32),(R Z6702 u58 58),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2406 48),(R Z7563 u18 18),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5951,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1873,(R Z6946 u18 18),Z1873,Z1873⟩,⟨Z2817,(R (R Z7826 u54 54) u118 118),Z2817,Z2817⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5062,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1194,Z6280,Z1194,Z1194⟩,⟨(R u34 Z2145 34),(R Z7271 u74 74),(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z3156⟩,⟨⟨(R u65 Z450 65),Z5262,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1440 96),(R (R Z6524 u58 58) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2313,(R (R Z7456 u54 54) u118 118),Z2313,Z2313⟩,Z3418⟩,⟨⟨Z660,Z5706,Z660,Z660⟩,⟨(R u96 Z1643 96),(R (R (R Z6759 u54 54) u74 74) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2456 48),(R (R Z7613 u54 54) u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3701⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6018 u58 58),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1974 u118 118),(R (R Z7017 u54 54) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z2890 u118 118),Z4236⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5105,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1242 96),Z6324,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2209,(R Z7313 u18 18),Z2209,Z2209⟩,Z3228⟩,⟨⟨Z531,Z5306,Z531,Z531⟩,⟨(R u85 Z1500 85),Z6596,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2338,(R Z7500 u18 18),Z2338,Z2338⟩,Z3460⟩,⟨⟨(R Z718 u74 74),Z5749,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6813 u54 54) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),(R (R (R Z7713 u54 54) u89 89) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3764⟩,⟨⟨(R u116 Z1022 116),(R (R Z6084 u54 54) u118 118),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2013,(R (R (R Z7090 u18 18) u54 54) u118 118),Z2013,Z2013⟩,(R Z2997 u114 114),Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1028 116),Z6108,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2019,(R (R Z7102 u54 54) u118 118),Z2019,Z2019⟩,Z3009⟩,⟨⟨Z287,Z5120,Z287,Z287⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6338 u58 58),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2224,(R Z7319 u18 18),Z2224,Z2224⟩,Z3252⟩,⟨⟨Z541,Z5375,Z541,Z541⟩,⟨Z1508,(R (R Z6610 u54 54) u118 118),Z1508,Z1508⟩,⟨Z2343,(R (R Z7518 u18 18) u89 89),Z2343,Z2343⟩,Z3501⟩,⟨⟨Z735,Z5815,Z735,Z735⟩,⟨(R u50 (R u34 Z1728 34) 50),(R (R (R Z6834 u54 54) u89 89) u118 118),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2487 112),(R Z7729 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4903,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z6168,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨(R u48 Z2050 48),Z7172,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3051 u115 115)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5177,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1373,(R Z6406 u89 89),Z1373,Z1373⟩,⟨Z2241,Z7375,Z2241,Z2241⟩,Z3319⟩,⟨⟨Z591,Z5565,Z591,Z591⟩,⟨(R u96 Z1558 96),(R (R Z6675 u54 54) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),(R Z7545 u18 18),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3564⟩,⟨⟨Z767,Z5857,Z767,Z767⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R (R Z6912 u54 54) u74 74) u118 118),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R (R Z7808 u54 54) u118 118),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3860⟩⟩,⟨⟨⟨Z183,Z4997,Z183,Z183⟩,⟨(R u85 Z1177 85),Z6242,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2112,(R Z7223 u74 74),Z2112,Z2112⟩,(R Z3128 u57 57)⟩,⟨⟨Z377,Z5242,Z377,Z377⟩,⟨(R Z1409 u89 89),Z6445,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2281 112),(R (R (R Z7406 u18 18) u54 54) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3352⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5685,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),(R Z6717 u18 18),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2411 48),(R Z7587 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3647⟩,⟨⟨Z920,(R Z5964 u74 74),Z920,Z920⟩,⟨Z1900,(R Z6957 u18 18),Z1900,Z1900⟩,⟨Z2833,(R (R (R Z7847 u54 54) u58 58) u118 118),Z2833,Z2833⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5067,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),Z6290,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2185 u74 74),(R (R (R Z7286 u54 54) u74 74) u118 118),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3182 u54 54)⟩,⟨⟨Z475,Z5267,Z475,Z475⟩,⟨(R u96 Z1451 96),Z6570,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2327,(R (R Z7481 u54 54) u118 118),Z2327,Z2327⟩,Z3430⟩,⟨⟨Z668,Z5727,Z668,Z668⟩,⟨(R u96 Z1648 96),Z6778,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z7624 u54 54) u58 58) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3710⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6038,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1984,Z7032,Z1984,Z1984⟩,(R u113 Z2933 113),Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1034 116),(R Z6128 u89 89),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z2024,(R (R (R Z7123 u54 54) u89 89) u118 118),Z2024,Z2024⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z294,Z5133,Z294,Z294⟩,⟨Z1307,(R Z6350 u18 18),Z1307,Z1307⟩,⟨Z2229,Z7328,Z2229,Z2229⟩,Z3261⟩,⟨⟨Z550,Z5493,Z550,Z550⟩,⟨(R u32 Z1520 32),(R Z6618 u58 58),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2347,(R Z7531 u18 18),Z2347,Z2347⟩,Z3508⟩,⟨⟨Z739,Z5825,Z739,Z739⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z6874 u54 54) u118 118),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z7773 u58 58),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3828⟩⟩,⟨⟨⟨Z158,Z4912,Z158,Z158⟩,⟨(R u85 Z1122 85),(R (R Z6190 u74 74) u89 89),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2065 112),(R (R Z7202 u18 18) u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z3078 u52 52) u58 58)⟩,⟨⟨(R Z347 u67 67),Z5185,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1380,Z6418,Z1380,Z1380⟩,⟨(R u48 Z2253 48),(R (R (R Z7389 u54 54) u58 58) u118 118),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3324⟩,⟨⟨(R Z612 u74 74),Z5583,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1573 32),(R (R Z6682 u54 54) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2388 112),(R Z7550 u18 18),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3613⟩,⟨⟨Z773,Z5865,Z773,Z773⟩,⟨Z1851,(R Z6918 u18 18),Z1851,Z1851⟩,⟨Z2787,(R Z7812 u58 58),Z2787,Z2787⟩,Z3864⟩⟩,⟨⟨⟨Z187,Z5016,Z187,Z187⟩,⟨(R u85 Z1186 85),Z6258,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2128,(R (R Z7240 u74 74) u89 89),Z2128,Z2128⟩,Z3147⟩,⟨⟨Z386,Z5254,Z386,Z386⟩,⟨(R u32 Z1419 32),(R Z6500 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R Z7410 u18 18),Z2295,Z2295⟩,Z3393⟩,⟨⟨Z648,Z5696,Z648,Z648⟩,⟨(R u96 Z1606 96),(R Z6728 u58 58),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R Z7602 u58 58),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3665⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5978,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1923,Z6970,Z1923,Z1923⟩,(R Z2839 u115 115),Z3885⟩⟩,⟨⟨⟨Z247,Z5071,Z247,Z247⟩,⟨(R u32 Z1221 32),Z6300,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2189,(R Z7293 u18 18),Z2189,Z2189⟩,Z3194⟩,⟨⟨(R Z481 u9 9),Z5287,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1458 96),(R (R Z6582 u54 54) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2331,(R Z7492 u18 18),Z2331,Z2331⟩,Z3437⟩,⟨⟨Z676,Z5738,Z676,Z676⟩,⟨(R u96 Z1652 96),(R (R Z6795 u18 18) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2474 112),(R Z7631 u58 58),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3756⟩,⟨⟨Z989,(R Z6048 u18 18),Z989,Z989⟩,⟨Z1995,(R Z7054 u18 18),Z1995,Z1995⟩,Z2979,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4839,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1071 85),Z6142,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z2028,Z7144,Z2028,Z2028⟩,Z3035⟩,⟨⟨Z298,Z5143,Z298,Z298⟩,⟨(R (R Z1333 u18 18) u58 58),(R (R (R Z6382 u18 18) u54 54) u118 118),(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2233,(R (R (R Z7348 u54 54) u89 89) u118 118),Z2233,Z2233⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z559 u67 67),Z5524,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1532 32),(R (R Z6634 u54 54) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R (R Z7536 u18 18) u58 58),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3528⟩,⟨⟨Z747,Z5830,Z747,Z747⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6882 u58 58),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2674 116),(R (R Z7787 u54 54) u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3832⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4926,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u85 Z1129 85),(R Z6206 u74 74),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2074 112),(R (R Z7208 u18 18) u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u116 Z3092 116)⟩,⟨⟨(R Z352 u67 67),Z5197,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1395,(R (R Z6430 u54 54) u118 118),Z1395,Z1395⟩,⟨(R u48 Z2260 48),Z7394,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3328⟩,⟨⟨(R Z617 u74 74),Z5649,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1578 32),(R Z6692 u58 58),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7559 u18 18) u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3617⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5883,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u116 Z1864 116),(R Z6932 u18 18),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2807,(R (R Z7823 u54 54) u118 118),Z2807,Z2807⟩,Z3870⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5056,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u85 Z1190 85),Z6268,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2134,(R Z7257 u74 74),Z2134,Z2134⟩,Z3153⟩,⟨⟨Z405,Z5259,Z405,Z405⟩,⟨(R u32 Z1430 32),(R (R (R Z6516 u54 54) u89 89) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2310,Z7419,Z2310,Z2310⟩,Z3399⟩,⟨⟨Z656,Z5702,Z656,Z656⟩,⟨(R u32 Z1629 32),(R Z6745 u58 58),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),(R (R Z7607 u54 54) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3684⟩,⟨⟨Z936,Z6002,Z936,Z936⟩,⟨Z1959,Z7001,Z1959,Z1959⟩,(R (R Z2866 u52 52) u54 54),Z4156⟩⟩,⟨⟨⟨Z263,Z5101,Z263,Z263⟩,⟨(R u96 Z1236 96),Z6318,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2204,(R (R Z7309 u18 18) u89 89),Z2204,Z2204⟩,Z3211⟩,⟨⟨Z518,Z5303,Z518,Z518⟩,⟨Z1482,(R Z6590 u58 58),Z1482,Z1482⟩,⟨Z2335,(R Z7497 u18 18),Z2335,Z2335⟩,Z3452⟩,⟨⟨Z705,Z5744,Z705,Z705⟩,⟨(R u96 Z1656 96),(R Z6802 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7707 u54 54) u89 89) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3761⟩,⟨⟨Z1017,Z6074,Z1017,Z1017⟩,⟨Z2007,(R (R Z7084 u18 18) u89 89),Z2007,Z2007⟩,(R Z2993 u114 114),Z4739⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4861,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z6156,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u48 Z2039 48),(R (R (R Z7164 u54 54) u58 58) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3046 u115 115)⟩,⟨⟨Z309,Z5147,Z309,Z309⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6392 u18 18) u58 58),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2237,(R Z7367 u58 58),Z2237,Z2237⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z564 u67 67),Z5560,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1547 96),Z6646,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),(R (R (R Z7541 u18 18) u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3557⟩,⟨⟨Z762,Z5849,Z762,Z762⟩,⟨Z1796,(R Z6904 u74 74),Z1796,Z1796⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7794 u58 58),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3856⟩⟩,⟨⟨⟨Z179,Z4957,Z179,Z179⟩,⟨Z1148,(R (R Z6224 u58 58) u74 74),Z1148,Z1148⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7213 u18 18) u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3108⟩,⟨⟨Z357,Z5224,Z357,Z357⟩,⟨Z1405,(R Z6438 u58 58),Z1405,Z1405⟩,⟨(R u112 Z2274 112),(R (R Z7400 u18 18) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3337⟩,⟨⟨Z628,Z5681,Z628,Z628⟩,⟨(R u32 Z1582 32),(R Z6706 u58 58),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2407 48),(R (R Z7564 u18 18) u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3632⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5954,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6948 u18 18) u89 89),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2821,(R (R (R Z7843 u54 54) u58 58) u118 118),Z2821,Z2821⟩,Z3875⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z5063,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z1199,(R Z6282 u58 58),Z1199,Z1199⟩,⟨(R Z2159 u58 58),(R (R (R Z7273 u54 54) u74 74) u118 118),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3157⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5263,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1444 96),(R Z6526 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2314,(R (R Z7463 u54 54) u118 118),Z2314,Z2314⟩,Z3420⟩,⟨⟨Z663,Z5707,Z663,Z663⟩,⟨(R u96 Z1644 96),(R Z6762 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2457 48),(R Z7615 u58 58),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3703⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6020 u58 58),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R Z7027 u54 54) u118 118),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,(R u113 Z2921 113),Z4492⟩⟩,⟨⟨⟨Z276,Z5108,Z276,Z276⟩,⟨(R u96 Z1244 96),(R (R Z6330 u54 54) u118 118),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2212,(R (R (R Z7315 u18 18) u54 54) u118 118),Z2212,Z2212⟩,Z3234⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5309,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u85 Z1501 85),Z6598,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2339,(R (R Z7513 u18 18) u89 89),Z2339,Z2339⟩,Z3462⟩,⟨⟨(R Z720 u74 74),Z5785,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6815 u58 58),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),(R (R (R Z7723 u54 54) u89 89) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3820⟩,⟨⟨Z1023,(R Z6090 u58 58),Z1023,Z1023⟩,⟨Z2014,(R Z7091 u18 18),Z2014,Z2014⟩,(R Z2998 u114 114),Z4751⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4767,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,Z6110,Z1029,Z1029⟩,⟨Z2021,(R Z7104 u58 58),Z2021,Z2021⟩,Z3018⟩,⟨⟨Z289,Z5127,Z289,Z289⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6342,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2225,Z7323,Z2225,Z2225⟩,Z3258⟩,⟨⟨Z542,Z5414,Z542,Z542⟩,⟨(R u85 Z1512 85),(R (R Z6612 u54 54) u118 118),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2344,(R (R (R Z7519 u18 18) u58 58) u89 89),Z2344,Z2344⟩,Z3503⟩,⟨⟨Z736,Z5816,Z736,Z736⟩,⟨(R u50 (R u34 Z1729 34) 50),(R (R Z6851 u54 54) u118 118),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u113 Z2515 113),(R Z7732 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4904,Z141,Z141⟩,⟨Z1095,(R Z6174 u74 74),Z1095,Z1095⟩,⟨(R u112 Z2058 112),(R (R Z7174 u18 18) u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3052⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5178,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1374,(R Z6408 u89 89),Z1374,Z1374⟩,⟨(R u48 Z2247 48),Z7376,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3320⟩,⟨⟨Z599,Z5576,Z599,Z599⟩,⟨(R u96 Z1559 96),(R (R Z6676 u54 54) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2385 112),(R (R (R Z7547 u18 18) u54 54) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3566⟩,⟨⟨Z768,Z5859,Z768,Z768⟩,⟨Z1818,(R (R Z6914 u58 58) u74 74),Z1818,Z1818⟩,⟨(R u113 Z2724 113),(R (R (R Z7809 u54 54) u58 58) u118 118),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3861⟩⟩,⟨⟨⟨Z184,Z5001,Z184,Z184⟩,⟨(R u85 Z1178 85),Z6244,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2113,(R (R Z7224 u58 58) u74 74),Z2113,Z2113⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z378,Z5247,Z378,Z378⟩,⟨(R Z1410 u89 89),Z6446,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2285 112),(R Z7407 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3375⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5686,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),Z6718,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),Z7597,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3649⟩,⟨⟨Z921,Z5966,Z921,Z921⟩,⟨Z1919,(R Z6958 u18 18),Z1919,Z1919⟩,⟨(R Z2834 u115 115),(R (R Z7848 u54 54) u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3880⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z5068,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u32 Z1216 32),Z6292,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R Z7290 u58 58) u74 74),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨Z476,Z5272,Z476,Z476⟩,⟨(R u96 Z1452 96),Z6572,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2328,(R (R Z7482 u54 54) u118 118),Z2328,Z2328⟩,Z3433⟩,⟨⟨Z669,Z5730,Z669,Z669⟩,⟨(R u96 Z1649 96),(R Z6779 u18 18),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2471 48),(R (R Z7625 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3719⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6040,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1989,(R (R Z7039 u18 18) u74 74),Z1989,Z1989⟩,(R u113 Z2936 113),Z4628⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z4778,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u116 Z1035 116),Z6134,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2025,(R (R Z7125 u58 58) u89 89),Z2025,Z2025⟩,Z3026⟩,⟨⟨Z295,Z5139,Z295,Z295⟩,⟨Z1310,(R Z6369 u18 18),Z1310,Z1310⟩,⟨Z2230,Z7330,Z2230,Z2230⟩,Z3262⟩,⟨⟨Z551,Z5501,Z551,Z551⟩,⟨(R u32 Z1522 32),Z6622,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2348,(R Z7532 u18 18),Z2348,Z2348⟩,Z3510⟩,⟨⟨Z740,Z5826,Z740,Z740⟩,⟨Z1765,(R (R (R Z6875 u54 54) u58 58) u118 118),Z1765,Z1765⟩,⟨(R u116 Z2671 116),Z7774,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3829⟩⟩,⟨⟨⟨Z159,Z4914,Z159,Z159⟩,⟨(R u85 Z1124 85),(R (R Z6192 u74 74) u89 89),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u112 Z2067 112),(R (R (R Z7204 u18 18) u74 74) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u116 Z3080 116)⟩,⟨⟨(R Z348 u67 67),Z5186,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1383,Z6420,Z1383,Z1383⟩,⟨(R u48 Z2254 48),(R (R Z7390 u54 54) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3325⟩,⟨⟨(R Z613 u74 74),Z5603,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1574 32),(R (R Z6684 u54 54) u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2389 112),(R Z7551 u18 18),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3614⟩,⟨⟨Z774,Z5870,Z774,Z774⟩,⟨(R u116 Z1852 116),(R (R Z6927 u54 54) u118 118),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2795,(R Z7815 u58 58),Z2795,Z2795⟩,Z3866⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5022,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u85 Z1187 85),Z6260,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2130,(R (R (R (R Z7243 u54 54) u74 74) u89 89) u118 118),Z2130,Z2130⟩,Z3150⟩,⟨⟨Z401,Z5256,Z401,Z401⟩,⟨(R u32 Z1420 32),(R Z6504 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2303,Z7415,Z2303,Z2303⟩,Z3394⟩,⟨⟨Z650,Z5697,Z650,Z650⟩,⟨(R u96 Z1607 96),Z6729,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),Z7603,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3666⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z5986 u89 89),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1924,(R (R (R Z6987 u54 54) u89 89) u118 118),Z1924,Z1924⟩,Z2840,Z3886⟩⟩,⟨⟨⟨Z258,Z5072,Z258,Z258⟩,⟨(R u96 Z1229 96),(R Z6306 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2192,(R (R Z7302 u54 54) u118 118),Z2192,Z2192⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z483 u9 9),Z5291,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1466,(R (R Z6584 u54 54) u118 118),Z1466,Z1466⟩,⟨Z2332,(R Z7493 u18 18),Z2332,Z2332⟩,Z3445⟩,⟨⟨Z694,Z5741,Z694,Z694⟩,⟨(R u96 Z1653 96),(R Z6798 u18 18),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2475 112),Z7632,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3758⟩,⟨⟨(R Z1014 u52 52),Z6050,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1996,(R (R Z7063 u54 54) u118 118),Z1996,Z1996⟩,Z2984,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4843,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u85 Z1077 85),Z6144,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2029,(R (R Z7147 u54 54) u118 118),Z2029,Z2029⟩,Z3037⟩,⟨⟨Z299,Z5144,Z299,Z299⟩,⟨Z1348,(R (R (R Z6384 u18 18) u54 54) u118 118),Z1348,Z1348⟩,⟨Z2234,(R Z7352 u89 89),Z2234,Z2234⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z560 u67 67),Z5537,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1534 32),(R (R Z6636 u54 54) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),(R Z7537 u18 18),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3531⟩,⟨⟨Z748,Z5831,Z748,Z748⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6887 u18 18),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R (R Z7788 u54 54) u58 58) u118 118),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3852⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4927,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1133,(R (R (R Z6214 u54 54) u74 74) u118 118),Z1133,Z1133⟩,⟨(R u112 Z2076 112),(R (R (R (R Z7210 u18 18) u54 54) u74 74) u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u116 Z3093 116)⟩,⟨⟨Z353,Z5198,Z353,Z353⟩,⟨Z1396,(R (R Z6432 u54 54) u118 118),Z1396,Z1396⟩,⟨(R u48 Z2261 48),(R Z7396 u58 58),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3331⟩,⟨⟨Z618,Z5658,Z618,Z618⟩,⟨(R u32 Z1579 32),Z6696,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z7560 u18 18) u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5926,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1866 u98 98),Z6933,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R (R Z7824 u54 54) u58 58) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3872⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5059,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1191,(R (R Z6274 u54 54) u118 118),Z1191,Z1191⟩,⟨Z2135,(R (R (R Z7260 u54 54) u74 74) u118 118),Z2135,Z2135⟩,Z3154⟩,⟨⟨(R u65 Z443 65),Z5260,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1431 32),(R Z6520 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2311,Z7422,Z2311,Z2311⟩,Z3412⟩,⟨⟨Z657,Z5704,Z657,Z657⟩,⟨(R u32 Z1636 32),Z6746,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2436 112),Z7610,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3697⟩,⟨⟨Z941,(R (R Z6012 u54 54) u118 118),Z941,Z941⟩,⟨(R (R Z1971 u98 98) u118 118),(R (R Z7004 u54 54) u118 118),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u116 Z2872 116),Z4172⟩⟩,⟨⟨⟨Z267,Z5103,Z267,Z267⟩,⟨(R u96 Z1238 96),Z6320,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2205,(R Z7311 u18 18),Z2205,Z2205⟩,Z3222⟩,⟨⟨Z519,Z5304,Z519,Z519⟩,⟨Z1485,(R Z6592 u58 58),Z1485,Z1485⟩,⟨Z2336,(R (R Z7498 u18 18) u58 58),Z2336,Z2336⟩,Z3454⟩,⟨⟨Z706,Z5745,Z706,Z706⟩,⟨(R u96 Z1657 96),(R (R Z6803 u18 18) u58 58),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2479 112),(R Z7708 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3762⟩,⟨⟨Z1018,Z6076,Z1018,Z1018⟩,⟨Z2009,(R Z7087 u18 18),Z2009,Z2009⟩,(R Z2994 u114 114),Z4741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),(R Z6158 u58 58),(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R u48 Z2044 48),(R (R Z7165 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3047 u115 115)⟩,⟨⟨Z310,Z5150,Z310,Z310⟩,⟨(R Z1359 u74 74),(R Z6396 u18 18),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2238,Z7368,Z2238,Z2238⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z565,Z5561,Z565,Z565⟩,⟨(R u96 Z1548 96),Z6648,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),(R Z7542 u18 18),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3559⟩,⟨⟨Z763,Z5852,Z763,Z763⟩,⟨(R Z1812 u115 115),(R (R Z6906 u74 74) u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7795 u58 58),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3857⟩⟩,⟨⟨⟨Z180,Z4992,Z180,Z180⟩,⟨Z1167,(R Z6226 u74 74),Z1167,Z1167⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7214 u18 18) u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3109⟩,⟨⟨Z359,Z5230,Z359,Z359⟩,⟨Z1406,(R Z6440 u58 58),Z1406,Z1406⟩,⟨(R u112 Z2275 112),(R Z7402 u18 18),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3339⟩,⟨⟨Z634,Z5682,Z634,Z634⟩,⟨(R u96 Z1599 96),Z6710,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2408 48),(R (R Z7565 u18 18) u58 58),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3641⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5956,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6951 u18 18),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2822,(R (R Z7844 u54 54) u118 118),Z2822,Z2822⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5064,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1206 32),(R Z6284 u58 58),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2165,(R (R (R Z7283 u54 54) u74 74) u118 118),Z2165,Z2165⟩,Z3158⟩,⟨⟨Z471,Z5264,Z471,Z471⟩,⟨(R u96 Z1445 96),(R Z6528 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2315,(R (R Z7469 u54 54) u118 118),Z2315,Z2315⟩,Z3424⟩,⟨⟨Z665,Z5712,Z665,Z665⟩,⟨(R u96 Z1645 96),(R Z6763 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2458 48),Z7616,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3704⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6030,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R (R Z7028 u54 54) u58 58) u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,(R u113 Z2924 113),Z4496⟩⟩,⟨⟨⟨Z284,Z5110,Z284,Z284⟩,⟨(R u96 Z1245 96),(R (R Z6332 u54 54) u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2214,(R Z7316 u18 18),Z2214,Z2214⟩,Z3235⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5353,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1502,Z6600,Z1502,Z1502⟩,⟨Z2340,(R (R Z7514 u18 18) u89 89),Z2340,Z2340⟩,Z3465⟩,⟨⟨Z721,Z5788,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6816,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),(R (R (R (R Z7724 u54 54) u58 58) u89 89) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3821⟩,⟨⟨(R u116 Z1024 116),Z6100,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2015,(R (R Z7092 u18 18) u58 58),Z2015,Z2015⟩,Z2999,Z4757⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25248 ok25248)
