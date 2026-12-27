import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s45320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056881) (lf 7305712385186817523750) (lf 57349)) (node (lf 92919941079177) (lf 1116982328255512604) (lf 92919941079177) (lf 92919941079177)) (node (lf 954875284611965122) (lf 9150422815860589019164) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853197) (lf 7305712368694143107080) (lf 14832853197) (lf 14832853197))) (node (node (lf 94568470151309) (lf 3227941) (lf 134156257230956) (lf 94568470151309)) (node (lf 16174686377) (lf 900827139535339566) (lf 16174686377) (lf 16174686377)) (node (lf 100344827939109294114947084) (lf 9372026949020989390894) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 581671) (lf 8707809035685718540300) (lf 581671) (lf 581671))) (node (node (lf 10256777031044749778950) (lf 3195219) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1515577) (lf 963882481382768716) (lf 1515577) (lf 1515577)) (node (lf 16174948497) (lf 909815645481811990) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 6567734527049943171094) (lf 16577896691) (lf 16577896691))) (node (node (lf 14832607389) (lf 3539327) (lf 14832607389) (lf 14832607389)) (node (lf 12684992669) (lf 7895981161854204739600) (lf 12684992669) (lf 12684992669)) (node (lf 5973401673) (lf 1107994367903711265) (lf 5973401673) (lf 5973401673)) (node (lf 16712130777) (lf 7453367395972985421850) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 9002920926362240368678) (lf 4764852231)) (node (lf 11068532865974057410572) (lf 927831144039825438) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 40136939708425) (lf 6862945487022662680606) (lf 40136939708425) (lf 40136939708425)) (node (lf 6376054815) (lf 9224470989938833129480) (lf 6376054815) (lf 6376054815))) (node (node (lf 113811198713999) (lf 3326257) (lf 8707773027779420438578) (lf 113811198713999)) (node (lf 31339638579237) (lf 954862087988478004) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 137449759055994) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 7305604285601620901902) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210760) (lf 3375457) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 963886879429279828) (lf 12416622745) (lf 12416622745)) (node (lf 51132995625029) (lf 11141390374) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407239156768852) (lf 129752439291926) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 105014032031887) (lf 963859940119330832) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 7895909108658213191704) (lf 12819325087) (lf 12819325087)) (node (lf 14564368537) (lf 1126035157578367094) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140459) (lf 7305658340891777351716) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 110511187435657) (lf 3522833) (lf 115460666966066) (lf 110511187435657)) (node (lf 61026184060967) (lf 819747502097350696) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 7379535385880762466334) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810641) (lf 7453223273088327909388) (lf 1810641) (lf 1810641))) (node (node (lf 114908697059469) (lf 3408193) (lf 9224434994127162933316) (lf 114908697059469)) (node (lf 1499191) (lf 1080963977066709046) (lf 1499191) (lf 1499191)) (node (lf 100948774286038799349235726) (lf 1125988426656464904) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091565) (lf 9002758783581515202574) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 32437673615371) (lf 3506545) (lf 32437673615371) (lf 32437673615371)) (node (lf 11585104751533025091610) (lf 1117012565295038554) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16443482325) (lf 13154656324) (lf 16443482325) (lf 16443482325)) (node (lf 9150688575524852891828) (lf 9076743922658138800150) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368227) (lf 900809545872900120) (lf 1368227) (lf 1368227)) (node (lf 466993) (lf 6862900449926877265948) (lf 466993) (lf 466993)) (node (lf 50033349713947) (lf 7453160220494521352200) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 9224173767756588924964) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 42334217674763) (lf 3293467) (lf 13288456262) (lf 42334217674763)) (node (lf 7583703087) (lf 819749701120606252) (lf 7583703087) (lf 7583703087)) (node (lf 1053955576194228418) (lf 8043744273325080887326) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1089999767986520226) (lf 134149814779916) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 14295670941) (lf 3539273) (lf 1107994367904038982) (lf 14295670941)) (node (lf 135802102669479) (lf 1144016570873266234) (lf 135802102669479) (lf 135802102669479)) (node (lf 5436465169) (lf 747675612126429198) (lf 5436465169) (lf 5436465169)) (node (lf 62129856700463) (lf 9076599803072016171022) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 119859250970779) (lf 3244411) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094124077) (lf 7822104113566684741648) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415315) (lf 16510099574) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775308983) (lf 9224119719063502241818) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239321546759) (lf 819744752848519196) (lf 30239321546759) (lf 30239321546759)) (node (lf 2105521) (lf 9297933718055750565916) (lf 2105521) (lf 2105521)) (node (lf 990912328639266970) (lf 7231871349203642138632) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2089087) (lf 1098968476817408036) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 872488965) (lf 2105585) (lf 9224173768856100552742) (lf 872488965)) (node (lf 101716168335497) (lf 756694358199435294) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630279) (lf 7600977378459460927516) (lf 1630279) (lf 1630279)) (node (lf 16980353237) (lf 8707754990291166740488) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828892453732493) (lf 3211559) (lf 16509747310) (lf 918828892453732493)) (node (lf 32439284441139) (lf 954858789453594670) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724082829) (lf 8043681238323460374586) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081609) (lf 9224434963340837355532) (lf 16712081609) (lf 16712081609))) (node (node (lf 118208171548823) (lf 3342675) (lf 118208171548823) (lf 118208171548823)) (node (lf 8120639543) (lf 1117004868713644108) (lf 8120639543) (lf 8120639543)) (node (lf 1522266157846528083) (lf 747686059164614682) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846348531) (lf 738672809643114518) (lf 16846348531) (lf 16846348531))) (node (node (lf 34636696870935) (lf 878287698908119056) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 8043564121643404345360) (lf 4228341815) (lf 4228341815)) (node (lf 8120901717) (lf 111061479833674) (lf 8120901717) (lf 8120901717)) (node (lf 136905641107641) (lf 9224254827052323602458) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1122313) (lf 3326217) (lf 9224317884044176670758) (lf 1122313)) (node (lf 130304007577741) (lf 963877533244899358) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101460473106039095304) (lf 7527046288075924013086) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 778333) (lf 8707502790911056789516) (lf 778333) (lf 778333))) (node (node (lf 113261375783055) (lf 3277107) (lf 1125997771565678642) (lf 113261375783055)) (node (lf 64325255864357) (lf 1116991674574110772) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 725164211529007112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 6125057700878335901710) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14563877015) (lf 3490145) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 1117009266760155220) (lf 16711622809) (lf 16711622809)) (node (lf 119311307530437) (lf 891803996489564198) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 7231925400095752077334) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 855771900802187406) (lf 1134996725959720976) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325175) (lf 6862900447727854010392) (lf 17114325175) (lf 17114325175)) (node (lf 9150562459341049888920) (lf 6567671468958578475016) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578791611) (lf 9076545771971115532324) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 109962438246537) (lf 3277079) (lf 135251876560946) (lf 109962438246537)) (node (lf 97318524477583) (lf 918826693899681832) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 7896044219945569435678) (lf 14027399305) (lf 14027399305)) (node (lf 1712289) (lf 7231871351402665394188) (lf 1712289) (lf 1712289))) (node (node (lf 97316510998665) (lf 3522881) (lf 7748542346939895201862) (lf 97316510998665)) (node (lf 65424767508519) (lf 1144014371850010678) (lf 65424767508519) (lf 65424767508519)) (node (lf 114912858300559) (lf 747686058225090572) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307497500845) (lf 107761669537806) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10404368998033204142090) (lf 3309941) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 105015911276699) (lf 1135039058432458864) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106587207) (lf 13556596769) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523817079) (lf 9224480004834669281302) (lf 8523817079) (lf 8523817079))) (node (node (lf 1315079681447624741) (lf 963859940656201752) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 96718788214909369626001440) (lf 7822131141761518780444) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104576584825608357357895706) (lf 9002686722688942260232) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 8707755005684329529380) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 42334217707533) (lf 3440925) (lf 115462277578826) (lf 42334217707533)) (node (lf 3288670225) (lf 927836092177694764) (lf 3288670225) (lf 3288670225)) (node (lf 44535388921925) (lf 9371927861033094037534) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876133) (lf 8707664920497642422284) (lf 1876133) (lf 1876133))) (node (node (lf 14228553880) (lf 3260747) (lf 8707809069770579001418) (lf 14228553880)) (node (lf 135801968418983) (lf 954873083104755784) (lf 135801968418983) (lf 135801968418983)) (node (lf 7583965257) (lf 801729253887852558) (lf 7583965257) (lf 7583965257)) (node (lf 69826438094895) (lf 9076680867865308987406) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10478020867438799962124) (lf 3391869) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094074909) (lf 6862891436130552741904) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415255) (lf 891810593559330866) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050661371822262) (lf 111061009776666) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100617059377319) (lf 900827138327379996) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663171) (lf 8043564128240474112028) (lf 1663171) (lf 1663171)) (node (lf 1810525) (lf 9002758780282980319240) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 9224480012531250675748) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 4630618117) (lf 3260675) (lf 8707755006783841157158) (lf 4630618117)) (node (lf 11879653513) (lf 810737553727979550) (lf 11879653513) (lf 11879653513)) (node (lf 12027664488512367419398) (lf 8043708243428550230044) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16980353181) (lf 9224263824355973709832) (lf 16980353181) (lf 16980353181))) (node (node (lf 43432789811215) (lf 3457321) (lf 137455463252086) (lf 43432789811215)) (node (lf 102816619602099) (lf 1116988376039227438) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306960629963) (lf 8855419042361449857082) (lf 130306960629963) (lf 130306960629963)) (node (lf 136355549839560) (lf 82472901722126) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 117658348617879) (lf 3359063) (lf 117658348617879) (lf 117658348617879)) (node (lf 3825541145) (lf 954876381639639118) (lf 3825541145) (lf 3825541145)) (node (lf 120410953392339) (lf 11006148641) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315699) (lf 7305658333195195957270) (lf 16846315699) (lf 16846315699))) (node (node (lf 52231030431771) (lf 783715955024183312) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 8043681215233716191248) (lf 4228309039) (lf 4228309039)) (node (lf 8120901657) (lf 1108000964973576225) (lf 8120901657) (lf 8120901657)) (node (lf 69827377979483) (lf 9224263834251578359834) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 22541666230281) (lf 3326221) (lf 9224434977634488516646) (lf 22541666230281)) (node (lf 130304812884109) (lf 1116982328389730334) (lf 130304812884109) (lf 130304812884109)) (node (lf 13490512069) (lf 7600842271570151194654) (lf 13490512069) (lf 13490512069)) (node (lf 761945) (lf 8707538819708075819020) (lf 761945) (lf 761945))) (node (node (lf 9346855575561) (lf 3391797) (lf 891820485741428804) (lf 9346855575561)) (node (lf 12685058227) (lf 900819991971561526) (lf 12685058227) (lf 12685058227)) (node (lf 1695823) (lf 10805641224) (lf 1695823) (lf 1695823)) (node (lf 132507057873101) (lf 91268994875406) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7969822190145161576584) (lf 3178861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67624059232307) (lf 981902377450422358) (lf 67624059232307) (lf 67624059232307)) (node (lf 134704470319301) (lf 91270270533670) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028021) (lf 9076599807470062682134) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 270365) (lf 878288798956634136) (lf 270365) (lf 270365)) (node (lf 9371806279240076607646) (lf 7600842268271616311320) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 51133398212635) (lf 6124958618387998687240) (lf 51133398212635) (lf 51133398212635)) (node (lf 9372081034555501002938) (lf 108862657576996) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 1812045835) (lf 3408153) (lf 129755526299716) (lf 1812045835)) (node (lf 96768768655502) (lf 963862690173468712) (lf 96768768655502) (lf 96768768655502)) (node (lf 50033081294923) (lf 9297996769550045495326) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876163) (lf 9076545758776975998988) (lf 1876163) (lf 1876163))) (node (node (lf 6493974569610265067656) (lf 3227973) (lf 9076707920249398837318) (lf 6493974569610265067656)) (node (lf 65424633258023) (lf 954865386523361338) (lf 65424633258023) (lf 65424633258023)) (node (lf 936862535504150670) (lf 891801246301208588) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8855504637150434525356) (lf 129751902421006) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1144052854756982908) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 47834326425623) (lf 15838576673) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440148023) (lf 8707601877799440515098) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517413531813) (lf 1134996726496591896) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564833) (lf 9150296715071022415900) (lf 1564833) (lf 1564833)) (node (lf 138003542139083) (lf 7231862342004387381256) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245757) (lf 7748542328248197529636) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 42334217805837) (lf 3359007) (lf 135253487173706) (lf 42334217805837)) (node (lf 11879702701) (lf 1080958479508570156) (lf 11879702701) (lf 11879702701)) (node (lf 59928551710733) (lf 6862999537914772619308) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443547845) (lf 882782500161093644) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650343447) (lf 3391821) (lf 1098989367538335818) (lf 30238650343447)) (node (lf 135802505322647) (lf 1080973872671359048) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027448521) (lf 945833995731091470) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991998988336) (lf 8707773007988211138574) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10478164998020239958028) (lf 3506557) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8389107741) (lf 6346391609265000529936) (lf 8389107741) (lf 8389107741)) (node (lf 135804116066455) (lf 1107993268392067105) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 134150754304026) (lf 2039929) (lf 2039929))) (node (node (lf 100067236438178) (lf 927848736091652124) (lf 100067236438178) (lf 100067236438178)) (node (lf 42336097181701) (lf 8043600157037493141532) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241869853) (lf 107761266884616) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889919) (lf 111061815083046) (lf 140204578889919) (lf 140204578889919))))) (node (node (node (node (lf 2617319431) (lf 3350935) (lf 9224263840848648126502) (lf 2617319431)) (node (lf 26941055082509) (lf 900809546275553310) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661167575234) (lf 8855419025868775440412) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604059) (lf 1062924286232985608) (lf 8523604059) (lf 8523604059))) (node (node (lf 81605370723245044590043142) (lf 3457325) (lf 7453376416366379712562) (lf 81605370723245044590043142)) (node (lf 1089971177462849698) (lf 837768497676632116) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 114912724033677) (lf 9298113888429124780108) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355549610152) (lf 675618016813301774) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 1080977171206242382) (lf 12416639145) (lf 12416639145)) (node (lf 1089990970819895490) (lf 945846092506480676) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 68727597867093) (lf 97866601611286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572614550798350) (lf 900809545336029200) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 5829873772398985314328) (lf 8523341871) (lf 8523341871)) (node (lf 16711885015) (lf 135250735710318) (lf 16711885015) (lf 16711885015)) (node (lf 13946306041455445753914) (lf 9002956948562189631514) (lf 13946306041455445753914) (lf 13946306041455445753914)))) (node (node (node (lf 79790579942186610048679940) (lf 3408145) (lf 9224480013630762303526) (lf 79790579942186610048679940)) (node (lf 1062952877965025420) (lf 774711505823563816) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14564270279) (lf 8043591150937750011934) (lf 14564270279) (lf 14564270279)) (node (lf 1056849) (lf 7231817308207136849932) (lf 1056849) (lf 1056849))) (node (node (lf 82209907429036952849072136) (lf 3391803) (lf 9224281871739832057924) (lf 82209907429036952849072136)) (node (lf 16443187381) (lf 927841589735833654) (lf 16443187381) (lf 16443187381)) (node (lf 61028197556239) (lf 945844441561317384) (lf 61028197556239) (lf 61028197556239)) (node (lf 130307900154029) (lf 7453232281387094294542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 50029859676187) (lf 3408241) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624193450011) (lf 1135024766928781398) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368581) (lf 11946696754) (lf 14564368581) (lf 14564368581)) (node (lf 139104664330421) (lf 7748524306153106620438) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319069) (lf 810737553325326360) (lf 1319069) (lf 1319069)) (node (lf 516129) (lf 6346391615862070296604) (lf 516129) (lf 516129)) (node (lf 52232909905947) (lf 6051207670890045292552) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 11006754852) (lf 2072701) (lf 2072701)))) (node (node (node (lf 5033385995) (lf 3522841) (lf 137452107808836) (lf 5033385995)) (node (lf 1450033) (lf 1134999476013858856) (lf 1450033) (lf 1450033)) (node (lf 120410416455883) (lf 8043699237328807100446) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925283) (lf 111060070252556) (lf 1925283) (lf 1925283))) (node (node (lf 7674638256168252833928) (lf 3342663) (lf 9224317901636362715206) (lf 7674638256168252833928)) (node (lf 93696104730989123407757334) (lf 1080966176089964602) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1712209) (lf 725164211931660302) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 137448483930126) (lf 8523751535) (lf 8523751535))) (node (node (lf 102265185861787) (lf 3506553) (lf 102265185861787) (lf 102265185861787)) (node (lf 1126003273486450842) (lf 6346364587667236257808) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 103366625961301253300994070) (lf 2105454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775538391) (lf 6567788572444494970906) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1026919682631049378) (lf 756694358065217564) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1515697) (lf 8043537106642709839900) (lf 1515697) (lf 1515697)) (node (lf 120410684874907) (lf 9076536749378697986056) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131196) (lf 8707809048879858073636) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 95118293082253) (lf 3490079) (lf 134154512400466) (lf 95118293082253)) (node (lf 11879686313) (lf 810743601377476654) (lf 11879686313) (lf 11879686313)) (node (lf 51132458639373) (lf 9298140892434703007788) (lf 51132458639373) (lf 51132458639373)) (node (lf 909383) (lf 9224263826554996965388) (lf 909383) (lf 909383))) (node (node (lf 47830836371463) (lf 3539277) (lf 9224480037820018114642) (lf 47830836371463)) (node (lf 9076653869361651925142) (lf 1144024267454660680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16174948557) (lf 1107974028549603342) (lf 16174948557) (lf 16174948557)) (node (lf 16175177905) (lf 1098956382189502478) (lf 16175177905) (lf 16175177905))) (node (node (lf 103914386186381) (lf 3408255) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091067) (lf 7895918111459421437968) (lf 16980091067) (lf 16980091067)) (node (lf 1108004270018969750) (lf 909835985037639750) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 13872528070710259286072) (lf 7748434236359582302234) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 22542605918217) (lf 963877533110681628) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459208065542299652) (lf 7822257242551085383708) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8389369933) (lf 9127706632) (lf 8389369933) (lf 8389369933)) (node (lf 140754603131070) (lf 134151559610406) (lf 140754603131070) (lf 140754603131070)))))) (node (node (node (node (node (lf 90117) (lf 2105599) (lf 801732000519438374) (lf 90117)) (node (lf 11342766245) (lf 1134996726765027356) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649893058) (lf 9297996768450533867548) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16980353243) (lf 801715507845021704) (lf 16980353243) (lf 16980353243))) (node (node (lf 112160656195725) (lf 3260709) (lf 135255768875116) (lf 112160656195725)) (node (lf 16174686353) (lf 918829992434565166) (lf 16174686353) (lf 16174686353)) (node (lf 100344827939109294114897932) (lf 8043618184630142189620) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1612353545167224870) (lf 1062926485256241164) (lf 1612353545167224870) (lf 1612353545167224870))) (node (node (lf 10256777044238889312262) (lf 3227987) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655861) (lf 963882483530252364) (lf 3825655861) (lf 3825655861)) (node (lf 8855378520966094717072) (lf 1062938032812687382) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 9076491721079005593622) (lf 16846332147) (lf 16846332147))) (node (node (lf 8117414157133615939724) (lf 734170311808974864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091053) (lf 6715398548333900709904) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 1107994370789785670) (lf 8120901719) (lf 8120901719)) (node (lf 16712130745) (lf 7748515301152875118618) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 2617434119) (lf 3178761) (lf 9076707902657212792870) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 954852741804097566) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120437257) (lf 8043537107742221467678) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523604047) (lf 6124958620587021942796) (lf 8523604047) (lf 8523604047))) (node (node (lf 113811198828687) (lf 3162419) (lf 909824988646293554) (lf 113811198828687)) (node (lf 33538661834789) (lf 963869287243235380) (lf 33538661834789) (lf 33538661834789)) (node (lf 130306960629901) (lf 725156514947497992) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 7453178238191565750286) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10330573028833030774792) (lf 3408225) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16711622837) (lf 963886881576763476) (lf 16711622837) (lf 16711622837)) (node (lf 64327135158341) (lf 11141128230) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407239156768820) (lf 10067230742) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 105014031999119) (lf 981874338628845584) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325179) (lf 8043483061248158040088) (lf 17114325179) (lf 17114325179)) (node (lf 16711885001) (lf 6051162634893771505672) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140443) (lf 7453232293481722200100) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 110512261243017) (lf 3162391) (lf 129754318340146) (lf 110512261243017)) (node (lf 61026049777679) (lf 837761900606865448) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270277) (lf 7527109338470707314718) (lf 14564270277) (lf 14564270277)) (node (lf 1810593) (lf 8707601870102859120652) (lf 1810593) (lf 1810593))) (node (node (lf 97316511015049) (lf 3440961) (lf 1098986069003452484) (lf 97316511015049)) (node (lf 31339772796967) (lf 1116992774085738550) (lf 31339772796967) (lf 31339772796967)) (node (lf 100949364644900102929465358) (lf 675616918576742412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 9076545759876487626766) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50029859659787) (lf 3539313) (lf 50029859659787) (lf 50029859659787)) (node (lf 103916399648923) (lf 1135026963804553306) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443416773) (lf 13288128545) (lf 16443416773) (lf 16443416773)) (node (lf 9298262528114529304756) (lf 1098960780236013590) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1466531) (lf 918823944382414872) (lf 1466531) (lf 1466531)) (node (lf 1056825) (lf 7379409283991684235292) (lf 1056825) (lf 1056825)) (node (lf 67626072694811) (lf 7748308125674411048968) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 8707745998485074772004) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 15944059559941) (lf 3326235) (lf 134153707094086) (lf 15944059559941)) (node (lf 3288703017) (lf 837764099630121004) (lf 3288703017) (lf 3288703017)) (node (lf 1053962173263995074) (lf 8855419026968287068190) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1941733) (lf 135249326424076) (lf 1941733) (lf 1941733))) (node (node (lf 12080873624) (lf 3162443) (lf 9076897071433748742214) (lf 12080873624)) (node (lf 135802102669463) (lf 918844286085726280) (lf 135802102669463) (lf 135802102669463)) (node (lf 5436448841) (lf 9529729038) (lf 5436448841) (lf 5436448841)) (node (lf 8523735119) (lf 7453367389375915655182) (lf 8523735119) (lf 8523735119))) (node (node (lf 1286173) (lf 3277179) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 7895891089861657165840) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748119) (lf 16778215457) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421719) (lf 97866870046746) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3691372583) (lf 837759151358033948) (lf 3691372583) (lf 3691372583)) (node (lf 9445588753034933305504) (lf 6862972507520915324956) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1126020867820241050) (lf 7305658325498614562824) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 69827243729007) (lf 1107975676206366756) (lf 69827243729007) (lf 69827243729007))))) (node (node (node (node (lf 2483101701) (lf 3162371) (lf 9076680881059448520742) (lf 2483101701)) (node (lf 12416524455) (lf 774708756708950046) (lf 12416524455) (lf 12416524455)) (node (lf 47834058006599) (lf 7822338307344378200092) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832803997) (lf 891787500392595464) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171471) (lf 3309863) (lf 16778215534) (lf 1171471)) (node (lf 168228903354419) (lf 963865988708352046) (lf 168228903354419) (lf 168228903354419)) (node (lf 121509793849541) (lf 8043699252721969889338) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712081577) (lf 1107962482066833420) (lf 16712081577) (lf 16712081577))) (node (node (lf 118209782161559) (lf 3391829) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639465) (lf 1135019267223158860) (lf 3825639465) (lf 3825639465)) (node (lf 185823237144659) (lf 10335035418) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577880275) (lf 9076536757075279380502) (lf 16577880275) (lf 16577880275))) (node (node (lf 52228882915351) (lf 734173610343907344) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 8855220860888101011472) (lf 4228341807) (lf 4228341807)) (node (lf 5973385241) (lf 1107996569813041226) (lf 5973385241) (lf 5973385241)) (node (lf 16711884985) (lf 7453376403172240179226) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 13745036271623) (lf 3178765) (lf 1062940778907402278) (lf 13745036271623)) (node (lf 103915460010125) (lf 981874339568369694) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101460473106039078920) (lf 8043555122140730982430) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778329) (lf 639588120282644492) (lf 778329) (lf 778329))) (node (node (lf 927837191354318991) (lf 3309875) (lf 9076897060438632464434) (lf 927837191354318991)) (node (lf 11363716799950966136882) (lf 1135006073083625524) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8707854109071898132620) (lf 738678858701897736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639378441600868396) (lf 90169483231246) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (node (lf 9150418326558640242840) (lf 1135023665269669972) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368595) (lf 891803994342080550) (lf 14564368595) (lf 14564368595)) (node (lf 139104664576181) (lf 7305712376390724501526) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 855771900802154638) (lf 1144003925214478352) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819226783) (lf 7600770210677578252312) (lf 12819226783) (lf 12819226783)) (node (lf 1794139) (lf 7231754255613330292744) (lf 1794139) (lf 1794139)) (node (lf 140204578660539) (lf 9224119724561060380708) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 109962438312073) (lf 3293463) (lf 137450899849266) (lf 109962438312073)) (node (lf 105015105872015) (lf 918841537642201128) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564270217) (lf 8043618172535514284062) (lf 14564270217) (lf 14564270217)) (node (lf 1153042465383121056) (lf 7305658327697637818380) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 114908697043081) (lf 3547567) (lf 8707773038774536716358) (lf 114908697043081)) (node (lf 34638307680295) (lf 900822190994817082) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858267791) (lf 9395511308) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127393965) (lf 108861181181966) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10404369013426501156891) (lf 3342709) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001528610995) (lf 1144046257687216240) (lf 138001528610995) (lf 138001528610995)) (node (lf 48934106587159) (lf 13557309514) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511255) (lf 90170288537626) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1315075283132653572) (lf 963877532842246168) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1564861) (lf 7895918118056491204636) (lf 1564861) (lf 1564861)) (node (lf 121510733439179) (lf 9076473698983914684424) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 891802893555384356) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 24740957888517) (lf 3473693) (lf 129755928952906) (lf 24740957888517)) (node (lf 7583703081) (lf 954857689941966892) (lf 7583703081) (lf 7583703081)) (node (lf 51132458688581) (lf 7600842277067709333544) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443613413) (lf 9076599801972504543244) (lf 16443613413) (lf 16443613413))) (node (node (lf 14228553884) (lf 3293515) (lf 1062960570116702282) (lf 14228553884)) (node (lf 135801968418967) (lf 963880282359513160) (lf 135801968418967) (lf 135801968418967)) (node (lf 5436416017) (lf 801718807654973454) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 891790798927478798) (lf 1974385) (lf 1974385))) (node (node (lf 10478164982626875817996) (lf 3416479) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8389107765) (lf 7600761199080276983824) (lf 8389107765) (lf 8389107765)) (node (lf 135804116164807) (lf 97863917256737) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516011702) (lf 115459056353306) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 819750800968704162) (lf 918823944650850332) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1728707) (lf 8043591149838238384156) (lf 1728707) (lf 1728707)) (node (lf 6241869909) (lf 9076545756577952743432) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 97867675353126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 4630814725) (lf 3293443) (lf 891803993067012134) (lf 4630814725)) (node (lf 12416524425) (lf 819744752982736926) (lf 12416524425) (lf 12416524425)) (node (lf 118211393167559) (lf 8043735265026314502172) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298154428528259072156) (lf 8707773004689676255240) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 43433863553039) (lf 3506473) (lf 7305793456577180106802) (lf 43433863553039)) (node (lf 133602945179827) (lf 1135002774548742190) (lf 133602945179827) (lf 133602945179827)) (node (lf 121509793849485) (lf 9150566947541339553850) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549839528) (lf 6567716508253387145230) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 117659959230615) (lf 3408215) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639529) (lf 963883580894396494) (lf 8120639529) (lf 8120639529)) (node (lf 133605361377491) (lf 11007172644) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 7748380190965030502422) (lf 16309182643) (lf 16309182643))) (node (node (lf 52228882882575) (lf 810737552788455440) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309023) (lf 7600977371862391160848) (lf 4228309023) (lf 4228309023)) (node (lf 103972048106303450790821912) (lf 1108000967859552338) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 69827377979451) (lf 909811794506760218) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 40133852274697) (lf 3211535) (lf 1098969576329035814) (lf 40133852274697)) (node (lf 846773498580074636) (lf 1134996726899245086) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 110514274869385) (lf 8043564129339985739806) (lf 110514274869385) (lf 110514274869385)) (node (lf 761937) (lf 9076473701182937939980) (lf 761937) (lf 761937))) (node (node (lf 82208726765350394861289480) (lf 3424565) (lf 9076689904751377694788) (lf 82208726765350394861289480)) (node (lf 134702859460787) (lf 900827140072210486) (lf 134702859460787) (lf 134702859460787)) (node (lf 61028197556295) (lf 801729253485199368) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 6567788565847425204238) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269787) (lf 3244397) (lf 1269787) (lf 1269787)) (node (lf 67624059232283) (lf 1080981569252753494) (lf 67624059232283) (lf 67624059232283)) (node (lf 14295916741) (lf 1107976778603741222) (lf 14295916741) (lf 14295916741)) (node (lf 136905641074869) (lf 7748515298953851863062) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 270361) (lf 756694357796782104) (lf 270361) (lf 270361)) (node (lf 516157) (lf 8043618169236979400728) (lf 516157) (lf 516157)) (node (lf 67626206978075) (lf 78074452492296) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034554964132026) (lf 111061680865316) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 5033271307) (lf 3424537) (lf 13154238532) (lf 5033271307)) (node (lf 104465417232526) (lf 981877088682983464) (lf 104465417232526) (lf 104465417232526)) (node (lf 1486230763086635018) (lf 9371783745845017919518) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1876131) (lf 97865930522636) (lf 1876131) (lf 1876131))) (node (node (lf 7674566190327676371080) (lf 3260741) (lf 9224281872839343685702) (lf 7674566190327676371080)) (node (lf 65424633258007) (lf 963872585778118714) (lf 65424633258007) (lf 65424633258007)) (node (lf 114363102478478) (lf 945844441829752844) (lf 114363102478478) (lf 114363102478478)) (node (lf 9298240007368015970476) (lf 9530359822) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004373065261234) (lf 1144052856904466556) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 65426781003799) (lf 901153) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 738675008666370074) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692598437) (lf 1144003925751349272) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548473) (lf 9297870667660967264284) (lf 1548473) (lf 1548473)) (node (lf 121510733373595) (lf 7305649318299359805448) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067180221) (lf 8707773020082839044132) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 81000833945388945089052676) (lf 3408159) (lf 137452510462026) (lf 81000833945388945089052676)) (node (lf 11879702697) (lf 1116987276527599660) (lf 11879702697) (lf 11879702697)) (node (lf 59928820162629) (lf 9297969755648862617644) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547813) (lf 9076680866765797359628) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836387863) (lf 3440973) (lf 9224471026222716846154) (lf 47830836387863)) (node (lf 135801968320663) (lf 1117002669690388552) (lf 135801968320663) (lf 135801968320663)) (node (lf 16174948559) (lf 88520216395790) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132323012656) (lf 909805197436993550) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10537361549) (lf 3539325) (lf 10537361549) (lf 10537361549)) (node (lf 12685107381) (lf 6420178585559972954128) (lf 12685107381) (lf 12685107381)) (node (lf 1108004270019068102) (lf 1126007669787672644) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872528070710259515480) (lf 135250265948186) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1384489) (lf 954852741669879836) (lf 1384489) (lf 1384489)) (node (lf 46734412128261) (lf 7379535384781250838556) (lf 46734412128261) (lf 46734412128261)) (node (lf 6241820749) (lf 108860778528776) (lf 6241820749) (lf 6241820749)) (node (lf 140754603163894) (lf 115459861659686) (lf 140754603163894) (lf 140754603163894))))) (node (node (node (node (lf 4764803079) (lf 3449251) (lf 7748542329347709157414) (lf 4764803079)) (node (lf 59926672416805) (lf 900827138461597726) (lf 59926672416805) (lf 59926672416805)) (node (lf 117661570228418) (lf 9150566931048665137180) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087583) (lf 9003074032256896827400) (lf 6376087583) (lf 6376087583))) (node (node (lf 81605370723245044522893318) (lf 3522861) (lf 7748524321546269409330) (lf 81605370723245044522893318)) (node (lf 1089973376486105250) (lf 900818892459933748) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 130306155323533) (lf 88520082333708) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 9076473702282449567758) (lf 16846266603) (lf 16846266603))) (node (node (lf 10330428900450345598984) (lf 3391835) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12416639129) (lf 1117005968225271886) (lf 12416639129) (lf 12416639129)) (node (lf 1089990970954113218) (lf 90170758905892) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 107762206408726) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550765582) (lf 918823943845543952) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 6346382606463792283672) (lf 8523341855) (lf 8523341855)) (node (lf 14564384921) (lf 137449758998638) (lf 14564384921) (lf 14564384921)) (node (lf 1702428837122097210) (lf 1098962979259269146) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 79791760533807327459983364) (lf 3440913) (lf 107764085456946) (lf 79791760533807327459983364)) (node (lf 1062952877763625100) (lf 783718705078321192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502125705) (lf 6863008537417445982238) (lf 119310502125705) (lf 119310502125705)) (node (lf 663585) (lf 7748326142271943819276) (lf 663585) (lf 663585))) (node (node (lf 82209907429036952849055752) (lf 3506491) (lf 9076743947946906239044) (lf 82209907429036952849055752)) (node (lf 16443220149) (lf 954863187500105782) (lf 16443220149) (lf 16443220149)) (node (lf 61028197523471) (lf 88519813742600) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091621) (lf 7748380186566983991310) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 32437539397643) (lf 3441009) (lf 32437539397643) (lf 32437539397643)) (node (lf 67623924949019) (lf 1144031964036055126) (lf 67623924949019) (lf 67623924949019)) (node (lf 16443449557) (lf 11946434610) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040563618513108) (lf 8707754997987748134934) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1319065) (lf 819744752580083736) (lf 1319065) (lf 1319065)) (node (lf 499769) (lf 6420178592157042720796) (lf 499769) (lf 499769)) (node (lf 52232909840411) (lf 6124994647185017716744) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732084845) (lf 134151425392676) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1155085) (lf 3195163) (lf 111063962566726) (lf 1155085)) (node (lf 3288719405) (lf 1144006675268616232) (lf 3288719405) (lf 3288719405)) (node (lf 129206509478091) (lf 7896134291938117009438) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990851) (lf 115458116829196) (lf 1990851) (lf 1990851))) (node (node (lf 12147990681) (lf 3424585) (lf 1062958371093446726) (lf 12147990681)) (node (lf 101717107957927) (lf 1116994973108994106) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436465229) (lf 738678859104550926) (lf 5436465229) (lf 5436465229)) (node (lf 7584210991) (lf 7305712371992677990414) (lf 7584210991) (lf 7584210991))) (node (node (lf 119857371906203) (lf 3539321) (lf 119857371906203) (lf 119857371906203)) (node (lf 1126004372998078618) (lf 6420151563962208682000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103367511432038939215151126) (lf 16375513121) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538359) (lf 7453232287984164061210) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1368103) (lf 774708756574732316) (lf 1368103) (lf 1368103)) (node (lf 1515681) (lf 6862963500321660567580) (lf 1515681) (lf 1515681)) (node (lf 138003407855771) (lf 9224110701968642834440) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345000124) (lf 945846089083928612) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 112710479126669) (lf 3522847) (lf 135254024044626) (lf 112710479126669)) (node (lf 11879686289) (lf 819750800632234030) (lf 11879686289) (lf 11879686289)) (node (lf 59928551661581) (lf 7600878309163263246382) (lf 59928551661581) (lf 59928551661581)) (node (lf 909351) (lf 7748542315054057996300) (lf 909351) (lf 909351))) (node (node (lf 47832447049751) (lf 3359055) (lf 9224471044914414518380) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1144024269602144328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432081) (lf 10066599958) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 1107963581578461198) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121506572230797) (lf 3441023) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 8043492064049366286352) (lf 12685058221) (lf 12685058221)) (node (lf 1108003719927611542) (lf 945864784204152902) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872528070710125068344) (lf 801725403449671706) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10920724715757726105608) (lf 981874339434151964) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1459212463588810756) (lf 7896044218846057807900) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6241755165) (lf 134149546344456) (lf 6241755165) (lf 6241755165)) (node (lf 1056895) (lf 135251071254566) (lf 1056895) (lf 1056895)))))) (node (node (node (node (node (lf 141837671120900) (lf 2105597) (lf 9002812839971183280166) (lf 141837671120900)) (node (lf 97318121824393) (lf 1135014318951071772) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276696404162) (lf 9371783744745506291740) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 14832853149) (lf 9076599799773481287688) (lf 14832853149) (lf 14832853149))) (node (node (lf 112161729937549) (lf 3309861) (lf 137454792163436) (lf 112161729937549)) (node (lf 8855234388183685070992) (lf 918841538044854318) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912724082885) (lf 9297996781644673400884) (lf 114912724082885) (lf 114912724082885)) (node (lf 16711983305) (lf 9003074034455920082956) (lf 16711983305) (lf 16711983305))) (node (node (lf 10256777044239291965446) (lf 3277139) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825655849) (lf 981896879892283468) (lf 3825655849) (lf 3825655849)) (node (lf 1728595) (lf 1098966829831716886) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 7305649325995941199894) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 878285499884830736) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 7527055287578597376016) (lf 16980091037) (lf 16980091037)) (node (lf 5973401625) (lf 945866983227408458) (lf 5973401625) (lf 5973401625)) (node (lf 16712114393) (lf 8707745992987516633114) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 9224281855247157641254) (lf 4764917767)) (node (lf 97318390243469) (lf 954870333990141982) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 6420241643651337650206) (lf 48933166948361) (lf 48933166948361)) (node (lf 6375989279) (lf 78074720927756) (lf 6375989279) (lf 6375989279))) (node (node (lf 95668115996815) (lf 3195187) (lf 945853785665323058) (lf 95668115996815)) (node (lf 64325524299827) (lf 981883685752750132) (lf 64325524299827) (lf 64325524299827)) (node (lf 8707854109071898132676) (lf 725157614459142152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 7748326143371455447054) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10268893321) (lf 3440993) (lf 10268893321) (lf 10268893321)) (node (lf 12416524441) (lf 981901277938794580) (lf 12416524441) (lf 12416524441)) (node (lf 12544308438262711230546) (lf 17248337958) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675405039931916340) (lf 135249997512726) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 720663361889681550) (lf 1080953530431176720) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819292335) (lf 6346391613663047041048) (lf 12819292335) (lf 12819292335)) (node (lf 14564270233) (lf 6124949611188743929864) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140411) (lf 747687705479266340) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 92369178460297) (lf 3211543) (lf 11946278962) (lf 92369178460297)) (node (lf 11142328850567662002190) (lf 900812295390167080) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 119310502109321) (lf 7600896314765679738910) (lf 119310502109321) (lf 119310502109321)) (node (lf 1777873) (lf 738667312084975628) (lf 1777873) (lf 1777873))) (node (node (lf 114908697059465) (lf 3473729) (lf 1126007667170328644) (lf 114908697059465)) (node (lf 31339772796951) (lf 1135007172595253302) (lf 31339772796951) (lf 31339772796951)) (node (lf 100949364644900102929432590) (lf 725164211797442572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 9224119712466432475150) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 50031738740763) (lf 3178869) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393267) (lf 1144034163059310682) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003002018649834406084) (lf 13288874054) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298276040562678857908) (lf 1107967979624972310) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351717) (lf 927831143637172248) (lf 1351717) (lf 1351717)) (node (lf 401441) (lf 7526983236581629083676) (lf 401441) (lf 401441)) (node (lf 67626072629275) (lf 8707538817509052563464) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 882795694300626980) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 24740957921293) (lf 3375389) (lf 135253218738246) (lf 24740957921293)) (node (lf 3288702993) (lf 900814494413422636) (lf 3288702993) (lf 3288702993)) (node (lf 1053962173398212802) (lf 9150566932148176764958) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007269) (lf 137448349712396) (lf 2007269) (lf 2007269))) (node (node (lf 14228357272) (lf 3195211) (lf 9224471024023693590598) (lf 14228357272)) (node (lf 105015642841255) (lf 918844288233209928) (lf 105015642841255) (lf 105015642841255)) (node (lf 7583965261) (lf 10805690382) (lf 7583965261) (lf 7583965261)) (node (lf 8523735087) (lf 8707745986390446866446) (lf 8523735087) (lf 8523735087))) (node (node (lf 33537051025421) (lf 3342715) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 5829873768000938803216) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 16778535034) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 107762474844186) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691307015) (lf 878304192388087836) (lf 3691307015) (lf 3691307015)) (node (lf 1614019) (lf 7527055294175667142684) (lf 1614019) (lf 1614019)) (node (lf 1126020867820175514) (lf 8707610875103090622472) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 69827243728991) (lf 9076897052742051069988) (lf 69827243728991) (lf 69827243728991))))) (node (node (node (node (lf 4630585349) (lf 3195139) (lf 7453376409769309945894) (lf 4630585349)) (node (lf 11342766217) (lf 878296495940796446) (lf 11342766217) (lf 11342766217)) (node (lf 5839069255) (lf 8043699236229295472668) (lf 5839069255) (lf 5839069255)) (node (lf 16980353229) (lf 9002902895471056437256) (lf 16980353229) (lf 16980353229))) (node (node (lf 17043571204103) (lf 3326247) (lf 135256305746036) (lf 17043571204103)) (node (lf 168229171789875) (lf 981880387217866798) (lf 168229171789875) (lf 168229171789875)) (node (lf 130305886871749) (lf 8043708259921224646714) (lf 130305886871749) (lf 130305886871749)) (node (lf 16174882985) (lf 9224470992137856385036) (lf 16174882985) (lf 16174882985))) (node (node (lf 118209782210711) (lf 3424597) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 1135019269370642508) (lf 3825639449) (lf 3825639449)) (node (lf 185823505580115) (lf 10805788698) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577880243) (lf 91269531746326) (lf 16577880243) (lf 16577880243))) (node (node (lf 34636696870927) (lf 756694357259911184) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 7896026197850478526480) (lf 4228341791) (lf 4228341791)) (node (lf 8120901705) (lf 1126010968322555978) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812229816) (lf 7748524308352129875994) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 40134925950983) (lf 3244301) (lf 9003074048749571244070) (lf 40134925950983)) (node (lf 130304812884133) (lf 981891931754414110) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 6715398556030482104350) (lf 114912455614661) (lf 114912455614661)) (node (lf 778321) (lf 7231799293808627335180) (lf 778321) (lf 778321))) (node (node (lf 113261375897743) (lf 3326259) (lf 9224480020227832070194) (lf 113261375897743)) (node (lf 11363716799950966136868) (lf 1144013272338382900) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8707854107422429315212) (lf 747686057956655112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639371844329504812) (lf 6567779558648170446862) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 12416393353) (lf 3539297) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 1135023667417153620) (lf 1531963) (lf 1531963)) (node (lf 134705007206611) (lf 909818394999078950) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028069) (lf 7748434234160559046678) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1318945) (lf 734172511369134104) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 8043492068447412797464) (lf 17114325167) (lf 17114325167)) (node (lf 67626206978131) (lf 8707493781512778776584) (lf 67626206978131) (lf 67626206978131)) (node (lf 9372081034555501134042) (lf 97867541135396) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 900812294652559497) (lf 3326231) (lf 108864805060676) (lf 900812294652559497)) (node (lf 855780697969049742) (lf 927833893154439208) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7969930299079227113608) (lf 8855274911780210950174) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925349) (lf 8707610877302113878028) (lf 1925349) (lf 1925349))) (node (node (lf 114910844559501) (lf 3178821) (lf 909835983762571334) (lf 114910844559501)) (node (lf 34638307680279) (lf 918836589504331834) (lf 34638307680279) (lf 34638307680279)) (node (lf 113813078204559) (lf 10805673996) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167116) (lf 111060204470286) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10404369013426366930954) (lf 3252619) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 138001528610971) (lf 1135043456478969976) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232641470487) (lf 14093533217) (lf 52232641470487) (lf 52232641470487)) (node (lf 69827109511223) (lf 7453223280784909303834) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1315079681179164676) (lf 981874339165716504) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1564857) (lf 8043492070646436053020) (lf 1564857) (lf 1564857)) (node (lf 138003542139091) (lf 6125057697579801018376) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 9002902910864219226148) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 42333143932933) (lf 3490077) (lf 13556891722) (lf 42333143932933)) (node (lf 7583703057) (lf 963864889196724268) (lf 7583703057) (lf 7583703057)) (node (lf 59928551710789) (lf 8043618178033072422952) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676933) (lf 7453367388276404027404) (lf 15906676933) (lf 15906676933))) (node (node (lf 1237015) (lf 3342667) (lf 9003074068540780544074) (lf 1237015)) (node (lf 105015642742935) (lf 963880284506996808) (lf 105015642742935) (lf 105015642742935)) (node (lf 7583965201) (lf 891801246435426318) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323242064) (lf 9076689875064563744782) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10478164998020239958042) (lf 3441021) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4094009373) (lf 7895909104260166680592) (lf 4094009373) (lf 4094009373)) (node (lf 118211661586583) (lf 97867340300338) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371592886) (lf 129752707727386) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 95668787273890) (lf 918841536836894748) (lf 95668787273890) (lf 95668787273890)) (node (lf 1613893) (lf 6863008536317934354460) (lf 1613893) (lf 1613893)) (node (lf 6241869901) (lf 9224119709167897591816) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186097745982) (lf 107763280150566) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1006706695) (lf 3318163) (lf 9002902911963730853926) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 837759151492251678) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963883583378350274) (lf 9298113862040845713436) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087639) (lf 909801898902110216) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863667727) (lf 3522857) (lf 8707746006181656166450) (lf 43433863667727)) (node (lf 133603213615283) (lf 1144009973803499566) (lf 133603213615283) (lf 133603213615283)) (node (lf 130305886871693) (lf 9298140900131284402234) (lf 130305886871693) (lf 130305886871693)) (node (lf 131956697792680) (lf 7305586271203111387150) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 963870386419859607) (lf 3424599) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639513) (lf 963883583041880142) (lf 8120639513) (lf 8120639513)) (node (lf 981902380739748034) (lf 801730904430362660) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9224480056519836713138) (lf 747680008897871894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86440483642843358226989070) (lf 819744752043212816) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341879) (lf 7896125277042280857616) (lf 8523341879) (lf 8523341879)) (node (lf 14564384981) (lf 1126015366369067090) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 9002920919765170602010) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 40134926016521) (lf 3244303) (lf 1107976775717994534) (lf 40134926016521)) (node (lf 1062952877965025444) (lf 1135014319085289502) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399367) (lf 8855220868584682405918) (lf 14027399367) (lf 14027399367)) (node (lf 1056857) (lf 6051225687487578062860) (lf 1056857) (lf 1056857))) (node (node (lf 82209907356971112272592904) (lf 3506485) (lf 7748542345840383574084) (lf 82209907356971112272592904)) (node (lf 12148170917) (lf 918834390481076278) (lf 12148170917) (lf 12148170917)) (node (lf 43435743043599) (lf 891801246032773128) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127639757) (lf 7231871352502177021966) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 17044376608779) (lf 3285391) (lf 17044376608779) (lf 17044376608779)) (node (lf 34638576115739) (lf 1117010366271782998) (lf 34638576115739) (lf 34638576115739)) (node (lf 16443416787) (lf 1125991177113255974) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 882787997719232534) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 270353) (lf 774708756306296856) (lf 270353) (lf 270353)) (node (lf 516153) (lf 9372062965723380514840) (lf 516153) (lf 516153)) (node (lf 52232909905995) (lf 7305550239107557474312) (lf 52232909905995) (lf 52232909905995)) (node (lf 9298289549712696230074) (lf 115459727441956) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1812062219) (lf 3473689) (lf 134153572876356) (lf 1812062219)) (node (lf 855780697969049742) (lf 1080956280485314600) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1486237360156401674) (lf 8043681222930297585694) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1990891) (lf 107761535320076) (lf 1990891) (lf 1990891))) (node (node (lf 7674638256168252850316) (lf 3293509) (lf 945864780781600838) (lf 7674638256168252850316)) (node (lf 65425170161703) (lf 981886984287633466) (lf 65425170161703) (lf 65425170161703)) (node (lf 114363102445710) (lf 88520082178060) (lf 114363102445710) (lf 114363102445710)) (node (lf 9298226494919463764140) (lf 134149948997646) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120409073885339) (lf 3449251) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029082) (lf 5756068777307456864272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232641372183) (lf 1319022) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 9224110711864247484442) (lf 7986667575) (lf 7986667575))) (node (node (lf 1026915284316102818) (lf 734173611149213724) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1548465) (lf 9371657643955939688476) (lf 1548465) (lf 1548465)) (node (lf 138003542139035) (lf 738665113061720072) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527069) (lf 909817292064899108) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 81000834017446539126980612) (lf 3440927) (lf 129756465823826) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 1135001675037114412) (lf 11879702673) (lf 11879702673)) (node (lf 44535388872717) (lf 8043618180232095678508) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369543845) (lf 9224254819355742208012) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447000599) (lf 3457357) (lf 1098993765584846930) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 1135017068199903304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027448465) (lf 78073983516686) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161132188794928) (lf 9076743918260092289038) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (node (lf 12685107373) (lf 6862900443329807499280) (lf 12685107373) (lf 12685107373)) (node (lf 972895731106496662) (lf 909835981346619425) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872528070710259515448) (lf 137449289236506) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 26940786663461) (lf 954870333855924252) (lf 26940786663461) (lf 26940786663461)) (node (lf 1459212463857270853) (lf 7527109337371195686940) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369941) (lf 111059801817096) (lf 8389369941) (lf 8389369941)) (node (lf 1153061709118619838) (lf 129753513033766) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 1543626759) (lf 3482023) (lf 8707773021182350671910) (lf 1543626759)) (node (lf 33538124849165) (lf 918823944785068062) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 9298140883638609985564) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 9076861008551869251592) (lf 6376054863) (lf 6376054863))) (node (node (lf 96217938927759) (lf 3359023) (lf 891810590136778802) (lf 96217938927759)) (node (lf 1089973376620322978) (lf 918833290969448500) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 130306960629957) (lf 88521021857818) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 6125012664882062114830) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573015638421454856) (lf 3440987) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16711622839) (lf 1135020366734786638) (lf 16711622839) (lf 16711622839)) (node (lf 1744981) (lf 1098968479837356068) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 108861718052886) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87421577519247) (lf 927831143100301328) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 6862891440528599253016) (lf 12819325111) (lf 12819325111)) (node (lf 14564368585) (lf 1126034055449444385) (lf 14564368585) (lf 14564368585)) (node (lf 1702429936633724986) (lf 9224470999834437779482) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 79791760605869319544422404) (lf 3457297) (lf 108863597101106) (lf 79791760605869319544422404)) (node (lf 8707709976289488437388) (lf 878297596123529256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512009) (lf 7600878300367170224158) (lf 13490512009) (lf 13490512009)) (node (lf 106390194915959185433296928) (lf 90169349013516) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 79724190736521) (lf 3350935) (lf 9224317900536851087428) (lf 79724190736521)) (node (lf 16443154597) (lf 963870386754863158) (lf 16443154597) (lf 16443154597)) (node (lf 61029271330831) (lf 1098966828892192776) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057823917) (lf 8707610878401625505806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50029725442059) (lf 3457393) (lf 50029725442059) (lf 50029725442059)) (node (lf 11585104751533025091634) (lf 1144031966183538774) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134705007206597) (lf 17248436274) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513076) (lf 9076689879462610255894) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1319057) (lf 837759151089598488) (lf 1319057) (lf 1319057)) (node (lf 499761) (lf 6641539521041959993372) (lf 499761) (lf 499761)) (node (lf 67626341195803) (lf 6567716504954852261896) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084829) (lf 135250937036836) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 15944059559947) (lf 3244315) (lf 115462009143366) (lf 15944059559947)) (node (lf 3288719401) (lf 783720904101576748) (lf 3288719401) (lf 3288719401)) (node (lf 129207314784459) (lf 8043708244528061857822) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819))) (node (node (lf 14295474329) (lf 3457353) (lf 9224434995226674561094) (lf 14295474329)) (node (lf 135802102669491) (lf 1135009371618508858) (lf 135802102669491) (lf 135802102669491)) (node (lf 5436465225) (lf 738668412871671822) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 7453286324582622838798) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 7526956208386795044880) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215052822) (lf 16375881844) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204444672215) (lf 7748380193164053757978) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30239724216359) (lf 783715955829489692) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105529) (lf 7600833263271384809500) (lf 2105529) (lf 2105529)) (node (lf 138003407790235) (lf 91268592222216) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513899808129212) (lf 9224317882944665042980) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 112711552868493) (lf 3178789) (lf 137453047332946) (lf 112711552868493)) (node (lf 16174686381) (lf 837765199141748782) (lf 16174686381) (lf 16174686381)) (node (lf 100344827939109294114947140) (lf 9371765740242601426990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974919) (lf 8707773006888699510796) (lf 974919) (lf 974919))) (node (node (lf 47832446984199) (lf 3457359) (lf 1126034055449444462) (lf 47832446984199)) (node (lf 9076653869361651826838) (lf 927853684363739212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16174948553) (lf 10805755926) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 6125012669280108625942) (lf 16174948529) (lf 16174948529))) (node (node (lf 12684861581) (lf 3473791) (lf 12684861581) (lf 12684861581)) (node (lf 12685058205) (lf 6420241635954756255760) (lf 12685058205) (lf 12685058205)) (node (lf 1777753) (lf 108859033698337) (lf 1777753) (lf 1777753)) (node (lf 16712130805) (lf 9002812833374113513498) (lf 16712130805) (lf 16712130805))) (node (node (lf 10920724719606218145800) (lf 981891931620196380) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1459212463857246212) (lf 8043618171436002656284) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8389369885) (lf 135249057988616) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 137450094542886) (lf 1056893) (lf 1056893)))))) (node (node (node (node (node (lf 1589410) (lf 2105593) (lf 9076599816266155704358) (lf 1589410)) (node (lf 11879653543) (lf 1144003926019784732) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276964839618) (lf 8043681221830785957916) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14832804045) (lf 8707745983091911983112) (lf 14832804045) (lf 14832804045))) (node (node (lf 112161730035853) (lf 3326245) (lf 16375513198) (lf 112161730035853)) (node (lf 1466419) (lf 927837191689322542) (lf 1466419) (lf 1466419)) (node (lf 130306155323595) (lf 8043618185729653817398) (lf 130306155323595) (lf 130306155323595)) (node (lf 15369576617) (lf 9076861010750892507148) (lf 15369576617) (lf 15369576617))) (node (node (lf 100615985504407) (lf 3293523) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 1080976071694614604) (lf 3825655833) (lf 3825655833)) (node (lf 50033618231379) (lf 1125988427595989014) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 7748371183765775745046) (lf 16443662515) (lf 16443662515))) (node (node (lf 17044242358287) (lf 734172510832263184) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564735) (lf 7600842263873569800208) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 111058056986657) (lf 5973385289) (lf 5973385289)) (node (lf 16712114361) (lf 9076680874462378754074) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4765048839) (lf 3260681) (lf 9076743931454231822374) (lf 4765048839)) (node (lf 130304007577765) (lf 963859941058854942) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135164195684672269221896) (lf 6862963501421172195358) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8523603999) (lf 7305550241306580729868) (lf 8523603999) (lf 8523603999))) (node (node (lf 113260302041231) (lf 3227955) (lf 9076743938051301589042) (lf 113260302041231)) (node (lf 64324987412517) (lf 1080962877555081268) (lf 64324987412517) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 725162012505718792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722466349) (lf 693632415322816526) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12416393367) (lf 3473761) (lf 12416393367) (lf 12416393367)) (node (lf 16711622825) (lf 1080980469741125716) (lf 16711622825) (lf 16711622825)) (node (lf 12544308438262711230532) (lf 891803990382395425) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1675407238955171892) (lf 137449020801046) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 855771900802187414) (lf 1116982327450206224) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819292319) (lf 6420178589958019465240) (lf 12819292319) (lf 12819292319)) (node (lf 16711884953) (lf 76974940848136) (lf 16711884953) (lf 16711884953)) (node (lf 139105067032763) (lf 9002758795676143108132) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 109961364504713) (lf 3227927) (lf 134152364916786) (lf 109961364504713)) (node (lf 11142328850567594819598) (lf 900827139132686376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13490495625) (lf 7822257243650597011486) (lf 13490495625) (lf 13490495625)) (node (lf 1777825) (lf 91268860657676) (lf 1777825) (lf 1777825))) (node (node (lf 114910844559503) (lf 3506497) (lf 9224480030123436720196) (lf 114910844559503)) (node (lf 31339772698647) (lf 1135014320695902262) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912858300615) (lf 738678858970333196) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590573) (lf 97866064740366) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 50031738707979) (lf 3277173) (lf 50031738707979) (lf 50031738707979)) (node (lf 138001394393243) (lf 1117024659922944112) (lf 138001394393243) (lf 138001394393243)) (node (lf 1761367) (lf 17248600134) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9076897045045469675542) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 954852741401444376) (lf 29140078370853) (lf 29140078370853)) (node (lf 1056817) (lf 7600770212876601507868) (lf 1056817) (lf 1056817)) (node (lf 104576584825608357357961242) (lf 675614718278418440) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 7453376408669798318116) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 42333143965709) (lf 3391773) (lf 137452242026566) (lf 42333143965709)) (node (lf 7583703085) (lf 918828892922937388) (lf 7583703085) (lf 7583703085)) (node (lf 1679437) (lf 9298140884738121613342) (lf 1679437) (lf 1679437)) (node (lf 1876165) (lf 7453286323483111211020) (lf 1876165) (lf 1876165))) (node (node (lf 116560313417880) (lf 3244363) (lf 9224480031222948347974) (lf 116560313417880)) (node (lf 100617327796375) (lf 927851485340483656) (lf 100617327796375) (lf 100617327796375)) (node (lf 5436448785) (lf 9530515470) (lf 5436448785) (lf 5436448785)) (node (lf 7449731119) (lf 882783599672721422) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129237069837) (lf 3375485) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074925) (lf 6420169578360718196752) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 16778272890) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371822294) (lf 108861986488346) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10846928735012546469894) (lf 900809546141335580) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1630403) (lf 7600842270470639566876) (lf 1630403) (lf 1630403)) (node (lf 1126020317460381850) (lf 747672312316477448) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 69826975227999) (lf 9224471005331995918372) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 2483134469) (lf 3227907) (lf 7748524314949199642662) (lf 2483134469)) (node (lf 11342749833) (lf 783715955963707422) (lf 11342749833) (lf 11342749833)) (node (lf 5839118407) (lf 9298077833243826683932) (lf 5839118407) (lf 5839118407)) (node (lf 14832738461) (lf 9076689871766028861448) (lf 14832738461) (lf 14832738461))) (node (node (lf 25840603766799) (lf 3424553) (lf 137455329034356) (lf 25840603766799)) (node (lf 168229171806259) (lf 1080959579020197934) (lf 168229171806259) (lf 168229171806259)) (node (lf 112713566560397) (lf 8043735281518988918842) (lf 112713566560397) (lf 112713566560397)) (node (lf 16711753897) (lf 6124994650483552600078) (lf 16711753897) (lf 16711753897))) (node (node (lf 100066162573463) (lf 3539285) (lf 100066162573463) (lf 100066162573463)) (node (lf 8120639541) (lf 1144026466477916236) (lf 8120639541) (lf 8120639541)) (node (lf 185823505596499) (lf 891797397272313882) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846315731) (lf 6567788570245471715350) (lf 16846315731) (lf 16846315731))) (node (node (lf 52228882915343) (lf 774708755769425936) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 8043618164838932889616) (lf 8523341883) (lf 8523341883)) (node (lf 5973286937) (lf 115459526344786) (lf 5973286937) (lf 5973286937)) (node (lf 2056315) (lf 9076689881661633511450) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13745036271621) (lf 3293453) (lf 9076861025044543668262) (lf 13745036271621)) (node (lf 130303739076749) (lf 1080953531370700830) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 6862972508620426952734) (lf 119310502125765) (lf 119310502125765)) (node (lf 778273) (lf 7453160222693544607756) (lf 778273) (lf 778273))) (node (node (lf 1187857) (lf 3375413) (lf 7453376426261984362564) (lf 1187857)) (node (lf 12416622771) (lf 837769597188259894) (lf 12416622771) (lf 12416622771)) (node (lf 8707854109071898083468) (lf 9127075848) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441399271468) (lf 738668411596603406) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14563877001) (lf 3424615) (lf 14563877001) (lf 14563877001)) (node (lf 33539064487963) (lf 1144030864524427348) (lf 33539064487963) (lf 33539064487963)) (node (lf 14832804051) (lf 945847192018108454) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028053) (lf 9002812831175090257942) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270367) (lf 734173610880778264) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 7527046284777389129752) (lf 17114325151) (lf 17114325151)) (node (lf 51133398278171) (lf 5534662808028219293704) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034555501134010) (lf 107763145932836) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1006739467) (lf 3375385) (lf 111063828348996) (lf 1006739467)) (node (lf 104465417232550) (lf 954855490918711336) (lf 104465417232550) (lf 104465417232550)) (node (lf 1663051) (lf 9150422816960100646942) (lf 1663051) (lf 1663051)) (node (lf 1990885) (lf 9002758782482003574796) (lf 1990885) (lf 1990885))) (node (node (lf 114910844559497) (lf 3195205) (lf 9002920943954426413126) (lf 114910844559497)) (node (lf 30239992635415) (lf 927843788759089210) (lf 30239992635415) (lf 30239992635415)) (node (lf 114363102478534) (lf 801717708143345676) (lf 114363102478534) (lf 114363102478534)) (node (lf 9298240007368016167084) (lf 115458251046926) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10404369013426501148682) (lf 3375481) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 138001260109979) (lf 1144050655733727352) (lf 138001260109979) (lf 138001260109979)) (node (lf 65426781003847) (lf 14094180434) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 7748371185964799000602) (lf 8121147479) (lf 8121147479))) (node (node (lf 1315079681447600132) (lf 1116982327987077144) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1564849) (lf 8855148809891132719132) (lf 1564849) (lf 1564849)) (node (lf 121510733439131) (lf 90169080578056) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245789) (lf 9224263839749136498724) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 42334217674757) (lf 3522845) (lf 134153975529546) (lf 42334217674757)) (node (lf 91882494582086001678942224) (lf 981879287706239020) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 42336231399437) (lf 7527055302971760164908) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676901) (lf 8707745985290935238668) (lf 15906676901) (lf 15906676901))) (node (node (lf 17044108140551) (lf 3375437) (lf 9224434997425697816650) (lf 17044108140551)) (node (lf 135802505322663) (lf 981894680869027912) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027448525) (lf 945844441963970574) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132323242032) (lf 7748542316153569624078) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 85837127663781805736280076) (lf 3473789) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107757) (lf 8043483056850111528976) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164759) (lf 945863684692525124) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280234678) (lf 10335666202) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100066833784994) (lf 927831143905607708) (lf 100066833784994) (lf 100066833784994)) (node (lf 46734412161093) (lf 7896026204447548293148) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369947) (lf 97865662087176) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711701987074490430) (lf 108862791794726) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1543577607) (lf 3326211) (lf 9076689888258703278118) (lf 1543577607)) (node (lf 1417261) (lf 878304192522305566) (lf 1417261) (lf 1417261)) (node (lf 113263121064130) (lf 8043744272225569259548) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087631) (lf 9224317867551502254088) (lf 6376087631) (lf 6376087631))) (node (node (lf 81605370651179753903570950) (lf 3391789) (lf 9076680887656518287410) (lf 81605370651179753903570950)) (node (lf 837769598330101922) (lf 819754099167117364) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 130306155323589) (lf 9371927876426256826426) (lf 130306155323589) (lf 130306155323589)) (node (lf 136354744303784) (lf 7453160223793056235534) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 117659959279767) (lf 3178841) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416639157) (lf 981897979403911246) (lf 12416639157) (lf 12416639157)) (node (lf 1089988771796639938) (lf 909817295487451172) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2007157) (lf 9076545764274534137878) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 837759150552727568) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 8043708236831480463376) (lf 4228243487) (lf 4228243487)) (node (lf 14564384969) (lf 1126029660020228204) (lf 14564384969) (lf 14564384969)) (node (lf 69827243499579) (lf 8707809043382299934746) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 40134926082057) (lf 3375377) (lf 9224471006431507546150) (lf 40134926082057)) (node (lf 1062946280693858444) (lf 1144003926154002462) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455614601) (lf 6862999530218191224862) (lf 114912455614601) (lf 114912455614601)) (node (lf 729121) (lf 84671790792716) (lf 729121) (lf 729121))) (node (node (lf 82209907429036952849072140) (lf 3359031) (lf 8707773037675025088580) (lf 82209907429036952849072140)) (node (lf 16443154611) (lf 918841538581725238) (lf 16443154611) (lf 16443154611)) (node (lf 52232104534031) (lf 909815644542287880) (lf 52232104534031) (lf 52232104534031)) (node (lf 139104127639725) (lf 7305658328797149446158) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 32437673631771) (lf 3375473) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624193450035) (lf 1135024764781297750) (lf 67624193450035) (lf 67624193450035)) (node (lf 134704738771141) (lf 11945787425) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461493) (lf 9076680872263355498518) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1319071) (lf 783715955561054232) (lf 1319071) (lf 1319071)) (node (lf 516145) (lf 6198817663272125448220) (lf 516145) (lf 516145)) (node (lf 67626341195859) (lf 639585921259388936) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372076526007534436538) (lf 129753378816036) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 5033287691) (lf 3490073) (lf 135253084520516) (lf 5033287691)) (node (lf 104465350049934) (lf 1116985077504344104) (lf 104465350049934) (lf 104465350049934)) (node (lf 1486237360290619402) (lf 7600977379558972555294) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1925315) (lf 108861046964236) (lf 1925315) (lf 1925315))) (node (node (lf 7674638256168252850312) (lf 3342661) (lf 9076743949046417866822) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 981891933633462330) (lf 65424633159703) (lf 65424633159703)) (node (lf 113813011087502) (lf 1107974028415385612) (lf 113813011087502) (lf 113813011087502)) (node (lf 9298240007367613317292) (lf 135249460641806) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 120409073901723) (lf 3473785) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126004373065261210) (lf 5829855753602429288464) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426780905495) (lf 1056878) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672243) (lf 91269800181786) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1026919682362613922) (lf 878288799225069596) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1548449) (lf 6862945485923151052828) (lf 1548449) (lf 1548449)) (node (lf 138003407855819) (lf 9002749773083725561864) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131228) (lf 9224281854147646013476) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 81000834017453136196747268) (lf 3473695) (lf 14093762642) (lf 81000834017453136196747268)) (node (lf 16174686383) (lf 1144008874291871788) (lf 16174686383) (lf 16174686383)) (node (lf 59929625468997) (lf 7600977387255553949740) (lf 59929625468997) (lf 59929625468997)) (node (lf 974959) (lf 8707754992490189996044) (lf 974959) (lf 974959))) (node (node (lf 30238650327047) (lf 3490125) (lf 1108000964973805650) (lf 30238650327047)) (node (lf 9076653869361651925158) (lf 1135017070347386952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027432137) (lf 1098956383061966862) (lf 14027432137) (lf 14027432137)) (node (lf 16175177937) (lf 1062927584767868942) (lf 16175177937) (lf 16175177937))) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (node (lf 12685107357) (lf 7526983229984559317008) (lf 12685107357) (lf 12685107357)) (node (lf 1108004270019068054) (lf 909835987185123398) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643749955258445950812216) (lf 7305712378589747757082) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31338833174565) (lf 963859940924637212) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953868503918762827780) (lf 7600896313666168111132) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6241820701) (lf 129751499767816) (lf 6241820701) (lf 6241820701)) (node (lf 140754603163838) (lf 11140972582) (lf 140754603163838) (lf 140754603163838))))) (node (node (node (node (lf 2617368583) (lf 3514795) (lf 909818391576526886) (lf 2617368583)) (node (lf 59926403915789) (lf 918841536971112478) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 9371927859933582409756) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523604055) (lf 1098953083654619144) (lf 8523604055) (lf 8523604055))) (node (node (lf 113810124972175) (lf 3457327) (lf 9076689894855773044786) (lf 113810124972175)) (node (lf 1482805) (lf 927840490224205876) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 134151224172660) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250187) (lf 84671925010446) (lf 16846250187) (lf 16846250187))) (node (node (lf 10330573028833030774806) (lf 3318163) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12416622761) (lf 1144027565989544014) (lf 12416622761) (lf 12416622761)) (node (lf 48933972369477) (lf 11140382753) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 111060741341206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 105014032031895) (lf 954852740864573456) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325103) (lf 7526974227183351070744) (lf 12819325103) (lf 12819325103)) (node (lf 16711885013) (lf 1126034055919255668) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140467) (lf 91270471270436) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 92919001391241) (lf 3490065) (lf 111062620389426) (lf 92919001391241)) (node (lf 1433647) (lf 810740302842593320) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 8043600158137004769310) (lf 14027399365) (lf 14027399365)) (node (lf 1810649) (lf 7231862344203410636812) (lf 1810649) (lf 1810649))) (node (node (lf 97316511015053) (lf 3375425) (lf 9003074065242245660740) (lf 97316511015053)) (node (lf 9002857885867424759972) (lf 981884785264377910) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364644900102929465414) (lf 1107974028146950152) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091597) (lf 747675610851360782) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 1080983768276009050) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832804037) (lf 13153894433) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040563618382004) (lf 7748542320551616135190) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1351843) (lf 878304192119652376) (lf 1351843) (lf 1351843)) (node (lf 499745) (lf 6715326497336932417564) (lf 499745) (lf 499745)) (node (lf 67626072694859) (lf 7305586267904576503816) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366109) (lf 137449960325156) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 24740957888523) (lf 3277083) (lf 129755660517446) (lf 24740957888523)) (node (lf 3288719377) (lf 810742501865848876) (lf 3288719377) (lf 3288719377)) (node (lf 981897982156300482) (lf 8043735266125826129950) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1597603) (lf 9396142092) (lf 1597603) (lf 1597603))) (node (node (lf 14295670937) (lf 3490121) (lf 1098987168515080262) (lf 14295670937)) (node (lf 101717107859607) (lf 1135014320964337722) (lf 101717107859607) (lf 101717107859607)) (node (lf 7583965263) (lf 747686058359308302) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 801718806379905038) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119859250954395) (lf 3219847) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094124085) (lf 7600743184681767469072) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748167) (lf 16509747233) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672183) (lf 9076545766473557393434) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3154452519) (lf 810737553593761820) (lf 3154452519) (lf 3154452519)) (node (lf 1450145) (lf 8043555121041219354652) (lf 1450145) (lf 1450145)) (node (lf 1126020867820241098) (lf 6567788562548890320904) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872510601273245884) (lf 9224434976534976888868) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 112711552966797) (lf 3195173) (lf 15838593132) (lf 112711552966797)) (node (lf 11879653521) (lf 900815593925050414) (lf 11879653521) (lf 11879653521)) (node (lf 100344237589254090412032012) (lf 8043708253324154880046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974887) (lf 9002920912068589207564) (lf 974887) (lf 974887))) (node (node (lf 10256632915856673923078) (lf 3162451) (lf 1126035154961088622) (lf 10256632915856673923078)) (node (lf 9076653868811560468630) (lf 954875282128011340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027399313) (lf 10067386390) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 84672461881366) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14832345229) (lf 3506559) (lf 14832345229) (lf 14832345229)) (node (lf 16980091061) (lf 7600833256674315042832) (lf 16980091061) (lf 16980091061)) (node (lf 5973401685) (lf 108862456578118) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 9076599809669085937690) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10920724719606218129416) (lf 1080953531236483100) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 117111747322053) (lf 8855274910680699322396) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 137448081276936) (lf 14832853205) (lf 14832853205)) (node (lf 1056889) (lf 7231925408891845099558) (lf 1056889) (lf 1056889)))))))
set_option maxRecDepth 524288 in
private def p45320 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c60cc887112ee20dc43280b7077a05ba935c4f70c02192a379c8010de549a60dd81090355499e27f80d4a4cb1ce430487daa4c7201419187310f1949861b887c8a4bf47fc42751eb8cce47aa8d1c59723454976344868b0091120e1f784e30905496e0d784db012a481e31e92070335109e2c383ef084d49660d88363027e05b292bc58501e6047a0b8c1b500ce17ec0b8525583620db40328170a4a71ff42fa871f0f95494638283eb0a6a1462901c3150b2218f4901811e880b1004202866d0955493e18981fea49b123c04148419082492e46588e0a493250441fc92b107d491e13684ed016d491638092438cca1982920c5fd2416325c3e5523f8ada044291ec3e70866100a91dc233247306fc003481f83660c542c8881f023d48ce2fe83710f9605b464bc97110db24ac4364c1f8e021982602c7070cc12f5664b8c1f180a05145ea4c97a466314c09c8c96a46f0f9c330487b87fe12ba410c82110f548d689986f4a46704fc09b8c68a4630cec88e522f8866011a916c153014d48ae0d8922c9037206c915522d8246219c0b6522b921a149242bc3710bfa1f1c8ed8776903f215c40f89590ef548a633a8404a44f0dc4912c5fd244706c40b85221836617f49054891927e22428fec1b323f9487e1e481211186214e4aa8852a43b230c1e4521b8366048c05d921990a6255441d48b792ee22da90bc1b10272186c8afd15f02dd485618a87770246484e4ac92119256215a907c2610de948360858130a4170dc40b851df8e36477a904c63d016e20744935207a3fe2482902c63d2407214c4aa8924907b1474072481d903a20f2900c93723ff25dc43851d3a3a624328fec12310ce05c28f8c20123e147ee28591f9a2360a2a459c8b3055547de32c8006a3eb049408951e587ca47928f9c6550e7547c60df867303ad47be070873aa3cb150c8f251eda3aa0fe28f5c447080547a61fe91d5a3aa07328f3c821108124f6070808691bb0fe48ea81ca90cf219c4b588508daf207449e46d38dae1934369474592ae24fc46e473f8e8a193c39f493b91b6255449d4895904222528f2c671080d478e00683f8a3c309b427686f4a3bf0dac3e551dd86e217f43bd87cb23b725444b4c96b12d1476638c85890bea1dec8ebc525121625428eac88511ab247c46a48b39166474e4aa896ca3a3208442c51cf83a21a4a8e6d13712a1472e0e18711069e0a728e4c05708a5471e2878905800a241449a8810a38b0d3c0ac482392ba208a8e1c56d083547062df850ca37f200c32551bd8be218548db51bb84f2074410a4be1a3760d941b08be0a3772f6c1b78c02a373160c3ff830907221d448d651a589ee46928dbd15f02e1254e31e89531249462631e91890a4d46d63fd85eb0f2e46c631e91b10fd546ce31e913b2363460c49051af8372181432551ab874a46aa8d6c3c91186254e40d89530ef146ae13981e904a925d64ba897712cd46a60dc8377073a0f8a8ccd1990bc1469e33481d6974f024c0488ba6a34b0ffc22651a389e2192a8d0c3ff0c0e129a8cfc5ff0c02101a8cecbab011e2ec2460c8c10791466e303864aa333145428b870f0bc9465e1f28404a30b46141e45195837e070410a5193a30621928c8c7090ecd2ed63fd87ff1769463e410892ca23307a417a4845a23221128c6c81b12a5457e31e886712d6248a0b4d15f02d1225e4b58896a31706e4307807f03054626491890b92d6242a494c81f125218f24d8c9af1362001a47bc92b11ed461e1e4913b230b22fc8c1c97712e946062ce80e8a2ff257c42241a5836e06928bec21503e307040f8517b9fba17047eb48b192d622c28bcc50d22ef053c481885d929a21728bac33b207545ce3338404a2e31a6c36a434b86960b94388829ca2df09e41bd81d1046545b64aa88b2a2d71c24330516983a2459e1bd82bea2cb0c7c07151638d36198c330516186f609e41f1515f90da0f2440f88c6a2bb18343ef4d3d9a7a34e41f14d259a4234941f1515b837e45028acc39d06a1116e22d8660a2af0f9c003514f81c6453c07551558cb6001a8a9c50f225b44b44225151864a453e2d08130a29b0ad4071514b8cda19828a4c7110cc104c60dd8130a28f070c003514588aa450e4738902a2730dc489c514187d2001a41ac94d106944fe1f3856b0a3544f61f28006882b0f9c20a47ef8ff6188c3f7513b8ff61fba89cc7fd0bfa0f240b888c1226f25ac433513590021bcc899c3c9127a24fc46246ab8ffa20043555131920625864a68960a25f19cc330510f8e1a1982488c9771221252649b88fb92ee23ea20dc3e70835241e2868815920e1c9c40a894892632574498488d8cd20af40ec4849926a212242dd10f08ad203e4078004906704942bc4813800a205440948199032223204dc187029e026c42d895f106544b64af890091cf253447348cd919a2574451512b8026073a443c819110d44a61f4848f080d449e88388fea207001488181cea24b0a34891d11b0a19448648f8906a23f24d4482511d8a1e0a3c88dc907123e22aa88cc95f1149445e168828ea22b228c43ec95d10f9444e153828c9057257441548a9926a22a2888c455221f0014473894d101d443688483f891d7247c475510b88da1152884c8e3220f2574466510587fe1292881c87d12ba202a444c95f11114406274826b0de5) (q (ReplayFast.packedGroup 6 0x111c8b452f38ada470c20c84f125e54bde0068017101d4bd623683fca5e7106496b843925b1499640792cf11ce4992466c8cd05194bc614788a910214bbe3d783a90ff14bb62f583fca5d70dfc3ef52e9863a1e32972d2e501054b9e21a841688670b4c14742ff8866106217dc2ff079a0bea972c381046914c629891968a5b1c3c21a843925b21464296864aa5c710c4201529fa53e0ff2970c52f0a3149969328452a5bf0b446de52dd8cfe404a96dc6950d220c9c3c652d98b9a192a96bc70f0a354b5605f8080a5a7441c1fc52d18a16240c47f88e7220e114c93283f4a59f4a7c1fc52cd84160b7c0f752cb853e0a2a964c1c1000d4b1e27c86fea58b13cc37f52c388ae4b068a1850ca57f081c0f652bd870a1ed20bdc15b037205ec32552438e06490a95dc8a9051949be2e0926ea5430b4c95052b9920a142a95bc51d0a1920c616b8023020901d61fc80751062235a95ac42d082d1ece21884168f631ecc32a87b0a50b07e494250138cfa19dc80952b38a8e4ab2958d17f02094abe43c83c8917746344bd42d590f222ea164c2d505922322956c4310831466e3339169080616548cd52ab8b321e32954c5ab0a1d4a9e45c88c0a54b0cb40ac52a387ca199c3305109a212114a6f0c01300163782950c2a705154a7e8838004a53b0bdc18d8110a53702f40245299824a012a94bc1031092204294ac81311560a2a948c34725214a4e27d80d6a5230d341f1528f8b4e03a2946c79f0cc125464a889690f8d4a2e14592898e4a2484451449f893e101a8f1c46d23c54a1e0588074a50b002c0e5528388ae151c93ac4b1083549ce2e08417083212c42a3926f88ae450c8db526d802e204a932c41d24c312c420b525b8e061f3c3da5257802a02c4004880f105a01d2925c28b222b44540e7524185ce07c2919c00f0395485e291850aa42b0e5c92d520f824a0392905c92912fd480e1f39238a3bf1c441a7829aa3bb142c89383fca25f06fc381912ea3b305cc0af51bd8516211408151b78b82143a8dac6d7122d467602080d690e306c443851618b1e492a89cc1b1236d05a60d88168a23306c48de4ba7871e46d25c5c4eb24e525de3748b8a880b0f9420248578ffa215a4b5c1b32405257e0d8924092bb1ff48ee49558ffe48524a6c5f1242d251e0d89232928b1ff48ec493f974e467249ac1b1227124ce2c59274903f1ffc40f442789c6109a497c1b324ad120e2f98482925b1ff4930492b8ffe477a493c801241d247e0d8920a91bf0c7c8b048cb863244623bdc7ff0ef51de63ff87788eeb1ffc3ba47738ffe1dca0b7c1b102dd05b60d8816c82d706c40b547eb8ff61faa3f6c7fb0fd91fa63fd87e8816706d405940b5836a02d23bbc7ff0eed1f163fe87c4817706d405d40b7836a02da377c8010ddd1bb640086ec8deb200437a41238366048a08ec1b30239047e0d9811e823706cc08d4121836604823e3c7fd0f8d1f2e3fe87ca8f871ff43e147c98ffa1f22378c8010de1226e465889a90df232c43748bd9256237a43cc92b10f109be45e826e902f22f440b48ad917a22b2431c8bd10c5213645e884c906322f44184829917a20a2430c91f10c1212e48f884a905f247c41748fd927e23f247ac93f11e9227e49f889e913324fc44c468392aa1a0a48ac955122924364aa890c91b7255446d491b92d6246a478c96b11e122e64b588b8923325dc48c4925926a251a42fc93510bd248e4a68932905b2534416482592be20922c9c95d0b2524864ae89448d0724bc341463d925a18f248bc9270c79231e492863c918b248c31e48a1924218f22c9c9170b250f2646383c8901723141e4426f914209ba002c80b0009205e40b8004901b20340024197835e065a0ccc1af033106560d78194817306d405c419b835e066a402c80524c9499e402926ca4b306f493351a7837e469a929c36b24a5491e0da9246a3c317c492c51bb900247828cfc3e5233d46962ce91a4a3430c7c8dd517389ee46821a5c1c1069545a61f29172a2bb20148ae5101863e45a206cc1bd01b1034e0de80d281a306f406840d7837a035a201c3e5080503560de80d4830706e40c1446187d211820d5c1b70355069e0db81a68dff202437f440187ca1002203c3e5080d145e1f585168a2b0fac28a48039002440220cc3e70831105e1f384168a330fac28c451b87d6146a232c3e908c907b60e081ec88bf0fa422f446387d2118a3efc8050fbd0a760e1829c83df07040f741eb838207aa3fcc8030ff11e36403878c83ab06fc0ea41d7837e075a0ecc1bf03b10a660e18298852f070c14b429b83860a6a0d4c1b703511fde40187f68feb200c3fa47f390061fca3eec8050fb91f6e40287da8fb320143ec47d7900a1f5a8f5c1bd24dd463e1f291eaa3170e048c548c383fa0f24461888f92aa223a464c3c90c7a463c46448bf917e0f22940c3c91196232293fc19d014d49f60ce816084af090c7f7425184a20f3c12b489d92ee2272408c811000949ee15381c892c724d44b152798f3a44c42875277833a045a61ac19d01592e2e36e8b8b012230d263ccc750f2631e25c2cb85172602545bb4b89a4ee2dec04a8b88a4ef02440498c32a4eb06c41888122a497048c2148859a4962162939c03304ca019490d47298e521cd43305271825a03a2937c5010506035a936c3850fb9) (ReplayFast.packedGroup 6 0x6e40415115a22a0a32a3ec67b19e551ee0de81b7014e029432483df07a2133c1279479036e06e41eb83d11a9e3554615867702b20d4c3fb940f9ac21c4c174940ea47f06dc0dd923ea8f3352c02c8d0ca8ef1df439e5475859e34a2a39cccd28e3014c6a5546f9a8a1084658546d9af651ae33c8d8ea8d305b40cb91ff10c9519e0f98696a8cb214c90e486787660ed44339222a8c7189c1cd8198a8c31fb433b87eaa8bf0dc43e3545d82de201c05b545ba31a20ea656ccad0cfe32faa2cc7070531515e10490990099508e27a9422a8ab0c7c18b81eea8a708bc0ec53a98bfe4ea2a28c5c30a1d340621e841696c72de40788b62847734b416b8d00846f08dc1ea823aa7ff008425a93ff101d01d62378074a89f012c0228597289b13fc1f1544b84da13b4379544987ce0fa4a23c4f3099d486618a85910242486405c54458b2e15caa21c08f072e066aa20c4e70be6231aa1fc46908d6231aa1ec3150eed0ace2e1850c845b07c40f78299053a0e7c139831f05660d6a115c59d0b2a1062113c22d044e0d6a112c22504560d6aa1dc50b224f449c1fd5439875250de3b287f8900b0dfc4025435899a1182a19c69f22d550c617681f0a85f1544285542d89fe1a52a15c2010cd24bf40eb937107bb07bc1d2831707b9426618d81ee8fb31f643ef86030ff21eda76dcedb285612e425d9098a857428c25a909ca8530ebc0d454278c061f72a12c3a90fed3b7638d8f2e9db73b7c76d84b31db9508e13a80a101a9508629193f4a83f0eb43fc541d8f621edc38187dea8370ea43fa5419882e501c20d52c38b7e4b0aa0bd35f0f8d505641288cf07f5504e43188ec895b080425654118c0e0f8a256c1d506f6075a254c4ad0c8212a2a07c56b0edd5036192810ea817175c96b5409841a07b2a03c597235d501625c8456a807115ca00d1430a1d4ffe47391c8a7fb0e9c08681aaa7f709e41ba835aa7f3080c34b53f7837a06ec9fb539b836e06ec9cd53f7840201128a6c1b9037645329fac3fd27e7449c28653f187b60f5c1ef83d11a794fbe1a98158a7db06f40dd8044a7d71c4c28b53e98b2a0f8a9f3c7ab05394f962eb8462a7c71c4414d53e18e220a629efd2e90eb6458a9eec76125d14f6e2ca85110aed4cbe31886350c6e1e4c1c7932ea7b315bc3858516a7af0e2418188c0a7ab225c11053d38bfa01c435493d182de325c3e453cf861e1c6c3bb416b80ce05aa9e6c3a90eca1fd29a7c48d269d4f2e14180d8a793165c2d28112a78f1a1c33053c5a4861f7a9e1c17d01c5219e433811ea783110c34b53bf8ca61a4a9dec4a108054eee30086070a314c7e043808304f6035a979c20b05c207ba794cf2d0a463ca21eec3dd263d14b61ee852ca5b30f74979519b87ba466a0bdc3dd02f54a461ee92d8a4d70f7494851af87ba49aa8d1c3dd234546a61ee91ae91bf0f7446f464b87ba46a21f1c3dd0c950d6e1ee83e286b30d641e5835aa77327cc592813f15a14ede9cf8c66a76b04e460151cfa39e08d28eac01323aa0fea9d9c20103dd46c6313839b23614ec61cd87eca75f148c8ee4ba1979603c45d053ada3061fb29d5cc0d18b204dc6454c2b8bb6056a613cbb9185604fc61353a98a2217829d3c6590cba1eb40ab87aea6b302f40234d478f8e25c44abc86d02d920260b79247100f207443543e1862a16443bc86f30dae255a1eecd470ca220244038691087a0f841ee8693232a4d629d2c1c326454e8e167828aa74315c417b539f992a04dc60e539d8ada146a9cdc2e7021d21064208428a73321f40e653978b8214329cac05908ad4e4e00983f8a723148c1fd538f91520a2a9c6c173010d4e2e43e81cea463170c918538982e603aa9c3c7e324f1026e02a801d01354e166248c3b01ea2ea2629c79118a54e0e2478460a70300cc90d46518ca61944003537f846a0202939c05924e54df60e08660a6f71d1c3f5515f86e2019c8af537983620db4038915ea6ef065c410863ca6eb004c1fe5373903a21da9b8c20103a9237600988dca6df449c285536d83d2093a9b5c5110bbd4da63358660a6cf004c8f45365854e47e29b1ca950dba2a3a9b0c1bf0cde19829afc96911894d768dd9249248d4d6e22c85dea50f013c9435257809e495a9acd1571a8d448e891828a9ab304340d34d479ab219e46a353578dae25f29aac20103d94d4e34d912ea6a31a7424a8460a69f1a74230534d84da13b49a5c9410de94d260c1837d01d14d1e305837703054d162ff85e4a6870e0411c534184ee1bfa99fc25104a609cc0f7533d875606a299dc70f0bb6146299cc41d0d294cde1d2933586360bda999c27501b14cc61b2932f8f8e25a4460532d85824b2a995c2c103dd4c16334820f087a4c140ea841704fa4b12994c3a106a14c9e2ed92d69d270b5c749532586e60d42991c3eb000d4c862ed87b6a63f0dec13883e2a63b13144a486f2a6371c0c98cc7390f694b462b9811088a711c42368e4887eb0fd446888e708a612c4968841aa62f09f437f5315841e075a989d18d0ef54c4609280e8a61f1f042f788c89063154c418530d89e6105a94dc20f087a4a6a8c2d1850fd94c2e4738454a6130a0c05453078a3a16ac28643f587ea107420c92d18a8e4b42982c669041e10f434a53038a164c0620e92ff8a8e106297ec20303d94bee27784d2a5f3))) (q (ReplayFast.packedGroup 6 0x6b40dc813b184600c41348311183a2f54a708c63100213b48e78389187e30cc632921b062209a401881b703720f5c1ef805b00ca309c091823d10aa0714448924ea39f0c448e74c1d975a0c440de81b7026e2dec1b181ad0ff60e3c8e7413b836e1efc09b81bd16f62eb463c81ad03720f5c3218c1d02760ed41838315061a30fc6328c390d16318c2768c3317aa1f9c3a3876118c2187c3f5897f1252531c6d0c7310fbd1f9e0db81b9026e30cc5ea81bd16f613b41b18647035a498c97494c718ce1ec438b8da10f8e25bc4b886d712521f9ca254c3387a21d7c3fc413b8f7e04dc0db813b07160e246198c3f03d307a4487c3df07a2093a343d4d70fbd04ee3df8137037a06dc5bd864907be04ec136868682771efc09b8c1d037a06dc5bd8363175a06b490e885329c6315409d868f18c90fde3e38c6682771efc09b81b707ee30e45d681bd16f606b460e8363243a214c1e494e318aa1a34631886d2502243c4b9813b07ae190ca7387df0e2e1ce462f85f729d10fde0d687bf026e30741b1921d10a62eb41fb8122a9d3048c0b88527005600bc96754e78f7e0d8c09b8c79036e06e41eb83df298e319c49687c70e361a9461c8c2729cb074411a54e38066048a60ec1b710021ffc631868b18c90fde0db87bf026e19241ef83f710021a1e37f8c6287ef1efc0db8137175a06f45bd802b027600bc40b88d70066315414f8a2b145a0d8c63c8647035a06e43248643079221b40b893ab183a317c1fb83ff1ae61294343869f0cc2490c3878544983b06e40dd851d01cd306e2a8850e8f7f06e41eb864303761efc60e87df1836537e398872f01cd473e018826928ca048a60dc1b90f7e30745d68c1b062a16448e754db8e921faa8e7c1b918361ffc32183d70fbe1c5c0db8bcd071a06f45b781ad0c920f7c332877b0dfe256c60c826d25020d841af8bdf239e2faaa6bc3d10f4249143fc47bf836e06e45e6838d037a2dbc5d6864906ca535c60d83150b221efca6d87b90f62164418a87fd035a0f44940895b0ef21d1c3fc47bf837206dc63c83d11b2e537c3fa8bd5036e06e45e686270ffa06f45b781ad29c2306413684ed250223244ad87bf0ef5538632483df0dfd537e3fe81b9037a2dbc0d686490e8e1de44ad928129b709941368bdf262e3062a6bc7b9175a535c3d894daa9bb1ccc60954db98f206e40de8b6f29b233040198031180e1a3c5ec54d9837a06eca6c868f008953660de81bb008d535e1e887f9036e06e45e68bad03761d7c3ae8bf1022a53560788cfc98f30f443c787f718f1534e46394d1922a156aa67c1bd036e2dd41368c4ca99b06dc0dc8c4f027230029dac1b703724ed25cec1b7037206ec5ce81391751532e60d813718c9531e09b85fd18cd2eb60db81b903762eb409b8ba292a71ffc18a859112a531e632183d70f1e1f740de81b7037219245ea94c529862e3ca6394cb04ca09b463c93171921532e0dc8bfd0c860f5c3c787dd192a17f41b881b71896189c1cd81bb176606f45c787fb035a532c940898122765334648874919261a2464484eb0b1e2322a66c1ad2502250c0de944b171d532e0db8c4b0c4e06ec5d981bd171e1fec0d68311062a31b4649868b192213b434786f3191225042c78928a98f06dc0dc94c717a9532640e880aa98f190c1eb878f0fba5314a61864907be1bfc36c8c90a55f03c418392af033553160db81b90f2e1e4c9db54c3836e06e43c893b5a76a3142a60c22b07c552fe300925a85370d0c14d54bd836606bc2a88100a977054ca5cc605030552de2c0861d0c7952d602580d68a7b015440b45378a6e14f41f1526f80b249baa59c41909e2106aa58c001030e03fa9b4c70126d152be1c18271046552b6384869b0f6d45dea2885c322ed52ae23184ef08c952a634d87030f9a1ed2a53c0150972216aa52c8ed08ad520614f947b8a3a03aaa10c23714cd4fc62179196a45313bc38793bb0e1e4b5c9f485188a5314a48b4513187ca48a21a0c50d22621e6a16ac38d06820b540cc53518c8651ec28293510bc2177ca10947327e20f5c1ef81b9037a020404184a1046a06dc32480a7014a133c33a864907be0f4437f824f0862080c34a53f1837a06e404081b9036e0564a51822f042e0cb41a793f1037206eca408d12a947192432184a528fd50869a89482a467087c9194cd58cf233529a8d351274319e46aa5351a6a25274a498d44a6a34d4422c947ea70f154c9c3537f87b606dc1e881bb021e4e840885351a6a206f40dc845d292a020ca4e5351a84252940df81bd03720f5c1ef935126fd50861f494210cca490c33087070c8651ec28294a298b7154c88e4bab836e06ec5d580f518b55086a1094a5837a06dc053949da93a3332699cd331b0619fc6944d338d0219f4699542188c2119ca3d81bd037216ac9268d4128423572a51d49f0bc5528615f80e6a843000ca10549f837206dc1eb83d127dd52760278ce4a9371544167911ca9331074a3354978c92190c95186610cc612baa4ac1bd036e029aa49c1bd036e524626680a6a91f1074023548da912522e34086791a6152266bf94878cf634a2a42c1f911b951eea428ce528f6353c2ec8d0d00a233340de81b9036e020c22c80a6a90b51ec02a8d0d0bb2353aa3dd47b2907352c02b8ce4a903520414f80e2a903000c88a547f837a) (q (ReplayFast.packedGroup 6 0x6e409d81e9028a06f40db813f16ca53845e784ed04da20040dd8b9918f206b438b85b917a617bc1b287c712e224a42c585850b222f245e58bd10e66539c5de8bd5061a4cba2dcc71703fe06e409d81e9028a06f40db813f16ca53845e784ed100206ec5cc81ad0b721cc439c8bd117920c542c885eb2626231a2dcc64307ae1f740ff81b9027607a40a281bd036e04fc5b294e1179e09b440081bb173231e40d6864907be0f445de835f061a16e45ea941d071e1a7c1e49281107e26043f686df1776094c045924700b612ac11c8bc500d2309a2dcc1b9036e190c1eb87dd0e0606f45b284ed13ae06ec5cc89d5035a0f443fc87a10e8e1984394872d17922f442f5895283ff04ec0f48145037206dc09f89d7037627541eb864307a2185430c85bb0b72185c5e58bd5178e1fe43fb87630f7e1a7c33087b50fbe1cd439b80e683d306f40db864907be07a45ba81ff09da1bfc62641ff8c920f7c37f813b173a07fca668591035a06dc0dc81e9178217c434387c117aa18644948941037a2dd462686d928951f0609d8b9d03fe53340db81b903d22f042f881ad07a21f043fc874712a521ee8e881228f8304ec0ff94cd036e06e40f48bc10be22e7430a85bb0b72185c6248c450b2206dc50a8a1707ae190c1e887f90fee1d1c3b187bf0d3e1ed433087df0e2e1cd4a1e91d7188d1efe32484cf0ad636120ffc687036e07a409d81b90f7e1f040ff86150c323124a738bd48d0f06dc0f48a15142e31e40dc83d70c861fec3fe8ca117aa1a1c62847c1836e07a40dc813b173a162c2c2858f188e312462094e717aa1f0434494cf036e31343df81bd16ea0f7c1e8868f184200c418880bb107620fc447894103fa1bcc0ed86df049e30ba3e0c1b7037a2dd40dc8bc10c92190c02d806710f6310a3dfc1b7037a2dd411ec4ed09d631343448c4083ff04ec0db81b903d22f042f881bd16ea2e740d68929118a18f44b88893226e242c8e881ff189a1a2c3448c2118820c44a7141ff827606dc0dc81e9178204f42f881bd16ea2e7463c83d70c92190c375826d0f7e1c5c3ef93b5125a1a8c3528c43184e07fc623823d186e0c3491094e300b621ec620423d836e06e45e08371047a016c912423d87ae192432183df047a12bc33481d107fe1a520ffc1b7037a2dd40dc8bc107ae0f7c38f891f186e016c11e81c503a23084018831103fd1efe0db81bd16ea06e45e083d70c86517c62887df0e5e1cc46238c37061a0da4a7194e883d304ec0dc83d70c8606ec0f487df0f7e537ca6647bf837204ec09c94e10c3606dc3df8bd50ff6190c1eb81e90fbe1c5c3ee941d0d3e2e7418a85910c9a1dc40de81b916d22ffc27681ad0c92190c348877b12b224a42f685eb17ea44145fc41e9837a06e409d813916d253845ff84ed04da06dc3df8bd50ff607a430d8b9d18f206b49da87b10bde365c5fd94cd062a164446489290f8225643bd4bfb837a06e45b494d9198200cc0188bf30d1e2f5a3dfc1b9027604e432483df0f7e1bfc5ff47bf83d204ec09c81b907a21fe43fb874717f6533468185ef18061e843df4d0382762e740de81b902722da4276861b035a254a5fdc3d10ff206f40dc813916d213b413688010c362e740db81ad07ae190c0dd8c3329ce2fb408a8bfb01e20c1c68185850efa1f7c682930f27691efe0dc89e513c60f5c32185ef0bd6300c5fc87290fbd07a60de81b9027604e45b48b9d036e0edc1cd818d03120e5c1c98bd517c62fb4a708c3317fe53342769219006207a45eb413b827619241ef87bf0dfe32429cfc627276124ce4a8877a8f7f06ec09d8bb30f7e324c2c88315126606e45fe81bd171e06dc62581ad07ae190c1ef826d09da31949cf87dd0fbe4f140c8836906da05946418c75243600c4a728c6ca78b2b5456b81b7189606e41cd94d717a906460c884ed04da23241e48167107e48449238187023d0646136819098cb09b42c8831506e231940c8c191031636861e49211023d31961b885fd09da09b42c88315119206244b547bf926604ec0dd8bb303722ff40de8b8f036e312c63c864707b606b41eb86431b421efc1888307061a31b46438c830d1630cc6488bd509da189c63287df0f1a1a3c9cf8747191217f42c791b098cb06ec5d981b917fa06dc62581ad0e2e1ccc3988c8f273e17dc2c59416926704ec56a8ad7036e312c63c81b907ae190c3fd87fd19422f549cf87a127891efe09d94f11b421efc0dd8bb303722ff40de8b8f036e312c63c81ad07ae190c1ef83c91182487441f921129da25a44478c8929de31b40188933191e31943ef939f0d1217f449681ff1922071427686a5017631d402d823ca9df04eca788da10f7e53baa78c1b7189606e41cd839317aa30cc6434da1837204ec5fe81b718960f5c321836906e2320c6d0939ea9df06ec5d981bd171e06b41e494ed0d1e3222a76d2110b1e538a632c7170e5e4e7c2fe87c68f7f06f45c7826904da31b43458c90827731e40de81b7035a06e45d687bf026e0d8c5bd813b0c5618d4318858b0b0a163c2c88c5f18c231546328c1d29ce2f541fb94eb250209a41368c230d1a318aa75c1b706221a3c61143f78c8e0f6c0db898112e61fac3a3878d0e2e1cbc1fb54e787a2493e3ae87f8983b06dc0dc8389071e30fc448cc3317a904ee0db87bf026e06f45bd8363175a) (ReplayFast.packedGroup 6 0x2e2c1cd8bd5188f1fdc3fc870922c52e2e0dd8bb30e5630bc2c881c902ca04d40de8b8f027606b44aec7ff0d4225743bd8c9512b61b04940826518e91cae0e48165026a06f45c781bb176607a409d86a1035a53c43958c9f18d23244345868918da01340188cbc8e5707a4a7881c902ca04d40de8b8f03762ecc0db8c4b02761a840d681b929521cb45ea87fb0e5632441368191250218c42c58973191e1f2c3978c948e5706dc0dc81e9027652a43968c4717a907260b28135037a2e3c0dd8bb3036e312c0f4813b0d4206b40dc83c3060e0c541868bed185e320c6198bd50c4e072439887331876323c2fe858b0f96257c4b8806500ce24a463a93ab09da1b0c64841c983762ecc18a8c2f060e2fb41888c6d07822b5456b813b0c8e0f5c321868b27be32443ed872b187505960dd8bb315aa2b5c09d864707ae190c38b81c9192a1f6c0b28307062a2fb49ef8c2e90cf1c3c3304165837a2e3c0b28c7504ca04d40dd8bb303d206b443386350c62164492a8c2f10da53c41e4486782760f5c3218717039232543ed869b037a2e3c0b28c7500ca09940dd8bb315aa2b5c0f48647036e06e45c58c8910ce18cc2fd85f724364eac647803107fe31b42a2870f278d219e0de8b8f03762ecc0b28c75171632240328265026a06dc62581e9035a49548fe886910da00c44298c6d023e1a3c0c48c2f0ffe0f220e4c1bd171e059463a806504ca06ec5d981b7189607a42fe81c9185e164418a89350312219a0e4c1bd171e059463a82650e5632443fe813503762ecc0f481ad29e21a2c3448c6d19120c44a7683c882cb04d40de8b8f03762ecc0db8c4b03d204ec0e48c3b0ffa17f40b283c104d209b46368c910d161b0c6178c8b0b22139c0339223227221a40c5894390a6047a0b2c1c9187617f40de8b8f036e312c09d86a10c921cac64886c31916139c0338943103a23d405b8481011602440b24943837a2e3c09d81c918761cac64886c3191604d443581708e5717f43fe8135037a2e3c0dd8bb3036e312c0f4813b0d4206b40dc8c6509da30bca7891bb1282250c36b883f250231241838c6d17da1a3c6198c8917aa163c3138916839304d40de8b8f02761b043658c911916019c2fd81c910d6488a0e4c1bd171e13b4136813b0d42192440e88f50dae491c24086f1011612e40b2c44f09a6323209ac1e9036e312c09a81bd171e06ec5d98ad515ae04ec1eb8643077a0db40b2836906e231d46418c950d821adc648872b006200cc0e48c6d19121c5c88087db0e224f1a395c1bd171e13b409d86a1017620fc9a541c998ea04ec35b8c83037a2e3c0dd8bb315aa2b5c0188033005e00ac6368c891026074444281c9278e1cac68e4c798f96139c9af4c6984da13b491a4c63837206f45b78bfd03d204ec132826d17be1b045c84c538bde1f0a628c6bf2985311627691b5237530660f48c19027652a438b86a1036e06e40dd872d17aa537c0db81b917820e6c30d81bd16d22e740dd93b5298617bc3e1896712de460c36b87eb0e8e46ec5ff868b0d1231145eb4c19827652a438b81e90d4206f40db81b9037604fc0a28b6517321cb45ea87970c320e3c4588bd306ca1f144b3896f23061b5c3f5874723762f3c3458689188a2eda458c1bb0372537a155c1b7037207a409d94a90e5a2f545e6838d175a1c5c0d68333298a0cec3988beb061a230445882aa972306dc0dc8c19026e318a3f1c1b7037207a41e887f517aa2eb40de81bb0d161a240268c510fc600c401b8b9098a306dc0dc8bd9026e308a623c77d188d31260188311017605949404c47837a2e3c0dd8bb30d161a246368c45809a00c43f1ccc1197e1f8c65d4c2f83d230bc6494c3b83d206dc0dc93b6986f0e3c3f54c2f836e06e4a654bed83d206dc0dc8c87187604e45f64815854e20542854c03836e06ec0884bfb82761a6c3da87b703821b1634d86c525192e5e0de81b718ba2e5c0478c7e97931c2c89f4bbf84da1bc24a9cc9702dd247e0e183eb0cc122360df888c911f192432183e907ca1292403c1bd0376083c02247c1900e02ea3dfc1bd0376111c0234763841e075239ad13702d91cb61e887f68e5319943be86908db319943be86928b77500422a45b9862a16448d6445b8fee07fe0ff87950f2631a20ffcc53189507a60db81b902ba343209dc1b70372057468681ff037204ec0f48145037a06dc09f8b6529c22f3c276826d1002275c0dd8b9913aa31e432383db07ae192432185b90fbe2f4c2f783650b762f543d8838f1b2e366c35186dd178a2f1c36c858b0b0a163c2c88bc917962f0c5e883ff0f1a1a143ac845b09491b660db81bb03722e6432381ad114223248c18307062a1fac5df8bd10e8e4ba22ddc1b9027607a40a281b7027e16ec5de864307ae1f7c5e983650bde07fc0de8b6529c22f3c276826d100206ec5cc8c79035a19241ef83d10ff21fdc34387090f6a231448b869f12d220743e486a30d4a2f1461384ab046a016c0e880bb00622eda2ddc1e9036e04ec0a2813f0372190c1eb87df17a60d942f781ff037a2d94a708bcf09da09b440081bb173206b41e8830d0b761fe43a38687118e23248c68389279e2efc6198bd08d0f06e40db81bb173216142c88bcb29ce2f422ddc13b03d205140db81b9027e190c1eb87df29c22f3c63c8bd50f621b646cd45b983fe)))) (q (q (ReplayFast.packedGroup 6 0xc54989921c82cf06e409a8bfd03d206dc5e6814103762e8c0de8b6f02ce00c4017802b17b2204c44281c906c20d7c5ef81cb17d6074468941c9837606e409a8ba3076a06f45b7816700622f640198c070d1e30bc18a87ff17fa06dc5e6838d13f627f409d81ad0792487443c918d03921a6c1fb879f278d0fde09d869b037204d45fe81b7179a0e340dd8ba303d20f6c0d683d117aa52b43db86270e22066c95780ed05f22fc20e4c1bb037204d45d18bd9180e1a3c61783150b220f5c32187db0e2e1dea0b3c3b5039206e409a8bfd036e2f341c681bd16de04ec32383db035a02e441f8167096e30bc3c683f724c652a45f58ca106be0f2225bc1b9037a04d45b781c9017220fc1da8bfd036e2f341c681bb174604ec32383db035a0f443ff831524320f2407680f101e60d841af8bf1182e2f7c5f582f90aee1adc3638293123d059e0dc81bd026a2dbc0e480b9106e460c41f8bfd036e2f341c681bb174607a43a38167185e486407880f303162fc460b87eb0eca2f520b3c3b5037204d45fe81b7179a0e344fd89fd027606b41fb84b707920d841af8bdf17d61adc36381670eae198225bc1b9026a2ff44fd89fd03d204ec0db88010ff632845c88bd50d361e7c35d866087ef06ec0dc813517460c1c1868bf117d630cc0b343b5839206e409a8bfd03d206dc5e68141071a06f45b78c3b076a18a42fc85f52756304c0c683f717aa1ec425b8639017220dc25e918326f518e60dd81b9174606f45b78033005e00ac60392cf0c570ffc6b944bd831a06e409a8bfd18760d943fe81b7179a0e340dd8ba302761a8432383db035a20e441f896907921f1418a87170f1a30ba25bc1b7037204d422dcbcd037a2dbc1ef83d10116023c1298be887ef06e40db81e918760ed42fc93ab026a2f340de8b6f13fa0f441fb808f17d21fe448787f70e122fea1fbc13503720fdc6088c3b076a17d460981b703d217e49d5862917fa0d943fe81c9179a0e340dd8ba3037a2dbc0d692af17e230cc617831510160f2440e88790172066c014803301e6301c60b841323490fde0dc813518760ed42fa8c13036e07a42fc93ab0c522ff41b287fd03922f341c681bb174606f45b781ad01224abc5f88c33185e0c54405881d11fa02e405b80290066016c6039173234a113c20484c0876b30ec1da818d8f1e0f440db81b903d230ec09a818d17f90ed60dc813517fa0d943fe81c9036e2f341c681bb174607a409d86a10c8e0f6c0d687c912ce25c44b9918325020c1c18a830d17e230bc5f58c3317aa189c3f589290e8e162ca6e878c839306e409a8bfd036e2f341c681bb174606f45b781e902761a840d686390c66139c27693ab17221b0c35f8c3b17c207243e4897325020c4418a8bd906731a2c61741c983d206dc0dc83d10f1e06363c981658fee2f5209ac1e902761a840db8135175a04dc0c681c902ca0ed419c8c1d185e16441fb8c3b298e24b44b68853024607a409a8137036e06f45bd8bad031a07240b283b502761a8419c83f7298e30ec496897129da31544b786d70062308c34691bb17210fde0f48135175a04dc0c681c902ca30746178591036e06e40de8b7b06c604ec35081ad0c920fdc5c884ed08b6309c3658c5900ce17ec25e8941107e23dc49480b7090212dc045844f09a6317225ec1bd036e2dec27686f488b713b40328221112e24e437a43f7836e06f45bd81b90d7e1b0462c808900ce33320e4c1bd036e07a409a813716f604ec0dc88010ffa2e4463386bf0d8231640448067193506360de81b703d204d409b8b7b027606e41e8826504da309c5c886b30d8206343fb87f903231c243da418d837a06dc0f48135026e2dec1368b91027606e41328c270d86316436094c718760d8c35081ff125a25c4436817082cb06dc0f48135026e0d8c5d681ad03720f5c32181650c5618c42c2858b0b22163c6308c5f185e3154a7394eb17aa4a041fb878f298a1cbc3ed4165836e07a409a8137175a04ec35081b902ca0c1c18a830d187e30bc61c8c3317aa059c61d94c70f625314496897112ce460c0c6861f18c21d843f187e7172106360de81b703d204d409b8b7b035a24a427687eb17221d1c3f141678276191c1eb864324c61cc4a5687da82cb06f40db81e9026a04dc5bd8363175a04ec35081ad0372202c46083c911ea1b5ca768165239e059c0c688c9298e17ec9d586bf18d22e420c6c1e9026a04dc0db8c2318aa04ec350818d0de21a345c8418d8c52022c0db81e9026a04dc5158a2d037a2dec09d86a1037219241e884bd18ba134c26a844f0d3a104c630861f17aa1fdc3fc87090f6a1b1462c80670901059e0d6813506c623040b2928112e6202c40e81bd036e07a409b8b7b02761a840dc83d102ce02dc314806500ce309c9d586cb18761f243c7845a82cb06f40db81e9026a04dc5bd836302761a840dc84e709da4eac5c886c3184e01949ea413583d204ec0de81b7035a06e40dd8c4b17662e3c09a816503921cac61787ff0b220634a54872d17aa0e6c0c8895d1921059e40588c9103a059c05b418d83762ecc3958c2f0b221ffc0e48135037a2e3c0db8c4b15aa2b5c0f4813b035a06e41eb864317163244632826d09da064464a839b031a06243ed8bd524321a6c3cf8031006631b49e38c88971706dc6258ad515ae07a409d81b907a2) (q (ReplayFast.packedGroup 6 0xc542c887ff035a06240ff895912b624a494084e709da2fd45ff86c30d7e2f820ffc591031f1d24a1e4189837206f45b481e9026a2e740b2803317e600c45eb826d0d1a2ffa0b2c1b7037207a409d811529521cb45ea81351782186c0de8b690e2e02345ce83150b221ffc35081ad02ca06245ff818f077a09945ed86c30d822fd463c93b4831f06e40d68b9d037a2da40db8bc10c3606245ff839b031e139c0ff8c5117e9062613684ed031d05960f4813b022a52a409a85b30b5e49446ca4115837a06e409a81e9022a04e45b48143173a04ec1eb8643031217bc2f685eb0b5e4ed45fa8bf90fb61ad40b2803104d22f5a0b2c13b03d204d408a8139037206f45b4816517fe1a8411e808b011e07245f1426983722fd44f289e3037a2da4019802f00562fcc96793c707fe1c3c6b7423d837a06e45b484ed04da02e441f934c831306f40dc813503d2045409c8b6902ca2ffc30d808d173a16443ff813b0d4206b46224165837204d40f481150272186c0468b9d0b221ffc09d81ad067205945eb823d0c7a47440de81b916d22e7418a8591024600cc0c4423d826a07a408a8139037205945eb81bd16d213ac0c4c68d17e5059609d81e9026a04e419c81bd03722da430d808d173a0c542c887ff036e06b41e8823d09ce2fd435f93b503121e3c3c88164831304e40dc81bd16d206b45ce861b067208f42738bf50d7e4ed43618be1006209a435081ff0f9206244b683b590a6048219cc1b90bde17b49da86bf17e908f60188269031f063c31e91e7017107fe0de81b916d21a840d6863309ce2fd436186bf17c24ed494089730f91045604681e9026a2e7418a8591027606f40db81b916ea2f042f88115184200c411e81ff09ce13b46218c4d06671b0c613836d00ca47f211ec1b7022a30840de8b75011a04d40f4813b07a208f427384ed188631343fc87f70d621afc0c8423d973a06dc0de8b75006206e45e085f1142e285418a85910ffe1a840d683d70c8621ec4b9863d0b7a24b49da87db0f3e458a08ac135036e06e45e085f1037a2dd404681e9173a0c542c887ff02761a840d6811517aa18640c6811b188107fe0f48135036e06e45ea81ff0c322f042f8808d173a16443ff813b0d42191c1ed81ad07ae190c1e881bb125225c449693b50fb61a6ca5687b70e221c3c4b580ed05f215dc9c241ff87ae190c3c787db2985046e0db81bd16ea06b4346811a831b00cc275816790f618f208ac1b7142e285408a813a82373114626411587a2311a046c13503d204ec35081bd036e06b40dc81bb011a04e42f8813f16ea2ea462781150d1e1a2c620823d189a163c40091bb128253b449483070c3222445f64115826a07a40468139036e04fc62781bb175206f45ba813b03723084018811529521cb44588bd529864fb4660411583d204d4046813f037606dc09c8ba9037a2dd40188269189e285c50a813b0d42191c1ed81b90f1a08f408d80bb00b601940338c2718861b2c35c9497276a1d5c3ad87590e1207fc9c281151a0d046e0db81bd16ea08f40dd8ba9006209a4188883b107e214c4a086f5189a1a2419c8c40811b04d40f4813b0d4206f40dc8333031a02340b38b9d16d2046c1da84ed09d62ffc3448bf2876b06f40dc8b6917ae00c413483b50171046e0de81b916d22f5c0188311036e2f04350808b030e02445fb83f717fe46ec4a0921102350fde0de864903761a2402684d5194e0f062b88418876b06f40dc8b6917ae00c41348311107620fc42989410dea2ffc3448bf30673163c0914167826a06343a381e9037a06dc0dc81bb028a2d945cc8339176e0c44134803102ce2f3c344804d178632ec2c784eb076a224c0fe83c1017220ec1e3c85302450f060ed81b703720f7c1e8808b048609545dd43b5837206f40db8b6509d606ec5cc858f0c9220fc45e80b90852022c20484bb09aa2f1a0b3c1b7037606e40f48135028a2e640de8b65006204ec35091bb126e25048c181670d0e2f543cb8c3682cf48441888122811b07a409a833302761a840b3868f076a06f40db81ad03722e745b48bc117fe2fcc0a1861b100209b427691bb0b1e00cc4a0883f117a24a405c80bb085617b42f5808d00224a7a1dac13503d204ec35081bd036e06b40dc81bb028e05145b28b99179e2f0c400826d09da46ec2c7803312821b5c41f88bd017202ec214842b0042004440b88d70672245c2f692ec867304d40f481b70372186430a8bd529ce2f2a199c1b7037253340a28bd0831b04d432383db18321e320b3c1b902ce1a2c6004167826a07a40db81b9028a1a2c5e8413583d206f40dc813517fa2dbc0b3826904da2f645c88339027604d40b381e903722ff40de8b6f04da2e441998c63187609945ef86c3181a17e427386bd0d6609a45ec825f17d20f041e381b7179a06ec5d189fb13fa1a840d683d10b22063409080ed01e2062c5f88929119625c44958beb052619820c6c13502ce318c61d81b9037a2dbc1328bdf027607a45fe826d17221b0c60685f9077a1a844288969031a1f220c7c187031e48140904333837206f45b7826917b206ec5d180330d1a301a0b3c1b7037204d422d81668557164418a921e83930f7c1e8825282cf0ed40dc813517fa07a40db8bcd071a06ec5d181ad07ae190c0b3878f06661f6c38b872d17aa1fec1558c2f0b22) (ReplayFast.packedGroup 6 0x46d605e8080a363148c94f51ad841a3aa28b9d36f26e9458617081f0a27f19e4843511b8cf23ee25f1c52317c52fde2918bf6a223011c022841d03e62372882c901223a45fc77cc14102093aa617981ee9d4f46fc3b34ea39f9619ec7d04965915a2592750c9090a19366e01285511745365e210852317d72fac1fd48b18b8201644584d9580b217045ce94a49ae719042674d6f84ea0d6a6acd1cd005d341e1d581a69a0b119423085ab08ce4fd2681c025120a50ba3ecc7d925dd234698588d0997718fc2ba4ca786b6191c2ba44a389460f8a650c0591d3d3066680820d03da07bc22d8c18993f4c0c1fd4c9b82e6039264ac93907c6324e26384609923032c2694c8f84fa0a0c0424c8d88ca118430085e299173b042918eba991302049498086990f0dec11a4c83857e0df40724c7f8cf23b4a63cc1b9037a020263ac025102531b61b982be98d30c840724c678f761e6a491c17f01c922060e786af12462202632d11b0a15318e21091d498c3126c065808498bf128c62ec17f010d316693a939498ab1fe43d74c5188424b3a627c5231da93136224804898970e741ad4939891224e2624c20d03dd311e21b8046987f0e7461f443b88761062622c7f70ed1310ea5583e298830b7ca0681ee987f0e7c0f84c3b841207ba61ccea31d4e12cc7504c3781060e040424c33875606aa617c17f01d5308e0dd81b901c530662098c191845309e13a80d69847104c9628698984307349c78882983b0eb43fb4c1984ee1a6260bc82112b5304e3ef91590f5d304630187d6981b08c4114835a980f13d426a4c018fc21da25ffc9250e492ff644388ad17d92fee2e092730a1a10748934bdb80264bd423688d717b647a25c8c59517212fe61538bec97ef4fcc1fd4bdb915a2f6a5fac5c108a92fce4428bf191562fb65ed81cc97d7234c88f942e97d3193423384630b56143448388ff0d524e2a5f1c2a70026142c40a8bdf91fe21f488381cf0d524dd25edc1f326560a2a5ecc2e905312f5e909812297ab242446b850b081a0fea5e9cbd31d812f465e88ebe97a719ec77c4bd18cf23ada5e7cbc31d7d2f363b394250ed52ece5d98ea897871a047754bc18872159c20c4bbf8cf63b4a5dbc5450b42038a5d9c67b1d5d2eb62ff860708c52e9e3dd833b0f352e8e5ce8909236d2e7602c881697331d3c3924b918b3603a201ec0e9023200f25c7c5d70cda48a42324b8b90fa228c8894b7b8262038a4f2c9e505152dd621e841896df170402c911096d30a9c9d14a2d823246f24fec92511052796160876a92d7151c16087710ed5257e3c0876692bb0a9c76a4955915616ac46a8463128f119c9ba493989260f8a496c5e30055247e153890f8676170c89248cb84ee093245ec5ab11792306a0c8464917b119c23148b788ce107496748b1920a143244bc1b3255d0aae0d982aa912706d463445b9836616e2448c1b5239d01d6029807490f7015c9ff47e7835e46c23f1c5fb26f11f160d991608f6318645d3413b871204ea046c1b501191e7e26e94b68eb706d4a20475986be4f5a3abc7ff12d51d261b8895e8e5b06cc4aa41e984da07a209ac26102691cae01294bc8d8f06fca1046c580124a1a0b5c5fb02d51af61b793d28d77199c9e046b98ffa251a017c591005d1ade2768bbe8d6b17f4a2f46b18ce2150c8cb4529888614a2343c591287919b634f93e48c7319a49fc46338bfa24b2315c3a51195059e33781668c370e9c6ac45bd8cde514a2d9c3af0fe912f61d781aa896f4fdca15445b8b324f721fbc50127950ef633693bc867319d420143338c22499a16cc4f501a909a61f3937c847b0f3c1ec82f483ff17cc24041e989da02dc9248bbe83230bcc0f8418f8c061f6a0c6c271049906260d9830d1181059e11781d482cb0984379413b86be0c0c40541358dc21bca08dc12105b222dc427411589e21182017c3150ef100ae0db81b907a204ec0f4802f17aa00ac3fb87f90d360642015c1b7037207a40178bd5026a00ac0a2813f027627540de8b6513ae1cb434d879f0d8a19845e286c7184e02240348ccc811b0d841329280805f02340f48135005604fc0db81bb037205145cc83150b2206f45b287ff02761a840d687970c320e3c0178bd30bde0d943e4897112e624a494084e709da09945e28bcf0d86309a017c02b071e04d404681e9027e06dc0dd81b9028a2e6418a81bd16ca1ffc09d86a1035a00bc2f68bc50d7e1b2c5e78c2706c231a2017c13b03d204d4015813f028a00bc1c786190f2e02340db81bb03722e642c887ff035a22848c194da805f06e40de81b716ca139c2768bc50d7e2f3a015c08d0ffe04d40f4813b037a06dc0d681b9173a164418a8115295200ac09c85f116ea1cb45ea8619031a04d40db81b903d204ec08a94a9005604e43968bd50c3206f45ba85f10e2e02345ce85910ffe06b401784e7125225640c7402f826a07a40158139036e06e409d811529521cb45ea8619037a2dd42f8808d173a0c542c887ff0d42310c0178333036e06f45ba81ad189a13b40b3402f836e31040de8b750b221ffc018811b184100ae09d8115295207a409a8b9d037a06dc0dc8b691782050c0b28033005e00ac5f981890bda17ac2d98bf5259e18ac5fc4189826a07a40db81b9178206f45b48b9d02760454a54872d17aa0e6c30d8717011a))) (q (ReplayFast.packedGroup 6 0x2f5e5eb877aa93721240a28104a37b00942a882d32a4e44140a38143237a10ca882c0250aa2441428753f3825e0f8a256cd451f6212b46f952798cee437a660d4cb19820f72933c5950ed5464e6a583dca05b0bbc12581f09c9f06bc0d980fe98cf16fc3de4bf99c9e3e9c2de902c913713e444d4bf78caa07c460e876891f307cc34a48b597f22422457c69711370a0437f47bda7e64bd2395c2bd262a3842376c6792115107e33c904483f70cec2e185510a1e2424456828d004a09bc481896110ba48c416682c518b649e43cd836b03f60ab445788b5230621b4913814b031619e489d41fb8cf207ea137c01124cd091e34082238cf23fda0fdc5c30aa2143c481896110ba48c4166833b18b649e43cd81fb000600448bb814d0316489c8c9913a83f7170c2a8850f1206258419d879b0f7a319c48488ad051a0dac93c87fb004a24048bf872b24620b34162949b17ee4c0c8e38b9d2376365c20f8051090223bc47c88f7113a22548f3889b2502250412381fb016a088c376826eaa970af498a55499fde507633d9060a1531c043be873a9e7742a479d49639152258ca0e828caa8f551c86f545181f65142aa3c67b20295076a0e879a98b70b4c62d5545a5ba405caa1c67b0cfe4382aa0c69d0dfd54fe2e09072aa7b4194a9dc67720c14036866867b201954e62e190d2aa6f1f34366484b8046212c40955358e02541a9ccd39911fd44b6896850aaa6725943ce5531803a54be02b8812aa5b53b483d484b8aa6212aa95c31905ed4de61d787f89097212c8909378aa530cec9784c658aa6148c63292a0aa4f154c1698811238e21244548105028a10ca21dc5670875549633b9086aa473ef433b8fb8aa43004c2918bf92709514e3e694532951547e3e68742aa3b19fc7f8551b8bc200aaa8ccd210cf6355270cc67b1c31388e33d8e22a4db003493652c18b824b045fa551788c600ac24883e2aa2b16443965513915a4e12a88c023003a3af2a87c8ad18b14bc601192f0a7630cec84252f7802e4bdc40891c710ba22a49d8550d864a04c2650c05719414a0e2df8817238e23b4941550b88d2232264fc523193d5426488855c923f148c48f55078efa2f32a82c5bf0a1e49e448188e70dc6115a9eec67b1edd449e9ee9126aa0719ec79155018a8e0a7c4f24bf78b862fda893c523224e4a32496c3d10c860f5c1aa892ca9ff16fca53c057294d53f62e09024a98711bc71854a184f6321a80fd4c32942407aa7dcf0d05a63feaa7cd4f70cf619fc84454f79fee53d633b8ffaa9e70a34145833b1e4e0b3c7fe54c5a98a3fc27afc2d31ebd53c67b986771edd53be33d904481f303e40a754ed8cee41daa75c4cd08354de69bc8830a9d3015400e818729b7536c40854e78cee422aa72c67720d9538e14f86aca9c3170c19d93af80aa00740c393af1021535ea1394d68f4319543be91910f421cf2a6fc77d0e521a5c14092c4a43f004490f54dd8a42147c46454db90920412a6cc77d05823002a6bc60d08bd07260e492fca99f154c8e354cd8aa6319421954cba7ee12b2a63c7010d5952c69d18dcc8e7f44ec0cd86af90422602356c77d0e810626167828f06760622355c2bd111a075c10b86af0f721a3c39f418980460b3c147828b065e0cd414f81d703b207cc10b81e70d561ab435782610f8e259c4b4889d031252c412254c58cf641b2a61c67f20e152f62a08742a96f1c04a56c77d0ecd4d5621a86fe895b12b49aa820126e207bc0eb8271074a51541ad43dda5fa080c0eb83dd03a952960a780f7051d528633b9022a8bf0ea417a54538f5a51061d187f8a87b1a7c9db542ba86a3b127afcf03059e3d7aa0ec7b92839508619d8fbe90cf1a7c433541d853e1d0a7e6c6691f9950662e0805908da2342a0bc2df187550363fb876ea80319ec7dc5295859e4a529ffc0c906b54bc616792f0811b0c1404647458ef21d1421444a38936128a9fcc17d06b52fe644388ad17f14fb6331905ea73307cc9cc53e580b241ba884d10927254f7e26583e2a7bb107493953d781fa0a2a9eac3cf0469234646883fc98b3170462c53d38b82016440b8c59921223b48db854718b14f2e64b8632a78f17742314c1996ea199460c53c583760f5c0dc83db294142a61679010a013402433d90a8a5a711b496953c1817a020a9dec7c7192e489a9dbd3970ba232529dacc1916e94ec60a780fb051d4ebe42f814ea5a72fd493988e3083a4b4a9d5d273002e10f46f453a3887a49ca9cbc93908c54e561d2824ca71f061c8bc48c1a92623029c2c90911ae327a9bec67b1f9522f69ba88bd0a1914f600e853ca6f70cec83353798286143a7e6c6651f994dbe3329062a69b10e42b28418918350d426688c0a21701642e0910a97eb01645fa534b8bc21eda997c28305020122987c46d22894c2e1d081a6a60715449d750f18cca43c2976c42b11b623ca974d1bd051d4ac62a891b6a55f00bc9098120a52744845f9514580b217048a2928d8a464e5a417c82f11094a1e332906ea4eb148ca17526780a2205a902d2050f91498e13f82d8a46b011492c804aa453061c8bb5225809e205a910c2a717e5487e0288812a4373fd490cc21f1c8d48164b389190b9147a60278812a3af151407351d18bba11928e7c2cf051d473633c9052a37b4ac44525177867645da8ddc0210a79) (q (ReplayFast.packedGroup 6 0xa2a137c26f0ca64502137c8a70d3e0fa4384916b04d24d344aa89610d3e23049a6870904d2004c137851d0d5a42a414f87cd00261a7c5d38eb11a423fd402a801d276e48648814ba78d3e008c167828b1156204c90f80551c4a33949db426fa70a14f434f8eb119ca008c9db826f1c4925564aa8961826603b434f88c1034a09440df8fb91f3e258475549659f4e19ec7f04955826603b434f88c1034a25542918251210e3fe476a8961830e090c507495580264e14456853d12aa2da475849558d3e3fe46ae8023276e09bc73048a787d21a7c4539243038255224a3c77d0cca1c243e690a920620a7c4a382c10ed616542ba494780260a2c92588ab042e23544a386d4914f2584334866312ca229c9b78fb101da2554153801327da3b2c02a801d17d24a7a4aac2a70d3e1c24816895517522e9c9f64ba9865a1a7c09985ab028a04fc23187b50c1a45740d392eb070a2ef25d3c2a7002614345ef890692ab0a9c89289552225229e34f88a6917b242446b88bc92c31a7c1f4916b037e0704453d5470a463fbc751879d96d222ac46a912111791e6615e86e3841e469a0a5c14b0d0b1df4380833b0b860acc487890312120a7c4b088ad20620a3c3dc82c118021e620a5c51d0f3503f619d85c30566243c4818909053e217445685bd051e0b3c7258051294a09ba04dc6e321161b8c0a586630cca19a404d90d321e63f5c8778be30a8e1a1204dc6630cca19a432680fd211e1a14291854701351a1632784190d0a2f3207ed0e51f9e148c00980fd174d1b8e0a586690dc61e74878891f1fa91e76332864d20c223043ce845f1da51e7629190868dc7052c33286690dc63e8c29192868dc70cec2e186630cca19a4326813301da0a1c3718bd3276a23049a692f3034a04c41ac879d189e01540c39177029e2ea442e80f5114e0a3a5e9c64d0f3a2596291936e8f3b000c04d46e38cf61b8c460833b0cf6170c282879d2656322c2a3805524511e7619d85c308be0d045e987bb1d791b8e7d0891f2029052e0a5908b02961e74836833b0b861b8c1f4833b05662424456828f058207bc1018fb912ca247c843496583821df45fb8c1e8f3b0cec2e184cd0dc71474291879b210d133619d82b3121222b414782cf1fed117e19d85c300aa4e3a0a5c14b0a3a148c4b2845f038213348698d8d21e60f9c380877d183e1ab485492f317ee0dfc177835b040e07b413b86d8899b0704076850507d2419c9a692f3211e1c0460f90a90d3a0ccc760843d0262039222fc45f026614143ce90250e021ab4854829f06fe13346468055003a3b1400982bd0dc53b160768811115253ca646c67b1d8913362669493082e4d3464684350d3a535c1f150258cf640da4b2c14b0a4614742e1833b204a41bc3cdc7010d5a42a414f87b9051a25943cd5025a04a51de0e09140a8bf148c8315025867619ec2e1851d01da0a1c812854726561c04a15c77d0d5a1dac3b3831728bd4cae2918505202a2dd4a758de91916003402a92f6a04b0cec2e185230a1e48c44818909059e2584456879b051a1ee414f90311ff1117e33d90248297117c0a5932b000641ca995c547000603f4009800d1c222dd46608dda9c233f3c25b8e1081fb151c833841b270a133429e8ed8800715342a585c306760acc4878341120623fc48487fd06d6217488388ad051e03f407d826f0005052e0a5845e96f700346ff479d8cf64062371c67b1f55052e33d8ffd0cf6151c07685c306760acc487890312120a7c42e8961115a1e7414787e1058203ec3b6814b1fde1e0c3c0816316ea2dea001d1790296000c2fe83fd07f6138c89c4655a0323f3c5b490e488bf117c1f483e720b5117e22f86e30caa080c3728d8d07b91956995865520e6142c48189610b860cec918879d29b23e8a995c1c1248a41cc7d1c90f1f660a9c83746e38a16242445686e3040607bc160828b053e469a372d32b24611b8e2858909115a03b428286e30caa1a74372877d1d821074a1d9421051e0b045fb4ec18efa1ca4a6f86970502105c37f86450aea2f32372c69d0dca50847df85c306823edc3dd8fba8dcb1a742858909002650ec29e841d0dca2e9c20b84cd1db12e9e8728be321b91b9648f8ed520c6133420b46e38382491404dc50b120625845d394211f7e170c3ce8fb10dc61b9404d88c11d552e9e2858909002645cc29e8467174e3b64a1a9066974f247c83194351da9117e33d8ba708be19647f8867b02661414a1591731d82119c23185e3175a180c8544ba78cf63fc428589030cf62584a3b8fa30caa3ff45d385c3067648c43ce94d92ab52e9e7fe8ff50b862e9a7d1d4771f4600346ee93052a91550619d94a4a8ef1a747d18011001a554c6ee4fa38a1624248ee853d08ce3ac4a1a954888bf19ec22f90251f46170c19d890f123e0d0414f90210f7240c6380947688bf19ec0998505285650ec8b9841d08ce5564818955b0efa1ca4a6f92450d2e0a04aa086410bc6117a818c91f17c640c2aadc67b1ff1556634e93691d8150ae33d8f9e9d83142c484801322e614f42338ec1123e50ac80c4ec1a02a50d476055578f9a45c2aaac67d20e1554e10781671c8d43368688677219955460e787b92aa150ee009943aa717085c9c55551842e1b52aa7c7032a3d4f1e34f93c6a3a31a7c8e8554d8cf241b2a65c67721a1) (ReplayFast.packedGroup 6 0x458c4b58df68a431df43328059002e49b45d188b11156151c28e876b265a1ab2256c14b04de38221f9c6650b8211b488587bd16de23a428e88a9223e1ab48db829f27ad09be3be8665041a07b436c8697031313f49a0414b8cca14143e690a902961474160894703de08340c440fd81ee07040018709013603f4009800d04de0f9c8b193b50a4232f46eb83f307b909be13784ac831332d41ee8dd281fb03dc001809b01fa062400b93d28313070438483e722c64ed40c48521a61e37da0c4d2d31c3503f607b809b031203f413784ad0313005ca2f88b081fb03dc04d8df3041a07bc160906326ca4a3207bc0030e12026c07b8013001a03f4332877d0312148429e846d22164b04474851d1152447c3569501236d14f6332853d12d6379229ec3e726a652c2290c6650e120b3c29085c1059e052c3e6866512d638620c4c189059e3e843cc8de28313199438485c102961f340c4852188da442c96088e90a3a22a496586ac831319947e4954b1c11052e33290a92062147414f912281fb03dc00680130006026c07e818907ce1c240a5930f1f3e062c7fa4189801a004c0c486690cc60fcc28fd30f1f6d0fce33493a31bad0626167800d00260044000870903124c3c9468901121245fc456828b053e0fcc7db93151bed0fce1f3869b26c238f46e78b75087a151c0828103030e04649ac8eaa8313004c1f9908108da442c960867b11ca238c474852122fe222449888a903123eea1f9c3e70d364d847dd40fd81ee00340098011013603f480a8e4b1f42378c987820f02ce4042137c6690cc63f349878fc881fb0b3c00980110136418c987928d121222b4145829f1cae417c2de8fb081ef000c04d80ed01ee09bc011801701fa49cc21e8ddc81fb03b404d800301ee03f4137c77d0cca1c241438ba31162151c28e91910ed61ab43f8831705e903f60118fee81ef000c04d80fd01ee449c1f38709029e2e74476910b1f7642040c5c1bf22c503de2e080590316148c94682a71162240c47f8909224a241c42e887d220e24844568335039a073c9ba872505160c4c131846f01ee24d40a4418ba7a6053e01193aa81fb026c07e90630a464c3c94688b111fe008c00b91071f4240446f183fd041e11bc0b38e4a81fb170402c90630a464a3415388b111fe44945d4801710fa248419a832f1a4e34ac0e681cf0e4a0c4c13188c281f311a4a6e4003813603e4001818b01fa00340a786650a7a09ba0a7c0f90006026c07e800d0316053c847930f07e609be6608fbe829f026c07c80fd001a1d1c0a79273087a37ea0c5c01301fb03f49398c59087a2e7400b8dfe81fb170402c833b18b2218c45694a51739000e07c809b01fa09bc006851f000614f40c5853d0e0219942e091b70a1a151c28e8b750d5a0af46ed418b9206239c2e0818a8a7b19942e086548a3f026c07c826f0b821d1c946890311ce053c0c543f38cd2198c7ef418b80b2115c2588d0116f5053e9468909115a0cec8e7818a8007423c00885c100b20cec00183f317ea23a442f88a9223e053ca28828e8007000c48792c124620a7c23682cf17f109be07e85c100b2449c13786650e0214f428e86ad0f360a7c5d482bd1f5509be137908e81fb170402c80130a3e03f433287010efa14f428e86ad0f360a7c5d4854d1bda005c93689e5174515365ba843d0a8e1a5c9cc91b68a7b199434288b10046005c9d18dec8a3f004c89340fd8026016407e85210a3e09bc6cf8d9d206e008c16792f117522e8c4098335065e0a842a3854d110a222c5ba8e2103f24a140f3825b2a162dba137c5c100b20cec97892f702974e8c6f440fd8b82016428688b112062424011885d115a550481b40f9813617043a3886101fa076c07c800d1c220cec0c58fcd0296418a0c5c5c106760164291928d228a0d04001890f22f223fc1f887fd0e3648c4a8281af031603c42c98683287d03e607e85c100b209bc7e680f90e0214f428e86ad0f360af47e7453d8d0a22c400b8e1084df170402c8523251a22c44818909002e217445695411c2103f62e0826f001a03f4332853d0cab1a1428e879a8a7b19943958fce81fb00448318523261e4a3448488ad01fa0a3c145833b053e195486e85bd1cf103f607682cf1e76406407e8fa084df170402c853d04de148c94688b112062424011885d115a550480c48618136170402c801312c2218407c8bbd0a3a419c3cdc6650f352ef6332868520cd27962a388ab13c9218648f906681f3439419d92f71c1a08340f782c124620a3c455886101f2204a4b0c01300b22584137853d8cca1c042e080590a7a1474356829f175240643cdc33b0f352ea601192948a7b1a1429e49618026148c48f853d9162008c80c426fa1ca54a480a409b813609bc4b0853d1752531429e8bbc97a71df497e82030c721b6421a9340977b464c7d94ba98cd23eca29ec53d174f07048ab496b9a0210f4a6f453d802614f4332906f0a46544c4b5453d80261c249a6853d270a1474291906f0d5a42a414f87cf1fe2352c01182cf051622ac451881310fa01540e68ecd03f24f7c6808df48a7b004c456853d20de25ae5b48ff08a7b14f4456884d269a3fc46a58ecd00460b3c40b828f0516050414f81050d5a151c2a093df0835258604d826f20b5251e34d894692ab0a7c5f648a78a460a9c392850b12d6))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c15383e9000e0cbc46082a30542000c28283ed07ba14741158bad270a15144268887103222b4727928503ce0a3c12d867b29f20e2c7b78d571da61df4940804f12b6397c0b4877502e628021eec2cf03f23084153829f07ba151c20c94b3083a10e41f988d707f2119c2318433a35203aa1f9c017105200f21eec3e9000e230400180ed0a0a0f7448488d70a1e16ac23184672726107420c845f095a013c76a432f8cba194c40b93850cf653e428e86ad210d0b360b98158858b0c8415f426f8cca1e82081c1031f3e040ca0042038b560582081c26f07d2001c101810307d2001c32c80031eae34847588ff7058a391c0a7934d29e90b1600e8ddd16ea347c69180ed0a0a013c40b800510264e1443e88ab0a3a148c7fc84ad053e440c14581cd0432087416282cd1185040e2198102829f4e5c2e98c9482070fcc1f480070cb20b3c011832f0a3a0fa40038659029e0b3c01180030a0a0f7448488d70a1e16ac23184672726107420c865908c6194c076845f053e0a2c45288a322fe21f408181cd023207cc34b804b0b32369c658939688bf117c25693891cc112b632e86530d5a1d043c2857688bf19743298f711a1a38dc3a0878512710fce1f984338a8e19ec5ba8df887e70fa40038659059e008c197851d0866013c5df43dd859e008c42688ad01fb040c07e828a84073fbc101865901da0a1c167814f08be151c2a983dd117a147483183f320c90f7600180ed050e22b4145829f1ece395c83183dd20c9117e167802300060cbc28e845e88670b3c011843288bf0b3c0118f671cae05cc9c480e5053e28b2101c65d0ca619647f780231d96013c40b8813117a22ac28e82030aa60b3c0118ecb009e10ce5d480fd252d0fce32e865328550f7632e877d0ece1dac1d482f506360d060b980e2865f22f4a1d9173109a22b4271810305160c343e2426f87d2001c32c88c12a91080e7d88fef20ca2da445e8ba920c61474a7141fb86ea0d420eac7cd0f5906262d593ae828f10f434b409b8b861952001c09b001a004c0a383410312026c0098011028e000c0128551096e083462482c103aa4ac47d941d5920245fc08281030232011471e80bd030e3aaa04dc003237a366c04d818920e1026e001809b1b36553204dc1470382000c1f4809b0cd212dc101943304de07ec3be92450db218e434e84fd262e0752137c5511b2e1b946ff41fb838a07ec847409b8ca2026a0c4d477028d026e1f481470382000c20480ed0a0a0fb4a19818901361c04922869d1d8210745f5851d21521ab41bf87dd0c7e1904226409b81363eec6cb8dce813744fc6cb891f013506261f48147038250cc0018551005208340f68c49058248c404d908f0efa491436c86970d3a062204dc681004a154429192751a0624247df82a71ac6359c04d42478cfa3fea0a3c2470005026e4268887115a07340e7809b051a098c16282cd065e230a0a1c0250aa20b3c1379105028e050c974426f859e00942a88811238e526c97840fd853e0464074409b9df20a3a001c0ed0a0a000c04d80fd002600341f9814b07ba10ca0a5c14b0cca09ba219cdd9197e0aca1f9c0fd001a004c04d8df3096e3ec21eec6771bf103f604d8ba701f90d066588dcf056719a41ee426fa76a198c0a5cb75087a083434b81418b3215da07ec09b000603f42a982d32462052c13780170282419c3818df30cca154c0768287096e08340f68c49074a0be4a2a87870d2e10743a0851d28763ec20a0c1411be509be2a98ba320b503de1f481c101ed052ea3b809a8283026c25b927918ca3ec207ec00320c903de34f92428137000c07b809b00260034aa283e701fa154c16992310cfe3ff47cf9353260a19dc6f340fd802609ba04dc0f70006026c07e81410cee3fda0a0c5530046212ca9388ab086605040a3915281fb0a1c07682fb1ff6199401180fd20e20acc02c8b9d0a3a2ea497888ed053e0cec88590912a9e420a07ec2cf07ce04cc07680fd21221a7c92188c1034a3b5c0c38a1281fb0b3c2e1833b24624ebc2a394eb1dad03de00180fd0a46026c07b8013001a09bc2a982d30a162424456828b053e19fc7cf86e31bb903de04d80fd0a4603dc0018bfb0296547415990228297148c34f814b0aa60b4ca66850b23ba53a4480846722fe50d40a08eb08567008c45890708297052c137c3e724723ef20a5c14b1ff5053e291879c8297148ca898b688283008c41881412a4d03f607b800301fa052c90189648297004c846814f27ca052ca93414f8aa60b4ca74869f11823b520a5c023029e408207ec00321c619fc80a40f78006026c07e80110026003407b852307e6170c19d845f0566316c48488ad051e0b3c7618fa91ca24a6c6f540f781fa004c04d80030296154c169923101ed052e9018fe481fb026c1f3850500060a1c38a814b01fa148c893826f037e19a4330901f00061a741a083f3a9ce43fc33d90388683148c00185c3067613341a094cd0cf61eec817426fa84253347de414b800603f448f8c65212103f6001908d0aa60b4c918908e81ef409487e409baa8a000e076809b00061c2407b81c101fa19941f98013001a052c1f3916312d62f4c6e7414b8efa19942e084ad029611b4885826f2582238c6e9851d12621aac31c43f381fa199407b81c100061c2404d85c101da0fcc29084ad07ce) (q (ReplayFast.packedGroup 6 0x3fcc0e18feb037e3e7c7fc82a70cb2219c4318aa510be0afc1be837f06e6057c3da8ad511133d5c19d8ffc90bf07040e18feb0cba0c5c19183210226217c55f48638a0e218a433c1c103863fac0df8f9f1ff20a9c32e8aa110ce0afc18b83230642044c42f8aba90cf07041be837302be4ee47ab48638382070c7f581bf1f3e3fe41538aa310c20afc1be837313ee057c569813f1ead21860e081c31fd6197418b832306422af4089885f8ed653ea425c1c10cba145c7f98653080e06fc7cf919f093e12743f3ce47046e3fd410f8a6f14d6141c53647158a7e10cc2ce803d038234841f145298a3a07040df8f9f1ff2070c7f582a70ca6196443e8921039e1c9c10b87b90daa3fd4354821f153a24f47234433807a07040df8f9f1ff2070c7f582a71a421974329871515361f9c6ee843308322a8c7f784211fda465c201851d0c0e14a47f985510a9e3c347fd884b237e1dbc3b382c10ee24a2a425c653232e07040df85a10b3e1aec089869105020c6410a44338e2a00f40e081c31fd606fc7cf8ff9054e348432e86530d0a3fbc3d08fed10962a842918ff30a32157c219484b83821f9c6ee81c31fd606fc7cf8ff9054e1c5454d86531a4200f43428fef082e1e847f684250846348c32c859507c6182c3048607175a17fc4ef8aab153a3fc4552837108de391c4a6931f0106027c50847e7838200f4690865310963fb43d086530382212c7f691970806181c28e8715007a06fc7cf8ff903863fac1538d210cba10645518fef0a523fcc2a8854f1e1a3fec3f382c10516228c49087250ee21d9c29c91be8a5314a41f1484b8e2a00f40e081bf1f3e3fe40e18feb054e348432e801310962a8442f8aa310c23fcc28d85ff07c616844dc804b03e6308416080f50fce3c32430c1c110be10647f7871503863fac0df8f9f1ff20a9c55180130aa23c348fa81250582012c0f98c2090bf07040e18feb037e3e7c7fc82a70e2a212c550801307da194c32c85470b2a217c7f9854517c6142c30486071fea23fc9c586d490bf1c5442581c103863fac0df8f9f1ff20a9c5508595007a0704690852f07c5212e0e081c31fd606fc7cf8ff9054e1c5454d803d1a42197428e852307de3fcc54e80e927764fca38ac1c1007a348432986851fde10643d08fed0e2a212c06f82228e2b07040df86531a4200f43428fef08321e847f685470386213415f83d51ff2465434b85990f1a15ac38a8ff2909b194c18f83230d2d212e0df81c303823fac7cf8ff9054e194c32c804b03e6440410982bf06fa0dfc072851d26ce119c04386d51c8e11ec7fa48298daa3fd240cca9b153e102c55147e7822616841f147bd86fe0afa3d0d19708061654a08479b843e29923bac1c1037e3e7c009800b1fda11046ee403d838200f47fd8775086a404a3bac03d0c8a070402e84f30dee105c7fa8fef0eea1cae32981c10cb2119c2018fed08c21e6a02ec65325b500f632981c10cb21cac233805d007a1a4420184f30dee3fb42308ff50f3711b47f8403d80ba07047fc872b08ce1e6c7f781bf1f3e070c7f582a70ca6196420e84f109fa10fc22484610d263fb46ee8de11fe207cc00d846d039a47547fa887f0a3a1b444129101007901763958467038206fc7cf8ff903863fac15386530cb21dc402e84f109fa10fc22484611fda37847f8846d1fea1b4436682170f72073c3cec9fd0e4501763c1872b08ce194c0e0865908063fb402e84611fe211b42378ff51c8e1bdc36886950a0609ec065919480bb07040df8f9f0e56119c32984031fda004c3c187711ff21e6c7f781c31fd60a9c27a84f30d2a07cc02e81cd1536220c1f78bfe8f3707043298435296615ac20185471fe61c547f6472b83823fe439587830f3a3fbc21a841709de13cc3cd479d83823fe4395878303863fac0df8f9f054e194c3ba879b09ee13ec277869500ba2a6c5538a9f08162a8c3ae8aad0dba3fda02ec1f3038206fc7cf8ff903863fac15386530cb2440415f83d506fa0dfc8ca80810d9e011c7238ff5024a003c10f8f0d039a276c4c7802510fa0174002479b8382070c7f581bf1f3e3fe415386530cb22a7458382bf06f60dfc3688a6716161a947fa472b838206fc7cf81c31fd60a9c329872b1fde1dd43488693083a10fc22481f31fda37848f647758382196427984f91fee118457e84b31fe11cae32986ab886a4c3434842238382088c0e08fef0382194c8cb8fed0832151c3958ff30e2a3fe43a485650d563fda3a4c1c129f11cae20c81c10ad653e238ac1c103863fac0df8f9f054e004c32986590a462f8c9c291dd102a3fd444384672aa11b960e084190d5b088c7f746ab83823484329867929f23fbc0f38729082e13cca6f87d507c51a160e08222891f123c2014683a0a6090c7f64655951e29743528a928b7b090c82241db8cca3012081c1030cb2455c0a741038206480c0a7c1db0d025522081c6810206004c9be800302060044009800d0cfe19ec7f18dd51a3639147a98b750aca053a081d15b0205164e20e943a8207076c34081028a9b0e4c44b453d8c4a4852290c801112501d60088074899b1fec3f344b787d2219a256c3e92865117e34f8b8e87e71ff43a443dd8cca40c2197c6812a85079e33290a882d30704991413589be04d2081d401020650741f491f70cfe005c0fc82cf1842) (ReplayFast.packedGroup 6 0x70432c802d08c63fc432e85191fe600f432985290e76101c7f6871508da3fd43e68ffd0b7e070c4728fea8e2b07040df8f9f005a194c2038fed00261974294803d0e820a7c39d87b90a323fcc32c84631fe22c142df85c11ffa3d5c3e68ff51102085c10f938d1c8d14a6016803d0382070c7f581bf1f3e194c38a841d121e101c7f6891f053e1cc44748b0516164e4c29488cc91d3247c01e8731038200b4329890f080e3fb438a865908c623a47f8492f82fe184a48fc1c10cba243c28c8ff3005a194c2038fed0cb2118c7f8803d03863fac3a1891f08de11b47238ff50f9a3ff42df938911cb3d5c1ac88e4923f070432e890f0a323fcc016865908c63fc458285bf0b823ff44818f56921f070432c802d08c63fc401e871703863fac0df8f9f0a3a1cbc399890f160a2c2c54e85290bde0a841518acd0a8614d47f68ff322e616fc2e087c71eae25b44b8885310da05b44f580dd02a2270c4978a1c921f00f439787150382196401684631fe2194c2a18fed11d311b47fa86890d991c560e0803d0e2a49447f9482989e60f8a38ac8e90a8e1c54414850a920f11b47fa4903807a07040df8f9f0e621f349c48ff51c8e087c363471591fe441c11181c10cb200b42318ff1120616fc7fe8715037e3e7c32984031fda004c01e865d0a3a4bd4a298ff4920707044748547037e3e7c016865308063fb4009865908c63fc401e87170a1e2c1457788ff07de11bc236887d164a391c7fa872f0daa2d0c10b81cb07e607cc4fd80790092268c01a8ddc91d3070401e84191fde19f43be8ffa91cb0cec56a48bd8d2e225e3488281232900b60e0802d29ed1e263c485a71127044c0888887874e0bda016c02d110e00f40e08d2107c613dc27c8728911700f432e8653053e222629d8740910f0704342934d1fdd219ea5591be90c70584425c3af0fed1f9e18b831d0e791c563be803c8dcb070478681c31fd63fec17d94fb0aa62af2223c6851fdd00b632e8447007a1c5c32981c30bd2183c303860d10961d0c38a86e513f62d0c1b882bb005a1a84254805b244621b44b887c70f1e1f9c56a886186b20d4c1d0815a8fcf07040e18feb065a0cec0af8f56805b181c30781c10cba111c28d8ff310963fb437280e50c1a2d0c4fd8653007a1d0c14f81c31fd6119c38b81bf1f3e196435c83f300063c340928ddd005a0a34196833b24b63ff2016c0131156228c46a921f10fa4e4c01681cc8dcb070438a8ff1037e3e7c223860710963fb4329865d007a18343a1829f03863fac28d8ff308ce19642df8ffd24b60cb414688ab11aa4e4c20e86e48e2b181c31f81c10cba111c28d8ff31a4206fc7cf849112721f9a223c467007a070469081c31fd606fc7cf865d0ca61c5431f860f0c0e4eec3068743053e111c7f8848b092224e47f68ff51c8e08dc009821f039e29bc53a88830a524aea223c6530cba00f439d8743053e07040e18feb1fe618fc2a38659088e0cb414688ab2242143c8db8f5702b616fc7fe80e50f5a2056084875d0aed111e0e0815f088e3d5a38ac1c10e2a00f440a86b11fd920560e084670e2a20547f98547037e3e7c8b988298a3a088a40ad25100791c560e08d2109ee165c1f14447a36e450c5fa443382e6056a01ec1c11a42070c7f581bf1f3e197432986591ff200f421987150a8e165c4148fed10c23fcc2238407280e205488988ab2242143c4318ff10b7e46dc7fe8f5710ce1ed41a383e30c1e039416280ea90c7501c24591a308c9205640a81c11a421c5421988291fda194c2238407280e165c01e81c31fd606fc7cf8ff9054e197432c832d10c62a944338b430f6a1c647fe8b410f260c8c5a2875d0f19218e0e08d210e2a10cc4148fed0ca6111c2038597007a218c433c60d07c5218e0e08d210e2a10cc4148fed0ca6111c2039407065a21847f98597007a197432c87b51ffa16fc7f8848b07c514a6196865d038219643dc8528902b07046908715086620a47f68653088e101ca0381c31fd621847f985471ff206fc7cf865d0cb2142c40a8b2512121ee44569113065a14a63ca87b51ff9111e0e088611fe620a47f687150a8e10cc0df8f9f0a3a0ffc28588ff0a52002c2238ddc90c307044148fed0e2a10cc690865d0ca614cc42fc407280e1462414c4330e2a165c2a3841d007a07047fc8d2103863fac0df8f9f0cba194c32c885f1fe6218428e8519280e4a441f18ffd0c0a180c2e780e501d63d5c1ac832106760afc56e837b0f7620a2430c1c1037e3e7c0e18feb1ff210cc20e87150a8e217c7f98013054e0fec46b88d3110e22b449281cf0e4e218c88987150a221ee40e081c31fd606fc7cf8ff9054e197432c832d0f6a3ff43ca88611549218e3dc82170e2a10cc0e08d210cba194c32c8519280e2bfc36a86a91fe9218619681c103863fac32e865901c214440af87b51111217e291943a8e2b10cc20e81c1037e3e7c7fc81c31fd60a9c38a8fed002621847f9852328760fec46b88d3115a447c492885f0e4921860e0803d1a42197428b852f0a560f8a42fc1c1037e3e7c0e18feb054e1974453828b0ea23fea38ac71510be10cc01e886101d603a42d291a890c31c5442581c10cba145c7f981c3037e218c15f831706460c8443081130ed63c342a98ffa90c710cc01e81c11a420df407285a507c5217e0e0865d0a2e))) (q (ReplayFast.packedGroup 6 0x170c7e84931a982135248fc91f20523d742e2901a923f247c2e185bf1eb5247ea7e8f60807b2eb401e490f8c0211642f249078ade0bac08b49038e1a0ba43b74105a2a60412474c57b0aee165c20b477582b20e9c14e46e5834e0292342c35f0865164e30881828a5b1d4478544478c1e060a219c30b117d091e04f81a484470a0c06a420f874a09dc1ad4115887a083c94c409b8da21b341c186090fb500f62ca8c42805b00f4111802d01360704223802d0382091c7f68223022a14740df8f9f296615ac20b85470b263fca04dc4f109e61ca2016c1c11ff6088c01694b3202500b60e082471fda088c322802d022a17fc28e81bf1f3e19642a385110ae63fcc8b9809b08ce324c2ef4247822a150c01e4223805a04542ff803d0382348429d83e2839717fc9f44115805a16ac0e08d210dca091c2a381151fe6143c47f887d04460f8c30181ca844700b42d582470a8e070408a8ff30a1e23fc43e86e5086600f40df8f9f0ca61dd411181cd03e61a5c34a877d09e6105c2b94223805a16ac1238547038204547f9850f11fe441c43e84331a4206fc7cf86530cb21074a0384f1089210fc27e84611bba3fb44748ff123c63fd208ac02d048e1b940e08d210cb214b42e583e30446501c08a452d83823484123802d0dca3fc42968f570b9e0f8c342805300ae391c75882230182501c278922d01051a160e08d210dca00b4123852d1eae173c1f181bf1f3e194c32e885f1fda004c21986590d0a073c10b8223280e13f427f86d1010a486a342c1c1005a14b47ab8d210dca173c1f186851fde10d411148e98026073c0e6821703e61b44a0386948d0b07040df8f9f0ca61974690824710be3fb4009888518ea3c3433e856f1ff514b60e086530cba00b42d5803d03863fac099852d1ffa179419d860312c6220c0e5452d8382348401e8685044614b47f748e589ea105a42fc85f232d1dd60e081bf1f3e194c0098775232e3fb20e5c433005a07040df8f9f0ca6467c30286011fda072c89542478dca10cc01685ab007a070469081c31fd606fc7cf865d0ca6145c7f982471fde52cc20c83e3235246bc8cf860303963fb439d80132496073c44291210a1e00f40e0877d0eaa3fea123c1c10cba00b401e82470efa079c3b387a31799233616091f8912713e4348488b8ca61e26278877f89e61a423a7cb0b0d8e1cae3528b068dcb1cac2be803d0e2e07040e18feb0cba1b9428b855f0ac2158c2cd85971fde0beca7d86b113762ac45618fed062a10845eb46e58e5610cc01685ab007a07040df8f9f0ca63fcc37285470b2e143c35888ff1fda21f4009946703991b960e08ff3007a194c32e871505721cac39d863f005a070c37287670ed61e8c1d485e305ea04a4072815302211b960e081c30dca04a4449472b807a19740e081c30b321dfc3c485170e9d1c569478740886700f414f8433111614ec94744338e56070414f802d1a42196421991af08c213c41f191a9175a03aa219c72b038206fc7cf87151fda004c0168d210cb210cc2ec85d31fe60f8c111851d1a0a131c35644338e56070438a8fed08663ff40e18feb053e00b401e8d210cba194c7ab835906762b2c466874301d62b44301833307de0f8c2438acc919b17fc29a85e28e5710cc016803d0e5617fc29a85de8e5707042198ff1037e3e7c38a8fed053e00b42d5803d0cba194c3a186030bca4e24723805308de1caa414c05308de11523a7c6e51fe51c560e0829f005a00f4690865d0ca61ac42a18741080e168c8d7443383820a7c016803d1a421974329809b0e8203a42d384331fda465c8d784068867070401e865d0ca60a7c04d87430e8203a42d387d1005a180c0758d21086652e43a78ff108be1c547f9474f838210cc7ab81bf1f3e00f432e8653053e026c3a187cd1fea00b42d5846d00b21cae22a88e3220e4e4c20e82228e2b00b40e08d210a0a1784a1e844688670fb40e0803d0cba194c14f809b0e861f347fa8741005a17749c48ff1095211b4481409b805a16ac01e81c11a4206fc7cf86530cb214742ff85430a6a14ec7f68ff3002614349fa88ff1212119c88383fb083a026c7fa87cd0d9a10cc7f8846f1c8e0f8c2f085010a5305cc04144339052341204dc467038206fc7cf80131a4211b423d872b1fe2391c9e3943d07c63d5c7f784c923763ac2016c03d038234840df8f9f0cba194c32c802d08c63fc429484330a3a026c2a085430a6a14ec7f68ff30b7e3ff438a829f0e7a1f347fa846d22e62c2434285470e9e3fbc7fd94b31d4d1c560e08659005a118c7f8809b007a10cc29a8ff30b7e3ff40e18feb037e3e7c2a18fed002614a432e86530e2a1cf43da80e1065a072c88a47158382196401684631fe2026c01e84330a6a3fcc2df8ffd0a863fb439c87cd120e2a720e5c1c1037e3e7c3298659042e021c36a921a813714a40168b05086614740e0865908c63fc401e8d21037e3e7c32e86530a8614d47f68ff3002611bc236850d1c8e3fd447f887d220e0fec04d8ffd0f9a52a439e86d50f5a0ae41d18c0c813710740e081c31fd600f421985351fe606fc7cf85431fda004c294802d0ca61a5c0f994f90396026c10b938d1ead10ce29481c10cb200b42318ff1007a197432981c3080e1cec3a08fed06fe1c54237846d1c8e3fd43e688cd23b210cc1d08352919b) (q (ReplayFast.packedGroup 6 0x1b24117888f247105ee0158647036e0f5c32483d102f5237632381b90c8606ec61180e5057a1512364c8dd08ce0f5c1ef8235092a1b243618c0491bb0fb410b84670c92190c22784a5094e08bc62588dd1a252e9e0de81b70c92133c05348dd974e307c227864907be0f44267949504a607b40f9946f11b9313e00d8c5082f705ec1ab4c4b8c8619241f6844f094e12941178467037a06dc1ef83d1049e02941ed83df1a26312c10a8649089e134c1ef83d1049e0f6c1eb8d551962349467284b9048607e46354c4b842e307a602c2171a2e307c68b8c050382455c65b83ed0c8e19242268d77084223e446e4c1f837a06ec8884c05996e345c1ed83df042a34b499c9484980314e429f83e297ff070c8874bfb8e1a0a625fcc59f251d2fde5ef81f107560d6a468c46f11a12fd6a11804c97d70ba45ef4be98b3e145a5efc1ef04e607c25ecc69b25dd2f5e102824903d92f4e2cd85a10a2d2efe3868bd8974b09fc06c47639d723afc2598eb683a707440e987428cd319a43b14b9d8b2a18241f14b7b874e044c0d24b6186fe1f6a516c6230ff609b436e9186942f044c0d34a0d8ed61fd24bac61f0f261fac4ba87c69083163401a884101710d161a293e292b7256c7c595392191256e4ad90d90b8a3e324adc5c10b7e3e4244ac4510bda18ee462891b0b9107f60fe87788853102c21443c5881613121dcc63b078a0ee431786dd0de64d5c3f641fd83fa22544ad49cb8386070417a49bf937a26fc00349b1870208ca38ac27904651b8e1d28d6e8ce709ec11946718a0e171a2a1ca251446001a156c96d22da0ab2223ca0b141a001a222ca15142e001a1fcc07b088d088e8ed877a83af1404111415d82ba33ec09281b3035e26c41608a2d03ae147407482b71a6e0a7c14588ab11aa0af468882bb062e03940d683a7044a0d6c2228d3f002630840f9804b008a1074446828307f2332c233847b08de35446a4866b0d3a1b42222c0e50ce21ac42038441088a06b430783e283af075c6af815d19f619cc516815d19f606b40928b9d01d2038c305853b16c20b7c176854306b60814025944d0089150e0d6815d19f62d8416f82c11a6e1b8c6a681d71abe1c546888125173a038c1768225145a03a42a18d3f177e22ac147853b0c162dec665838502ea342c19d8d63174a04344e5854f1a86106421b83e2939706cc4e592c8974b06cc0d78111174a151c10f91731aa2119c3359170977f34443718d4d03ae357c5bd8ccb001e235489083fb0a1610742a3854f177b10646a14b9d858234dc3718d4d03ae357c38a8d1116f6332c007829f051622ac46a91210a16151c2a78d4308320bfc20e83fb1a7d1c5651682bd145a06fc8f887151a3d2e3e8ab8d428ce70b9c3394b7b945a057467d81b3036206b40da8b6105be0bb4092888d008a2d5410293f896c3075c6af86738cfe347a0ebca2d02ba33ec0d682c105d60bcc17182f11a6e04940eb8673111b03245c782bb06b519ce0d981b51119075e0d68d1f024a075c68881b3036206d4665800f0ce60a7c15d828b06b622ac5bd8ce301862d840708b5496f7007c8f44673835a04940eb8d111996003c68f80e901c6150c69f867306b60e141ee4673824a332c0d981b50ce609fc446c983130a001a339c04b008a107406183fb19c6235c00f9224844b0e041ad827916f5075e33982bd111a075c0718227044a09e49a14b8fa7864ffa516ca2d1a3e19ec6a94a2d82ba33ec3718d4d05820b9c16f82f305da357c69b8d5b024a2e3c51685470a9e2dd46a14a2d945a142a5c7cd5b035a147429180e901ca34fc1be82bf06b619d4100937116f709ec0224a2d835a2424456828b054e0acc688415d82ba0704452d157108b350c382c6791aa505763718d4d0582347c0ae8d5b0e0a211469b47058046393c8bf8901114a0a2c5b4829f1a2206fc98a91570cea350c93a8d3e82bb0b0468f80231c9e45fc452815d053e0adc1458d3682bb347c42282c10dc6353468f80231c9e45fc48088a501da34dc382828f01d6038c196851d0a8604b42868d3f05ea16ac00183a702ba342a422c1c30e2b455c3408d428e0b0b043718d4d1a3e008c727917f120206b438287150a3a150429d850b285e151c6a194b307c51c563718d4d0582347c0118e4f22fe2294147832d01da0a1c17d927105ea0e9c0b08d0b000634fc33894c68e0b16ac286850f0a3a151c2a880e91a8604bca5991a88dc70fac9d28d37145a21145bd86e31a220a9c6ad87050a6a145c96482fb0ad61c52371ca2d0dc52dee4228a2d274a34dc1f5812501d214d46ad82a724723442422c2c1274a34dc51683eb0366211467d81251372001a516d3a51a6e0fac0d981b105822dec5c780e114592e3e16093a51a6e2dec18b829f171e211467d4b8f836606bc9ec93230382221c4d74845836606bc4224b7b853e06cc0d7812519f621164228023005a4c8a516c9ad000d258e18d896291330c6c906422184ce226411049fd98f20f8c49c8c5c93cb0e5c0cc496b862e312a116c70704590b76a5485ff0bc10abe16e82af05311c5633285350e0a145ca6387150af12116145884501fd259607180e90c16060a4b1c59b24192586333843f0d2925364a689610b82170c85c4961a17a171485a494d9f123e0c2df8f80928f24f47aa8f4f0b7e3d3249ed17b0b8a) (ReplayFast.packedGroup 6 0xfa446ecbff278919be117869d0cc60fa45ff8089092a2374a4b466d80a208bc0448495096e198c34e83e9037e19b4337949717fe23763858bb08cdf1924323844d1a820f6c3c684a10c721084656466d837e350411783e9248a19a62508421175512de0448d4107da004c008800d198e19a465144a1970e00946a084a1011101466868051045e02246a083ed0c8e19244fe8ccc847730a45c3422f8c92190c04484a7045e35020c4c07116b103be0de81b903762d745cd806916a902266a080ef0026004400681890112331c65181c90cd102260de81b9011106260778011037a06e40c48083181106260c482fd01de0044009947f11ba331a077cb8707ae0f7c077823b00b619b45b8818716ca08cc11c88dd0cde06fc25b818896e3062407793c71a1919b60c480ef278e34340c480ef0cda2dc4677949328d92dc60778b8707be0f440018b71292633a41298cf30cf6337c0f882e917712dc60778b870006062434f84630cda0a1c323857516e2154c2a88d831ad235fca43870912060ba49f34b7181de062434f84630b5608ec0288b871a8a20f601291c6847751fc66640ef84762e1c0e48b6518962d740779471037206ec41e929e96cb2d945b84b5d837206ec5cf81bd03762ebc0328b5c96cb06f40db81b916ca2f140328b7696cb06f40db81b900e201a45b24c4b88de352a618c66b2aad30a600b801d194930260098c5a920f335466841899a8206241178ccc847706f40dc8089199906260c4805b047619241ef83d1039230243fb8c2919ca094c4834c299aaa06f40db864907be0f44a4a84cf014a093c33b940e9813352ca398d651a9e16fc618418998b208ec0db81b903122e540ad85ab1aca353c5c3828707b60f5c1ef83d10fee35549c38d612a320ba44818ca729264cfc0f84189989606221abc35718a106266868d41002231645c383d707a20d5c672818900552ee633b8cf896e306f40db81b918522ee40338b70972706f40dc8b9318ee01946044c5d837206ec5cd8067175d316e8a68cc6986306e40dd8d41199a352c237845511c6441c8a680e51862344a62cc32d18a2315e1f592c92a31314601581b70372190c0ac85e284770f5c1e88353036e06e40ac81bd037208ec0418ccc84770f5c1e883531a7208ec01585ab170e35046b28d0d00220cec9d78ce51897524c9d08d449847072463c4be58d360f948a5488f836e06e4447815a972b17645c24195a4be06525c3c28719f92e06384876a850f0f5c143802b07a22e141a881b703762e040874b85836e06e40ad4b818522308a483c4d3120d25de5c38d5485d716ac8e34287850e25dc1754b6d96da2e040388b9492ef0fa48a34907837a06dc0dc8977170a241c637806517c9241e047809318ad0bae143939b0c86241c2f085df23960bac690867b0cfe3662618c51d26e9241e14381b7120e48fc9cd8d329807004c0e6488f8bb217745b3422f837a06e463c822f01050a1e1438d388943119c96742fd87ae0f442eb802b05fa0d42143cc03094248fc0db81bb050e043c1798d830cee35fa12acced1a5206f40db864907be0f446bf825509aa090c447428789420a1c1ed81b707a206ec61881109807300c25040898392022261ec1b9037614cc0724c31821e15bc17b4c2d83824a8a601cc030ade307e33c867d1b312f9e2918c62976324b425686b2894312842048bb1036e06ec08782f3291612825e3d1950d2d2ec632381b703764b425bfc15b06a1128625081b903760394611851d053e06dc0dd810f02220b042a391fa96fb10c48b444a19af612846c986771b1d2d9ea4f892c92ef06f40db897716fe2d9c0388b71012a2df25b3c1bd036e06e45b3809516c92dfe0db81b900d202440338bb892ef2dac033897696d706f40dc8b7f00e22daa250c1b7037615c408841c9839212849018ba6975719f465f41d18aa2155c6c941c9894207240e84b89971235dc60f8d7e971312d425d8d88970751f466f41d183a252324bbc1b703722f9c0478bc684770f5c32183d1047507460e88d54911f31ec5c1809118591ace1eb864307a2223a17ec1b703720f5c1e88c2b27dd08ee1ab85e5005507460e883df07a2093c0de81b7014a19ec66f41d1894245345c486490116134c0e883e70e12105c25081bf07ae0f7c8b18431294608e20e8c6490116134c1f384a10c8e074411d93170d664d844bb8b890e1e0bf25c4c1b703720f5c32183d106a600ac0ac85e492ef191c38982fd8aee106a0e8c6490116134c1ef83d1049e48fc9bf81d105fa25dc5c48bab069e19ec6968d2f0b7e34d25d5c67b1a5a34bc2e08d0892ef190c2f0834f0bbd0bf6321802b27c6177a0e8c4a1037a06ec0e8804512ed08ee1e887f9170e192404584d307be093c1ed81b703760bf411d8bb11862535463d4b8787b60f5c1ef83d1175525de324808b09a60f7c1e8824f07b60f5c6a58cb11a4a12e41218b8684770f6c1e882fd037a06dc25c89771b1608ec63e4bab848634925c3c1bd03762ec45c3803118d52e5e0c381b7175630f2250c4a107be0f5ca3f8232971306f40db8b89172d307e25984b919d9301610a869489430fb41eb83df046a08cc2508d40911f0d44a8d47078aa2471a14ac6470372190c0dd8707052a1c4c8eb43ed8c8619241f6822f094e0fa41ef83d724751b26a4792ce845f)))) (q (q (ReplayFast.packedGroup 6 0x71601593fa837b00ac96c41bb8056466a0dcc02b252106de015926a835b00ac8d741938056468a0c4c02b237d05ee01588de828700ac1f140ef80560d6a055c00d1b2d025e2df85ba80a31b0c34a402b80a206e40de80970055022641786c4805703bc0158089170e02ac0128143102e23b4233817b0b5611546a5402b80562e540448b87015600940a18817121206dc0dc815b0b56306c6a740ef838a33940288c3d01de334c0c48cd1170e15440e2819302860224175817a81df06240e2819300560144143864707ae19241ef81bb172a05ec2ba85ab01de08e426a934e81df050c0288b8716ca03bc05881db01e6463c0d641bb8c9207242688b8903a103be5c38b6501de03cc0de81b916d9062620480ab815616ac0bd40ef837a06ec5ae818901dd064e0288b87037a06ec0128192838b00ac0db81b9038a056a0edcb5d00d231720e8c1b917262dac034806717b907160e285ab015610245d341c5805606dc0dc815900564f1c0bd85ab07a21fdc1eb8353170e02ac0158287172a191c0de81b7292215d40a1808907be0f44052824f1206074441e946a815702ac0a1d35102f502ae0558089102e050c0e2890900a206e40dd8c3d1af64adc07241c5a5660142055c1430a8e014495680aa828735140a18051037206f49269493293a06ec917823b0112471c0158b951a9d064e00e823b245e33b20a1c193005602240de81b70372050c61194731856071440b88ed014e12c48e384571b0907160288b87037a06dc0dd8017014e12c40e2922f174d071665c9403196d050e5c381b90376520c62b81c519da35ec00e80e50a3a050a0e2c051037a06ec917823b290606e40dd80e50a3a050c6778cb91b0a0224a538d8e835b02248e38cb88327315c32185df02f72e1401541438112241428440ab80a21efc0bd402b815635140158c1e81570a1c323802b18ae15dc0d6402b98ae34346a7805102861c340e1819300561a7c951402b8326050c32185e128f2352c02881bd0c9206ec2e0802b0962133c9178089170e32c400b885a805700ac02882870c8e06f40db83df07a20714055824f03b61ecc2ba41db8e1a014448187a9185907165c3802b065a02242e093af19c9064e1eb83d118ae0d5a0a1c0510cce050c0e2828707b60f440c982f5291a1c2c1e8856b0ede0bf43fb4143850e0f6c1e8819305ea02245c386470c920f7c12781db081215d41178b8309aa34345cb84bb1b1e34c40a18d6c845f06f40db80a483b707140c981db292652220edc19300a2076c971828707b60f4417a8b871ad251d412a41db83262e0c02881b9037a07149268ccd07ae0f7c24682391a1a0f7c1e8824f170e06f40db81b9030e25dc5b98bbb00ca30920e2cc570d6506b69568050832701440e08c3d176105ee5c38025002e32d2044c051037206f40448097a49a0724040408980a2022404b800f00121efc655409781120144663800b0f7e328a044c051187a4534044817b06721ac404b864707b6335c3c6867f0c7233220bdc051011210c44834089900e45340288c3d037e199c5c382870c8e002465c81db038a2ec421881ad196a15d4044855102f6064a0edc009197232cc5c382870c8e0f6c1e882f90aee32fc2a982d3032507160288339229a30f404bc09716cd06b60dd81b901ca1474071829f229a014461e828707b60f4416082f527ee32e4659828b1156448428685ab1709064e0de81b917de018c5c6417b970e06f40db81b9037603ec5d0806316c502265c382870c8e10242a885750111025e38480510cea06fc1f286490c8612b40c584aa811306f40db81b916f2018c5e540518112014411781c3111d022611780891a820fb4323864913fa06dc0dc822f00a2025c5ca91c518a205ec1f48089052a525a0bdc22f01121924321869f0d3a11740bd84ae812f08bc4478051845e0fa404483d707a2128433484950d3a06b404b949700a21c3c389835500561164289841480a3025c11786690d3a0fa402892430325025e0d684a1045e02241eb83d103860d4420b84590055014602881c5035a19a433184a1045e1a741f486470c86151446e82870c8e025a028c1ad0cd21284143864700a206fc33780978aee1062028c097045e02243348495096e2e1c250949300a235042338cdb1a3a346400e91b0812f025c11786690d3a0fa46a08b87084634640018d150386076a211c1bf225e064a0d6c22f011219a424a84b70942524c0288d4108ce107421e823b259d064e0ed892c812f06f40dd80971952011c6a0822f011219a424a8cc500222e1c250949319b2007402888b6812f01446a08b87045e1284a498cd9003a02243348495198a00444078835105a327423381ad24ae02c4039836d259e4a7c20e8423084a17dc0b69137118a064c93080968cd308bc0448d4107da191c32486430cd119b697f8100894308bc0448d4107da191c3248643094219a64fe84ae89433514250822f0112125425b8b87004a01446a08467037a06ec36444a1845e022424a8051096e198c34e83e90c8e0f6c32483df089a128433492450efa2f1a334c6691a8112863368647170e00946a08051045e022424a84b7102622ac2338287253e14745aa85790942108465f8cbd19564a849818cb327d632e25aac08908ce08bc24a8051096e2e1c33680251a824a7c28e86630d3a) (q (ReplayFast.packedGroup 6 0x2d240df8b1d0152024c3708eaf1dce004c440407d836219742d585190e2e17a41f98b2b169226a4549880109da11cc59b807d0dc7194c34a41e184f209c413d81b10cba16ac28c87170bd2194c0df82370d420fcc5958b4913522a4c40084ed08e62cdc34a807d969218fc36c935d0ae6024c2098b1c80db19d4307813d0b561c5c1bd863f037e01f435082b30ce608cc1e7827100d901f6307867513fe280c3fe805f13e6070c0df837b0cba194c39d832301ca04f42d585190e2e18fc2f481c1046e321c03e8493079e09c413c898713ba27640da84ed08e627dc36c82f70aee278408481dd02b6078233ac1bf04fa1b0c643413d827a19d4307860113f519d61bd865d00be194c39d871700c617a432c845302fe11d44f989eb0d421b34344867513cd04f61bd865d00be194c39d871700c617a432c8163027a2d0c59586011616114c23a86a10d9a1a2457a86758b0e0fbc2418527121a23ca229c6530cb206fc2298236827b058c031837b038606fc1f992270d4221ac4368237190e20744b88475079e09ec138827d0d6a18044d18a8d167e1e3c92383530116023c0af81a91455018e1bd85e90ca619640e181bf00b608dc33982330d420f3c12c83d904e209f415f87170faa1b34307860100da018c59f8b4313462a341b886b909da1f2c099896f06a21b5ca5f86f10dbe1fdc5a2406386f6016c8b781bf0ce608dc3508233079e09c413e81c307b20afc38b87d50cb2194c366860f0c02124403681b100be039432e93bb0e76085c14f863f0bd2018c35c8a59165626a45498b4909da200409e8ac503ba07840ad815f06a61eb42398815166d11ce30a85070afe206c46341e18cba4eec0e0865903860d44a5f891e827b2a4c4d481c1038608f40858107166e02940ad8a330a0e023c75240638cba4eec32c81c3026604fc09c8351132e1114a5f8063034e041c09e406d93f6280c4c389dd13fe19d42768c5312de1b5c493405f8ca619640df86070c1201b40f0805b00be08dc1bd84538d9a09f411941e188a61504239413d826607040df813f027a24f448f8aaf1486078488144538c16181c0df86a108a619a623a823688e706fc0e180df0bfe11cc30586090c0e19645d686530cd21b54366837b22ce440413e83cd06020c8c18b823301061b8c3d0876d139a2744913886d12e218cc3c7879506a626fa3d0c1c316822d34913886d12e218cc3c7879506a62b6a3b6c1b10c8217a432e865903861ffc2c8876d16162d0c52c87a10f1e1ed41a8813302b61c3c3898b1c8f432d0c0e081c3037e0d4c0af8add128e247c1b181f923f91db62f481c306e2489c8fe886910da214c4b8811f0c6603b43c7835302be069c3ab8abf01e228aa3abc78f038206fc3ca8947123e07e452146e38c8217a40e189fb140627ac4d68a0113c21ff40d985910cea1b8c4b687c906ca278c1a8813302b61c3c4f78713813e134a387c61709b62252371c5910c7e4634429811f01da03d44fb85770e8e1de233ac1c30f1e1e541a989e28cd3182c3038e5d08eb06fc04194a1010d11ce32e92e080db19041eb405f80be181c53384530cb2194c30486d50cea06fc32c8bad0ca6182430386d508a6017c533866f0c16276c03685ff14de147414f85e90382070c80e90a1216e11d40e788851106448445489250a8243b429780df16d243a44da87250eae185428544538c16017c4ed860914ea0dc43fe85ff14de181c53380870cb22eb432081c3037e15041eb852f01be26d41fa845308e63902229c1c108a611b433d8e7088e739fc7368e7b1cce2f8c239858522310fd623d8471209d017e3058607010e17fc3048659175a147414f86410bd206fc2a083d70a5e037c33486430dc6017c038821f005a3ed47d98faf0d020fd47d846e3837e38f41b681c3005a396472d8e551ca63984236936717c6270c0fb81f90b0a47f2334c6590ca61b54043866913d61b2672e86b3a0d619d623790508cdf3f0c2378fd28cd306fc32c86530daa021c14f836d0cd239740388b05138619bc7ec8fd30b8216fc9e5816c8cdf01c41b6802d20d6414483a93670b8207dc0fc91730b0a48aa334cb0b0c9301c472e46478f2a4212321ca030d5227aa31cc1c323c205b453181330b770e84992456d84da02e2299c53307c514dea5981428a270674088450982b60ddc1a941bda73a15b40de8bc108be52cc2e78142896f0bcc2b884ad883207c40f7868f170230743b644a3824a0442250d0ed054e3f4a104c205041203ba24cc4ef092b10fc201448d880613bc1ed445f8a2e4d1428d41bb8cce100c24c81ba88bb10f402444558386455414e44238b2a15ca123c09f09ea091c0d483cb079a0f3c1d380d723ea13d406b80d5180e0f9c91c812507ce108c8a3817f01c603942a082be884b26dc40f8a90884704942b38143086e239462344158a3a47ea1f1c3e30a2d0fb65718ae50cc108b614e8299187e0dcc077402b805608b21f1c02b10bd0f7e01586e287b700ac3d043d7805630021e8c02b1739083e015820e807b00ac01e435b8056219a1abc02b1885072e01581ca86ab00ac4b54339805624c217ec02b17ed0896015822485d700ac44642b38056128a14ac02b05650a1e01593de84ab00ac22f423b805624e2117c02b1819089e015853683b700ac11341d18056513a0e4c02b280d) (ReplayFast.packedGroup 6 0x364092803f05ea069c5298abf1456098c1c48305026e201e4ab83c88ceb08840e181bf00be039419082bf06e604f40318613010e19d4403883d105e01c410f8b0b1f761eec7df482f905e399241ecadd0d522b32417c80b1616206e0e18e551ca611b419d8e590ba638da40ac1c3066e394a405c7bb1cc1201e33a86590ca6018c09e86d5038606fc02f80e506420afc1ea864114ce29d43dfc6a30f531bfc53846758cb2194c031813d0daa021c11081c3037e017c0728321057e0f54320867514ce29ac72e8067131e03640208a6507de414233ac6590ca6018c09e86d5010e017c3098221038606fc0728321057e0dcc1ae83d5079618fc0e08675159a2b440388e851cde39a4726876d0a461e3474093d905ea38c41678aae8ceb190472e806500e2266c58580d501b201043fe8675024a04cc09b81a7143919d632e86590ca60fb40d885e902da11cc43781590b9e027c0ce841715fa32ec3cf8b00844302340e181bf00be039419082bf06e60d741ea83cb027a018c329865913b627ec50189f313c618048cf87fd010e1b544f586430eae088423985cf0ba619d2110c13304411d5e329919f0b9a174433ac6b31d0a39bc2918e8088e706fc3348f50844327ac07281c30cea11cc4f382210d663a2419d8e688ceb430419d90948443113c4f585e9038219640e181e113b2098c11089d5035e0e3433a812500820bd44c389e109ce01a4182848111ea202a33ac9d50c8218fc0e080d9089a261ca488069049a38a4245c08f13b90886320863f034e06a40929435089902360e181bf00be039419082bf06e60d741ea83cb027a018c320863f0bd219740e086590b56146430987b502be122c3508c5f2a2e12744a6822113b6280c4f989e30cea1ff43ca81450f9227544b981a7024a041c10a80d913c227644c383890119088632e805f0b56146432c81c3037e0c8415f8373027a1ed4320863f2a2e1a841e587570f5219d409c8221088a20543c646758f7e19d23d4c13f0f521efe2918f6a8eaf2cac56891e10f2a4f2a245c1c3037e017c0728321057e0dcc2d5815f0cb2197409e87b50c260f541e587570f7e122c5958ad10f4304fc3d0448b8c7e0c843c68659038606fc15f83730cba04f42d587b500be14642458add027e3dac7ba85070f2e2cdc3ae8b50891718fc190878d0cb2070c0df82bf06e6197409e85ab0f6a017c28c83cb0916201c09c8445102b069c08481072819201e7ba879115c23dc43ae87bb15a6141c7cb448b8cba16ac28c81c1027e1ea43ca8f6b1ec2148c7c48b7d09161a044ad47bf8b56057c32c865d0f6a146407281c1037e280c4f989e30f2a3dd40a289d5034e0494084821513ee276428390291fba07e470b4757838606fc02f80e506420afc1b985ab02be04f43ab87bf1402280c38c89f28f7f017c09e83730eda196432e85ab0f6a14641e5813f23c221a48c687a1169a2cac2c48f750f2e2d443fa87471ed6141c59b93cd158a0c243bc47a18f2a3dd23b6cadd15b61c645684757838606fc02f80e506420afc1b985ab02be196432e813d0f6a184c1e580630c7e1d5c11d87a10f52298c56e87f715c21e443b647a9827e3dc23d0c6590cba16ac3da81bf13b6280c4f187950edb43ec7f3821f1d191d5e2d5815f0cb219743da851901ca19d41108a0313c61e548474221827204fc22281a70212041c11046759f2a3e642df8f9c84432b7456d8ad115a62abc2838309128904f602f81c3037e0dfc308813d18d20afa09ec6030cb21834231865d00be1464308837f00c617a438b87310faa1f3c15c80e5027a088433a815b0742057a33ac3cf010e194c20381c1038606fc1ac8947123e25343ab86690cea278c239814513ce27540f083a7075627644f081dd13b919d61b6813f159a2b6c56880710b1219d491147578eae276a239c9f307de27aa110c65d00be180c28c860d0f9e17a4031837f0c221c5c39887d50572070c0df80e5027a1964231835302be070448f894701de0964043822113b628044f989e30cd21ffc2c48361028a11cc4ea81a7020e04244f089f70ed60c241c485070ea2364490e422184421d5e5358a7314c616248f0867588e621a2110c221027e19a671b821f1ed911ce8c6867f0ee508861b68acd15b62b440388589244621a4435918d08e6290c1408ad90d4e0882239c3130ef504f60e18a6f16822c9458289fb06da162403881b1244621a4435886d231a243436b852707de2bbc2398353027a2b52239c7ff070e0f3c0f08a5304c60c4c1e441e18086465209ec0ef04b204f41898a5304fe0a0413989a3167e2a3427386a7124d04f63ff81c103860f243bb83890e8e0bdc55f407d80ca019c5334063837e01f4031860d0c221f54334407d86f6017c0e181bf22ce0f6419089230465018e1bd805f027a16ac031892f08a5018e1bd863f037e018c643806d856608ca031c06d0cea0dec329813d0e2e018c1e7827b04f2078403e869483c3070c4d4922710da25c435a878f0f2a0d4c4cb407d80be018c0e1837b0cba04f433a806d04f609c413c81e100fa124c12c83cf0362183c23385ab0a321c5c10b8473244e21ac436881d12e21ad43c7879506a62b640af84ed0eae02ea239c65300be127c32e85ab0a321c5c14f863f0bd22cac5a4880109da11cc59b876d08261b642b9476d9526))) (q (ReplayFast.packedGroup 6 0x29d44ed8a63093a019c4c783f50d46127c53843f587ea070c828846f20864214835833b0ba63db21fac5d107ea1aca33ad09508de428224ec063027a01ac53a822113b60dc407c8a6300be299c32c86530daa021c3098407011a1c5c2f4849d0f1e4ef2323c40b084d127624e8e5c80d703e432c865300c604f436a8221010e017c309840700d6280c5858add00e2397423985d1093b206c73244738f3e395219bce3f08da390210dc1bf0cd238d2035c0f90cb2194c031813d0daa0884043808d0e2e0a7c2f4836f093a27ac566847304361f2c72e908512e601ac0d8836f0ffa070c0df802d1f6e410c10c833708274a040fb82c31841086e23980f9093a2b3411089eb0bd2017c09e808d00c6021c32c86530daa104c1b787fd0cba1cec0e181bf0d4a2c1c10d807d043e266c7d68fbf03ae0cec7a5877d02b206843fa421b959a399440a89eb0362070c0df802d1c7a394c10d833b0cd205bc0ac886d0b660f243af82c3156911ce07c849d159a08844f585e900be04f4046871700c6021c32c86530daa184c209836f0c821e3c2ea86b512ce25c444e886d08e61a9458392230b9b01f44cd849f85061bfa239c473026e2874a14808b1cba01f44cd809d1506096c1c5802d0cf6091224ec6590ca6018c09e86d50442021c02f8613080e1aa424e85d10d911276354829f00be04f41108063010e196432986d50c2616ac07c84130fc2101c0e19085093a278c0388e692a660a3224ec1c31cba1acc2e984730676410a209c65d0cb21ebc18286a9210a104c3248a0688271aa43c9864913c50c160df8acd161e1e4c8428e65043e3efa07cc6590ca6018c09e86d50442021c02f8613080e07040e18373060a0d641a985cf0ba6055c1c383a3073a0e7c209849d140627cc4f58a0713c227544ee86430ffa0dbc31381af04b61acc7378e691c9a39f474082c301f1127620981c306e60c141a9839f07460f3c09e805f0442184c1ac81570266023403180870e2e19042f4836d02da21948ff849d093e2d445198a9328c6022c04780d51351127e35486b8893b2c3c50e8a8328c6022c04780d51335104e0e18373060a0d4c1ce83a3070e04f402f82210c260d640ab85cf02661974329808d0e76018c31f85e914ea276c5308a7714160dc4313946901da03ec536877d0aed0c161b986590ca6018c09e86d500be0884309808d0e2e19040e1878f0f5617541a883cf07420e7c1828a7513b629dc5058a5d0d6a259c8c1939f0dbe1ea2182c1c306e604f402f82210c2617541a8839f079e0e1c8ac85d10f1e194c072865900c61b5404384070c82104c24e86b313d62c2c55a8a8303620db4319807d0ffa096c4b9899b25020364182803f149112763218071005a2ad40f18a828827070c1b9813d00be088430985d506a20f3c2e885cd0f1e194c046832d0cb2018c36a80870e2e0a7c32085e90826190c1b6922310da25c424e86b51615127635386a90939104e0e081c308e639a47268e7d1d021a04146950f1ced088632e813d00be023438b80630bd219640e1837d0c1e18140bb817f01b608841a8835907461eb2110c65908c6194c36a84070cba1ed41108ad514c62b3441e84730d6639f42e28e888443197428c86590ca61b54203822114ea1eec24f42218cb2194c36a84630cba14642038413093e088435984bf8c8e2c12209c3650cb2118c32e85190ca6101c0e08a6714de26d4535891f129a1e542c583ef0f8e29944b3896d11f62434292850714da1a0433d895b082629a430b84db08a212fa046c13d00c6017c2f486530cb2070c0df808d06fa183c302817702fe036c15f86d5079a0c04191831f06a219d453a8a6f136a29ac5318a730f2a162c1b287578e3224ca33ac6590cba1ed423185190ca6101c0e081bf0eae127c3dd8675044225b4359885315fe2c144e18a49123e251c2c581f902451eee32c8463037e2c2c5a186b3043e251a24fc65908c63974732849f16162d0c4a6879f88da396224fc6a9093d1d5e3298407159a20f43b686b31d0919d632c846306c21e7c11086b30f92127e3ca8b048443196423181bf043e1aa44a38b04811b06fc0e1813d00c6017c320865d0ca619640728321057e0f541b9808d0f6a180404386d5044229d45958b0b0eae1a9c24ec6ff169108860318659038606fc02f80e506420afc1b9865d027a02343da8601010e1754110835d07aa0f2c32085e9093a25c4436922702da01f433a8071159a266c09b80d9093e287233ac64114c6263c09b80d91416127e09281a6893b19643298063027a070c0df805f01ca0c8415f83730cba02343da86010daa1e3c11083d50c8218cc24e87bf14cd127632086a90d4a1bfc583408d844202340e181bf00be039419082bf06e60d741ea83cb027a018c3298675233e127c203849d1686057c5378ad50ffa20bc4d180650f3f39744058e648ceb08840d8808d038606fc02f80e506420afc1b9835d07aa0f2c09e80630c7e17a432e8675277618045a1815f14de2c9456a87fd10b6016c1598081244621bc3cf8a2b026e3dac7ba8f710a461eec7c2479f8c8218fc2f481a70352027c092810908362c5c598844d0f3e2bba42dc7fd038206fc41789a300ca0994730885b026e28ac0d38125020e085455f8a5307120c1449a485b9c72148c71d482f836219042f481c10386) (q (ReplayFast.packedGroup 6 0x70c0bf837504361a84229878f0f5a016c04183a306a204cc0ad81810e2607d44f78a0313d6114430b836b240907d60c0805f0c12181c09e85e906d205bc435886d11ea25c43198b0b163a114426d84808303017c30586090bfe04f42f48b4313f60dac9e8412d8cb2017c5d6860b0c1217fc035865d038606fc0af87b5025a2b540fa8fad06763d2a02fc05f0c22060210cc1bf0669060632e805f0ca61d0c0358659037e3eec3d480eb02ee060430786051e96114c20384630a321b547d78fb30a3e3ed209ec06b00be194c32c81bf0cd204f430786050c162a7420384631f5e11b47d9413d80be03ac3ca805f0bfe04f431c41f5838606fc7e094211ea904f602f860b13be181c2ff8aab0ca619640fa86a1027a1b520fac05f0c16277c3038a9d00d606fc0bf8a5f010e1aa40388e4282ff06fc11b8375043104b632e8659037e057c3da894680d701ac0bf812d0d42017c3298659037e1834301860903ea2a742318407046e297c10f847280d705fc02f82a900d62a72154c05f02fe2aac09686a1037e1a8c3548aa714be09f411b823507020dd431c85ff0f5105fe0bf812d00be197432982a70d821e5415485410e861ea41188e608a831e5415486c102fe0a8c153812d0c8217a428e860b07ae1504297905520f2004c2368c6728322c2c6a389ea8d83017c360817f054e017c32c82a90f762eb43d047bb80be197432994bd20dd1ea602f8c2e8f43118c30280ea8f3f0e8c3fb479580be1b0630486118c2203aa154c05f00d7183c03542318d42087c23886c683eb06fc308808701060e0c0fa4219810607d613d823482ff070ca77802c825b017c32086530cb2070c016866902fe2eb430386090c1617fc2a083d70a5e038c36082a7208640fc81d90410d9a1b5413e81f50b8216fc7b1904b02be056c0db85d3064a04b4041931f1bde027c0fc8a4d08a229220fac6590ca61b54366827d05520a9c01681c313f62d0c582871b08de2d04729868b065208c45298d3d03ea0862360d06f20aa41e43ca908f0b7e2c1423786c08f2b196432990810daa1b3413e802d0cba070c3da87ad06ea174c1d1849d01de0d4409681331bf607e403146c193f60fcc5a1417f8cd2017c32e86530cb2070c075817f0302183c30884530e861b5482182a7210119a602f86530cb219a4075817f0302183c302861108a62a7420384630daa1b22334c05f0ca6196430386090c1617fc54e89df0c7204f452f86d5010e192231ccaa513be2aac32e865915321ed40af87a0827b197432c81c306ea086c3d683a3027916de0df82790b6d174e0df85b786ea08ca24ec325010e020c13c803f2329088e187892b0e36088a249c383037e1b0419ac27d0469088627286f4827b0d44099813c8437070c4304219870e24d20fbc1c104e2093a09ec05f153a2aac1b885e90f1e0d1c35e863314be25c4229886d00b605ba046d395151901ae30380ea80c7296435c89d880bf088403586010cb2023403194bf03860dcc09e865d0f5a0e8c1a8815b00be079c9bc40f9804603fa031c06b0c0208841fa849300c607dc10c83350f2a27ec07c8137109628aa07cc06b0c02124c10c83350f2a08844fd821b07ea057c07c808d0e2e127435086b8893b016c0df8412866b0864110806b0c0203e41fa821b0926018c0fb805b02be19749dd81bf15aa278c19a86130922104e3348f4a866b2b5409c884b08890866110806b0c0203e41fa821b02be19749dd8f75093a17a407c849306de023438b87c712e60884035860107ea057c10d8f750ffa0a7c0e181bf005a358c8258fbf066a003c10c841283ef057c5038b450f422b82031c493044201ac30083f500c61e4c3c88ad480c703e4249836f0ffa086c110806b0c020fd40af865d277604f402f808d0e2e018c2f487c712ce25cc8c18f7503ee127656a89e300ca04e44cb84450cb241f42e0824708ca41ca0fbc65d0ca61cec32c81bf071e00b46b18fbf0432087c24e9281210a07dc367868b14a512761c7861928c1124e110806b0c020fd40af813d14062b745a1813f09262d443cb8f74892704f402f8b2b00d618045a1822107ea057c32e93bb15ba280c09f8f6b0a0e2cdc07c821b00ca26a402d8653011a1cec320863f0eba4f343fa85b30aee0f3c087812501b1086e110806b0c020fd40af80f90cba4eec09e805f0ca6023439d863f0bd2086c5018b2b15ba2d0c1b6813f02de3dac24e88650b6e141c3cb91ff166e2d443ae85770fea16cc0768387032e28ca10dc21b044201ac30083f50cba4eec4f189fb0f2a12747328493093f54fc83e449d844201ac30083f502be3dd210dc49d0ba60884035860107ea057c07c865d2776023438b80630c8218fc1f986a10d4a127c56a8a150272086c4fe86139ed216fc7b5449f8f2a2cfc51581370436127c04045d3893a01ac30085d30f2a1e4c4258b448ba70884035860107ea2b543c8884b15c1127607c836f011a1c5c2f493bc81f301ac3008221011a1c5c09e806314ea127407c45d1992e1ad21fac1c307e91276031813d14ea08844ed837100d61804537865d011a1c5c2f4865903861e3ca5f87ad0d6a0dcc1d1897106a221b431c815a81f3070c07c8a6307eb0dcc43040f994de276c3ca86b512e221b48f0406b844204f4031805f0c82194c32c84070c261b5407c806b14ce) (ReplayFast.packedGroup 6 0x2f1ea598188978b0ebc0d34b678c3e2d9a5ddc10703552d86140831901dd063e0c78b6117730e1407547c18d421bfa11cd25500ca1f020c5c239031608ca5dbc7fd071a4cc25d8c4eb17090f1626e83c48e7f189c04a86e90e7d252619282148f0704d404a83970f05137e26f931c898b137c37081351292131245dc7eb11761de20b7c5fd06e205ba5d7c3ad0fe92eae36694af0da12e9ea31920128952e962cb814290a70e740e2483b87d60f945db80ea8787512c924856c824320ec40e8853122e0f0c09044e58ff61b7c27291b2974306c42fe935f0c652e7e2c383ef23112e761c283f89737110c8b44b9780ce44e25cac78102852e4e1ea83cb0fee1f4c37f4b8d8f0a050a5c4c38d03312e1e35f86fe8e6b1cd446244af8c1a1afc97c84ae83b30f4c0ec4b85811e2e0e12f80b88e3b03c418381208b13162438e4b7b835e13840488b7a96fb141c30a94d296f718949034b798c9a47ca5bbc1370c421f8a194c3290b4e04c2213c75b11b6109a5b9c3a103552dc608381a6876f0edc1d9945c96db181c5b5c4f702852da62d383290f192d9e3a987ea96cb139437843c58c3a0f125b1c75d25552d7631080fb28d115b6276856c96b33ec482f821f1cad2d562cd81428da713ac18693808803119c35483ef0da6100473741d987aa0dfc1c181d904292b961218ed895c70dcc1cf80ee80570b9c01542fd85fa043a4fec4f5174925de00680111b45251e3a98a8a8f17168c2788142864f24f40a142a5854a017c32983270f16251c0a14903913a240c4c14973a0660a9c801494d8386253496f8dca92db2a1c58c86df163d25ae0e18edb051207d24b3c65908ca070c58b88e51db525360e081c3120e0b5c702493195720774543485b90b626ea152c2a51261249612780a891bf0d7c1b58adc8f0748040cd42a58f060c9c3298925054a230e2808694854b0ca4191832711220a9418e8a9711be07041ec83cd118524961948323064e2244152831d152e237c0e083d9079a13fc461c24f13262a7c0e08a79015207740498db09123011427f804a8f0f26dc01889908f070ca419388df07b20f340e0824f063a1e1c3c1802c911b024c3b147879376223401884ff13291e0e42d81dd006e00c453f84ff13210a9646f87870382070c0df83cd11221e0c3fc88c303ba07041ec83cd054a093c54a492395824d744ca48c3863a0a9456448919bbe37a41538dcc854b1fec3c381bf0386237c0e0831d06520c041ec83cd049e24e44488a87157227141c8825d03ba06cc6ef8de9054a230a448c7fb11be1e1c02f831d06520f4c37486dd136e29ec54783950a021a2437b899114fe1f7c2c78a9306d6224246fc78700be07040e181bf064e0c8c18e832907b20f3451f88df0f06248c526892503a2093c3fc8a3b14b61ba449ccdd51272380a491c923064e194c4a3892a9247237c1918327147e1e1c18e83290b32168c0258922928f13c449ec4f30d2924e61538e1e926b26340228a4d136629040878a09014e03c40488dae924726cc0e181bf0226220c6dc8dbd054e372246fc783064e0ca44d989311246293418e8a410ca607041ec83cd049e1fe451d8a5b0dd224d434a8a450a02237a49aca3b149a070432c81c309fe13dc21a898d015211840498edb1d7e0b4477d4925936629040e181bf079a044c5288883124a1d4c3fc8a5a92631e2c495492f85a224b6795854f1e5924ae02f8142924b3cc478582a71e8d248e27a84f1123f2634486c0331489241e16982cf1bd5241657384ff1339240e01a89c091e7119c3298659037e085c0e380690d52021436a8e42860b299c1828b0a91cb2afc552828915a9237e019898c91bb0cec6ff48b7949a29142058a50913b00c401b89988b17162c2c78ae88a63194c2984893826e3c02447ca3b038e2972446ca41006e2ac2441ca4101ea2942440ca69081629b2434c869157a03c4513486981e603d4509486793ce27dc20589ee90c30f34127485f9e223c5c2a78f1290b726cc0ee89b6909707040e1952a8d5f065c35787ea907b200413588be8eef18843138b3a8e3b1c741878776905f154487b46438c863cf240dc681213d20560e18359073e1422405c1c104a11c4e32e87128f9710d40a147bf8cba14ac28b47bb8d0241923d4c31b07520bda3d0c02d150e02b41218ed68f2b1a0401647138b3a165c28b46c18382070c0889337022d19a63408f3c8c8707043408f168c73070478b86118cf63d12307c4e70bf202dc3e489691071182e02f865f010603740b991988b9b196424484610a8313d4041453f969a2cac38e8aaa8a5f2b5409c84448a5b194c27b88928a3f04bc07243378ca616941928896866b044c0df8b291642271c55d80f50a590aa613c9194827b2c6c2058af2825b2dec0d4406b86f20d4a02fc6530cb206fc035805f0c0e18243058bad025a04f404386d50a3e0cd45858a7500e2390c15483368a3f196402f86090ca6181c096813d0daa182c0438bad00d606fc4f589db0c86390c29f866e866b196402f86090ca6181c096813d0daa182c0438bad00d619040df83351f663edc23886c70d4a1734583433580be181c096813d0c16021c03581bf1c790aa629f805e83eb2b843748a7c825b017c297812c830316cc1d7856f034d04f632c805f175a182c30486070bfe04f432085e90cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c20c487f880e100c27883d6909302f4372484784e60e949b6484582e602023e7c7cd0f9e12aa421c0a71a0e02a203bc82b220e01dc1fe816328f51b1610f84710d8920d64bd89150ab911f62f9847c9063209c63983611909209e1b7836b06ca31c2412c63f26b5208e27588c4901b102c0488eec88fb138c23e46b98e3e1ae23d9c61f0e191e663cc87b30bea17dc60747b38f32302c2fe8c988f3317cc2fc85fb182911f61f7847c8e7f0d1c3d7473193d20fcc57b4723806a00dc4c2469f836a24a2304c72f0c121512306c60d0d3d1c363fd91b285fb0dfc17e469f8d7e1292336c7fb0b95199e5568a9f1422174453c4607911e071c5058a7714d217461cb873e8233046448f89348b9f282ca21898e8b97138c2f98b9e8ad71fec8c245158be6161c48b88f5090512b61218e90891f248439144318ff60e3c9d6868485ff1e9ca1342fd86461cc415f42eb87361faa174c5d102dd0b663c58460857319142ba423989f2050a113c681005a1982100c69f2706123c89484f1044d0756381866b2a3d0736381869b03a906f63cf876882030dcc61f8bdf020105261588344822b099411c4101a8aa03ba07cc2e92395026627884ff014d00ee26484608047008c3828d43296600ec02ccbc1028500ee0008d4d0e0a350c011803b0a2a16ac8e184b1036206bc2e585cf1a92342c02c84572826052201dc7051a8600046a6802300761c2c07c403ba966470c0de939d29d6172c19c40398cce1eca011c7051a8600046a6856b01f10066092810e800321140008d3f0862006467d80011a7e06cc0da81af007632bc00b81150832105c2a384b10202008c4238843226220d44118d11001600e40f981ef03da258c11f81cd01322d5c0518ce2822b347c00c8cfb007632bc00b80011a7e06cc0da81af022a44c4688800b03f200e441388490cd9045601d8caf003233ec97f80238a3a005c0d981af004503fe17f848d082d00ee00086071a7d008e89681008033000469f811525590006000802d114900060118caf0076356c07f8d110366003400c81b503f200e4412887f18060a7c00082010a3a19fc6af82b58ca2531a07fc68101fd00ee0118caf0032000400681b3036a148c1008d112406350c21094150075080600c800d036606d40fc8039104a233c1fd841d08422ef2000c00119f61c1408a8d42839b13d461241158ae203e66af86771aa5008e0008cfb02ba008c6a180f90a3a148c6ad8115024a03a415d82b905f903e60008cfb02ba47d42a380231a86142c47f9107039a3444100868101f108061008114839b004c0008cfb024a008c6a183fb083a012c10681158d02347a011c023000233ec0ae8125021e049421e8d01008e012c04f82470422084c16c819f05d5008e0118d11000233ec0ae8d5b0a462dd42a3850b287623fc20e887d024a043c023804b03e608446808c03013e091c14f834105b103e60f78d1e8047000408a8cfa8003008c68881bf171e03e40068caf0002008c68881b3035e1544080917f120249d43cc8d5a81f3008c68880f9195e12b407fd2031a8503e60118d11037e0ad46a48989171e06cc0d780250aa220348bf8100804706cc0d780f9195e057407f8d43004a1544080917f120249d46ad802318ee35240818d3702830adca2c40ff81f232bc0118c7722ae35240e181031a6d03e600981b3036a06bc00b80f910fe12b46a181411a3e07e401c81cd104e0a7c42480ff10620b041678d5f17f634da256c017036606d40d785510842040401d882310850506009801701f2240446780ed0a0a06cc0da81af193e356c25681011086208c01c803b03e610740f784190cca1a5c3b08140895b005c0d981b50a8e154c20c8d5f083a12b401d82c1104e212472740f9802e004c0d981b5035e20948bf803b0202107421085471779008e00981b3035e057463b80231312203440b917f1212235c07c810110620b3c2a88d5f1a6e350c3868c9f05320adc6ad4989836206d402b805900a6338c6858ccb017a05cc4c48987000d31de0ae8c491a3d0ad60ae82b52766347a15ac15d020634dc15a82990e1a19fc6af4c758efa1512637d02d17be03ba635c24b28612b8e57183ab02b131a68f580d718cf13ec3684c658b8617148344beb8cfa41ea5dfc05728091046208850708ad0abe38682af177e0ba45f5829d15c607c245cc56b0a36145c3acd4b30bfe08ac0a1433f86be0a243ac88b9067d318e13183670791317e05b9373171110162d285a10c8a18fc20284a698bb04e40b64c5b84ca17f411c4c59873e07121aac37306a9315e3fe84db22bd314e3d1919098a313bc0a142ad8e3e0ab49294c4b8b461e32454c69726aa1a4a303c66716ea4be491e8d010b2a181c24c814281fb212445480fc988f1df438094c70c121cf2621c59f24cd30f61f292c8985f11bc88441eb849207aa616c3cb07aa09323d9d2ad0f6610c42464c298e16146428b85cb0ac2050a613c3e5000e194c1159196984b02846134c2384e608541e6824c983f12e423791c898370c5c17b829387960afa148c29105264bba606c27f01a10b8e15282e30ed53026201919709de0f5a176d43105da0eac0874c078892011a600cc8301d12ffe23694c297ef056c5b9815e97df0f541ec82be97c710840fc91ec97bb14d499d4bcba692039201ec03d0a31) (q (ReplayFast.packedGroup 6 0x78602f86590cba1eb48c8876f054a1ebc1ce89cb0222169c15e8c5101da1d1c0e18b3b146e2d4458f8621035e1ff4325835103f60f541ae837306ee29dc5568a070bfa11dc57c84f703c206e452d830b038e1abc1568b2f07fe52b42a246af8d4a1a245a544778b02102c26e84768c971ff402f8c51163e05540d68143140e2be426c85fd0b02102c23bd50911410af632e876f23220a9432c87af073a272c07687ad0e8e070c3c788ff057a0f541a8813302aa192c23b85d714ee281c35e8b508c97287458785d78eee0e6c35742bd857a194c32c9191054a19743d787ad0ede0e7447f86d5139604442d3805f0382192c1aa824f0bae24fc47a878b08061df44f6c54501d523ce35386a91691175e32e876f0cb21ebc1ce82bd0382093c1aa9191054a192c3d688ff139604442d3878f0bae23cc0dc496d89ea012247ac96d26c61ba43708b4a899b2c4c51084cd163d23ce04380ed054a1d1c3be84a3232a23cc27a80ad01a123cea5984d9014a135c33389ed0f8627d447a88f30dd22c4c51084cd8b021332479ca5b14ee2d4447989aa93db28745878a830ba22bf247ac0a509ae199c0e181bf13ea27b4755873192ba3b1a15ec6530cb24644152865d0f5e1eb43b7839d11fe1b544e581110b4e03b43a381c103861e3c15e873111ea175c2ed81b906a252cc1ea837306ee021c29984a3232a093c4f480a513ea135c4f689f093eb28ec53c8a5d132223cc54949ed93da023c0498a2093e33bdc715847b1dcd27b64c589ab0ba224124f4c0af09ea13fc4828a1915f2174453f49d7838606fc63648f58ca623d42018407087e0f5a47ac65d295a464432c865d0f5e1dbc1ce82a513961eb408885a700be151447a837306ee03aa47ac2a5038606fc15f89e88e630a9432e86530cb2070c0df83ed143a299c585877706de23d438b868f18da1cc215ec65d295a0af223bca0b14661af44ea42bd883a106432984030cb24644152865d0f5e1eb43b7839d11fe1b544e581110b4e03b43a3805f0382070c0df878f057a15142ed81b90946037406f8351010e0f541ae824f232a1cc434a84f30cce24e4829842121b611ec72b42bda32219743b782a50cb21ebc1ce89cb0222169c329841d08061eb447f86d50e8e1e3c28b89d70d2a211c4f6864b232a1e6401f905308ee2c1c27482bc88ef0fbc23b8b2f07322a224f6c1c3037e0f545f789e986a2055407549d780be24fc37e8142927f017c32c81b7258a11842f049218b0e160459048ff838607ec1ba815508a608bc0bf48f583862c3c585839b273e25e44bf896910f21ad40cb89eb0266208e1bb83508f8717e42fd8a028e6328745878a49153a299c0d7877707360c2c131856a857b2bfc50e82bd161d14be297813f026e28aa23bc4e307de2c844cf8a23164e2cbc2c081b50c420bac3d9897d08ee1b5c35b47239616299c62d89ea83ab20043ff8b46809b1c0c33587cd0e760754026869b0cd61c0c3c286f711e919b61d6839f0f5d19864908eba8bd318943c145278742055c0d444c587220e5464041d58f9a19ac381873b03aa24fc29384c48b9707743708ebe8a4f1e143e6869b0cd627c436644c58e0619ac3e6873b0f0a1a6c02686610f9a1a6c33586cd00be2dac34a444d881613121f9c39d05ed0fae1d780ac87cb187447f43239b62379c25d8de2857b161c26641e7830a151c43480fb1375076e50389dd0ba227ba0e9c63f0c8a129a0e6c7fb00db189c2e5404d8e061f340ea866b0e760c8c49f83eb07ce0dec35087170f1e079c3c2806d0d8609f4345868901de073411981d307460e841aa8c3f073e01342b981da809b0af42a3811700990af65128a35143e286c2c383ef0a4d01360268a81148e2bec559875303ba03ec78b404d8c4206bc0268b2d16a619b4586404d8b0218840d7805b07e60af454289ed14962adc06d80790e46077407d804d1b750af63fe84e30bf223144b487c283b728a45818b3916462bb459e81af0c4e076a0e9c1d5127e0dec036827d0e061f34335873b06460734119805b01de0e1c34486f70d861e140f383eb07ce1a6c35087170f1e1ed43d792ef289215cc9bc8b8d0bd2181439881d314522c0c59c8b23162a06bc31281db8ffa172a0e9c7310b02074c4eb81af13d1074e1f98adf158e28d41b1813716b9073615e81d482cf06d42c0882280db1c0c3e681d50cd61cec191893f07ca0fa434d86cd00da074c0ed81670d2a13dc2538601297e0e8c0e6406d8f9a1a6c33586cd0e061cec3c281e707ca0fa449f81d5064611344fa8695089201b411784a70c02514a036c7030cd61f3439d869b0d9a075449f878506f60f3c03649f5927e1f3434d866b0d9a1c0c39d878513e20752226c69b0d9a113434a89f1856645ba226c3e507ce13dc22649e993ea28144fc89e913e21ff42fa87c30c3a13749af498984ee4c224c2c5990ae924fe618869b0cd61f3436784f90e061cec0f3878508aa514a49ac55305ae2af2490ce9d1d663a3c0018eb4923f24fc5af8b57012a2d6a293c5f50a4e474c3e149018ede1d2247fc4dd174123d60a1805f0cc1236627c84558c02050a017c02f0b220d0e909811e83d70b9c0ce8c41068611541a480ef03d6092413f80a4868705d41a181588823205c46c88ed08222f52177c5c1294d0b8617782e101dd233e3af941a914b) (ReplayFast.packedGroup 6 0x272c09985c701da534448e417182ca28dc513861f016607848c882a50cba1dbc3a38659038605c43db8379073a0d444e5815b03ff037408841718b3e1fec0e181bf05fa284402f878f0f4e31442228143143a0e3c1af84f309ea1fac517898b12f2260413681b5226e4a040b8830d13aa03744d7416581664644152865d0ede017c0b283a5139604442d3878b028613cc15286530d2a128c139919483b30704264825082cb02cc8c881e1054a19743b7805f0ca607040b283cb139604442d3878b028613cc34a812503b105963bb80b303c24644152865d0ede1d1c0e1878f077207fc3d3839d06a2272c077813302b603b4088820f0bae2d1454a8a5b072e09fc0cb80a510e6135c48d844f0b9217ac0b241ff877246440f080b30eee06bc152874700be194c32c81bf0f1e1e2c20c87810286314426c84f309ea100c05284d7089e502c30483df0efa1f7c35086d104f208cc154805b00521134175897912fa23c440e86d709d207fc5448b85133d13a65838927150511365a58af9161e2cbc4008514886315fc4908aea87ff17dc2f989ea87bf1ddc0d78a4314b6294451d8a45149e2954524838d0b0217cc27243b98166464402f83b909e62e521dcc0b32322017c3c5826b83e61b8a107c0b32322017c452416581ba2cba03fc6cb00fe08da059c1c3037e46440f082fd054a19743b7874700be19643c7841b01661edc2328379073a0d444e5813301da04442d38143041e02b40b28667035e1ddc2eb8b1f152a3b6c1cb8095032e47fc43c826b14b60c2c1dc849314ee181c66e8c6287730c2c58f8a95012a0e5c0df88f50c620a8c757426b873a03bc12c81bf10a62d8453b88f506ce33d41dc8eae82cb02b432c839d139603b407784650836070c0df8a2b144e28dc5108a110c2a283c0b28edb07321ba4504885316c209fc5058a2f13160d9c0da8093145a0a84757420f83820f7c053825082cb288451b84d904b207040df80ad141e0e6437487eb12fa207436b81651316024c05c8eaf03b707e475f4165850627a44018a2e8167106c0e181bf2322078417e865d0ede1d1c3c787a703b60e1c1e583cf05e20e9405680b3088a289c51b8a211422283c30f87eb0dd225f436b81651412097421887051af905963458135145d02ce152877701664654014868f0d1623d410782eb12f625f446d86d704d62a1c5738b1909d20592135c2bd151629fc2c084dd0851083e3bb8b3b163e2a5457c8b4b012a1132059c777035e070c0df82fd041e2cec5708b1f155a296c54a835f0616097404a826b0d0a4a041e491ff11c220fc5c4819b026604dc0798a0713a652e419480dd00b600a459780b3135601045ce8af90c8e2c3a135c1c119c219ec67a420f835e1fec1759183041e0af413543b9854222fa135ca791476192c1358263151e124c52e42bd812a1ba4769420f959e2a7c5268a8704ba1a120edc1e10f4e070c0df919105fa0a9432e876f0e8e07043c789cb01da0af41dc81af0eee0ffc10787fb07360bac4bf918310f2066c045825103b6199c1c280ef04b2192c2e88acf0d0a2932325ca7d0d0a28ea107c747037e2b8458f8aad140e296c1c6835f070a0c2c3188493041e2a540568607012a3aaa318cb1f035e07045a5883d23fe066c045809504a22a521ffc3b903c24644152865d0ede1e3c1ff8b1f140e0e140778b6104e623d454a80ad0c5b025476943ff8eee19743b782a5139603b43a3805f07360bac4be897f0dae21e40cd808b2356076c1c280ef16c2096413f88f50efa1f7c35086ef134a024458c43b9838606fc8c881e105fa0a9432e876f0e8e1e3c2228a27146e27545108a11071e187c1c287eb01de460c1dc8a0916c209cc13f80ad11ea283c4c580931da50ee612c87fb071e1a140da83b913160a0c51742bd8cba1dbc8c882a51396044407681e10f4e070c0df82fd0e8e1e3c0b181b1057a0ffc3fd862d0c3e18c43578445071e1fac8c1864b01d51abe3a381c10f1e0e6c175813712fe2b3c43c85d1033629f404582508c97037c347868914222824517826b0d0918c63c7874701da18b430f82bd0836175c2228363071e1fac4bc9137094605b42fd85f7143a469451143ff8e8e07843d3865d0ede464415289cb01da1e3c15e81110b4e0ffc51b44cd8c6251a21ffc7a715c204dc1c683630cba1dbc8c882a5139603b459d8621035a2c3c2fd9468857b0af459d8a3715c22c7c57c8621071a04dc2058581032e157448a8874857b133431682bd15960ffc50c462d944e2b4c1ffc1370bad0af62c082bd088a28841c7840b106a1faa15ec5810bae0bac09b897b159e2454205855c83c34644152865d0ede1d1c02f86590f1e1ebc3d6839d139603b408885a7057a31440f08629035a133431683ff15ea2cdc5198b1d0b02102c41a82ea8c5b27544fb84cd10ce279c1758581106918a60e181551045133631484cc87ff078402f86590cba1eb48c8876f054a1ebc1ce89cb0222169c15e8c510e8e1e3c2fe81ad07fe1336316861f0c46133457543ffa322196432e87af0f5a1dbc1ce82a5139604442d382bd00be31440d685fd06e206c40f087fb01da1d1c0e1878f055a175c1cd82eb12f225fc4b488790f92066c099835103f60f5404586a10ca607040df9395258e195434a85d1011e085401f899c855b289c51084771431))) (q (ReplayFast.packedGroup 6 0x7043a883b58cd23c5a19ac31313761ad4561831502521614509862103722ac432986970d220a040f980b30c8e079c08b81bf066a2ae4a0f8a7b0ff213541cb83cd011645f40cd8029076a21d219ac315038606fc20584dd1e563c1440f82a71842002c3e241b98d6a02cc18986470252079c08b805f0f1e06e438287a30f56050c2be859d1736112c19a89bb15862aec5628aaf062a0d942fa8756866b1974329873b0382217c0e18803129a1d2c41a8b29066a2cac3a881f90e363cf45f38f36906b200c794852305a23cda3a5cf2f05a23d1a382c1290626079c0e080b30c8e045c0dc885f0d6a017c32c81c30e960d6c231859d1736112c23387051006210428389cd106a2d02420cb29138e20d63a88309005d1c160e0885f037e2afc55d80e90a0e0a7c7838f391e661c146e1474b8382217c0e18639125a0b4455f84cf0e95200e7a082d11e591d2e0e0885f00be06fc55c81430b3a2e6c2258abb01d2141c14f8f071e7e3ce47998dc308a21c160098be28d3f070434f46b580be199e33381428d3f093c1288275014d199e152864b838606fc2cf87851801191e02f85b98cba2e543b541b9a5ae1c4c0dc41e783ce21a44d7431380be0c4c1528319062e0c6c0a1865323021a5a251ca0f01e626da189c0b30752017c32981c103860bd417b81110ebe050c2d281fd825604e619b86968253017c09c81fd0252050a0fec0b30272045c0e081c30752044418d82f70ebe2cd43a384a303fa13a4189919489d3194c34b84fd277d0c4e1ea8a8b144e194c32c8b6104fe09e459989a1014a29b4296808f16021b4404286a700d238a20fec4d903820944423824f04ea022c04c8a5104b2268457583131082163401a868103f90cf60e1833d0059128e251813884830704325824e841f09445454139944e02cc02f865d0f1e04e456985b909d21fc44e58abd0ed6191c07889c90b4e0ca40a1820f048200b2163c0c501490906513838d035e070c1638241019e192c0528a8b067b16f476342418386411469d81c11a7a093c1ae8a8b067a0904953464b819e0704128827301320122323c1c31e32197427485b901661fc44e5876b157a04e45698a27038606fc3c7828915460bf459b864b026e00b44fb82c30c8d192e0e181bf0cba13a42dc80b30fe2272c3b5813915a62af41448aa305fa2cdc513878f005a3bfc16181590c8f06bc0e181bf06fa0afc07780e10e2e096459085f5176d13a609c80b30382070c3c782fb157a192c59a86470f4613a43338685805a0b4479246678f1e04e43258b350166191c3d184e903860704798867f1e1d13a65698b3706ca070c0e082fb157a289c32e865301e227245b487170cce13a459087430bea036c3e389f712e204dc4ab46678386070417d820f1579191e0e181c105f62af45698a271662058432386850d3d192e0e181c105f62af42dc813915a6289c05986670c961e8c59881610c8e1a160a28f5e8c971dc40e181c105f62af4569865d0ca62cdc3428aa30e7a0a2438d864a8d0b2cdc51381c303820bec55e80f113921dc4569865d0ca6037c3578b210e7605644fb8719026e3d7c7be46678ee216e409c8ad3144e02cc0e1869f0f46199c34286af02b2224c4fb4685966e1dc432e865303861a1455146678386070417d8abd15a6289c1448aa30d5e05644fb81370ccd1abe32e8653038606fc1be91ef057d1a7e0e181c105f62af45698a271662058432381450ccf3bf41688f028b73289c09c8ad3071a06bc32983cd07b20c041528b350cce27242dc8aa3062e0c7c4348a510d5e1a7c1b0836514da2cdc24986928d5f070412e824f15151a7e2c887ff1b4116e633389c9054a2cd43ff83d9079a289c09c8ad3071a07040e1835f0d3e0bec18c874714a2093c545825d0b711a7e14f866713920a9459a813915a602cc32e865303862af4434876b0512191c3d18b370d0b1cf476e4667854a2cd409c8ad30166197432981c103860c6c1908abd0ed62a8c14486470f462cdc39e871b1e5e192e80282d72155191e5698a270382070c5988161028a3dfc78082d71eb118c60e1837301b62dfa09cc631144e02cc1d187ab166204e43d28b370bde07040e1878f0c8e192c59a8667157a08f417a835506020c6c55189c906d616444994667805a19740e182c1059e0b5c3b590488c9700b432e865303860a944e58abd10d20b3c4e48f63208e056c06d80dd0e85191e0168631144e02cc1d187ab166204e43d28b3700be197432981c30c8e2af443482cf05ae27247b19049068e1dac15285a7065203bc0a1844904221bf434a46478382070c17d823d0ebe0d5459a871b154518c6a81802c8273070c099813906a20ddc4fb4607952a1d2c54845d795c21d2c56d45d18e961d4456445c7969e1d4c56145378382070c79582d7200105c620c85a302e113a638b872f0e66037459b8aa313ee0c0c1b588b30d6904a60948110889b07040e18e931d650fce18f89d687bf03744f043b98d02401a175c0dd02b502ce0598748841f0b3c01641e1851241220b8c05f0a6d05960e081c307e502ce32e878f0e8e1dbc8c882a503c202cc0b28a27146e187c3fd8171144615fc10787a7088a0e3c3f5897f0f02017c6288143143a136427a85f30d3e262a107c57f146e187c32e865903861e3c3db8a2b06f20e741a885eb0a0e) (q (ReplayFast.packedGroup 6 0x90416384cd008600fc34582578a7a283c50c898b145e160412b8a210dc2102c0498eea84af200412f81b509b2070432c878f09de135c50e94ab0f461eac51984450bf21a8c1b287c912de25c440e86d7125202e45b2855504ad14f626c8659035e188407d8a7b15822ac44ca88010b02023c5d88837103a23ec48b853d157213bc26b8ab5295617e43d18ac48a7b1b841e244cd858e00a426c85890766133407d8a7b158214f40248ab109ea160455c8429127604d229ec4ff09e2265455c808f0dc20f0a266c1c10cb2284c50781dd0dc613fc27884f713162884230888c8767140427e8048844707fc0dc80b30cba088c266853d03fe0c4c0dc94b30c8a04a40e081c305f6079c2748325026200a4021803f076603ec55889950b6213cc4068ab88b63194c34843b38766194c5098a3114320c2434884d909e628842d7c40b0e8913360ff81b9099a02ca2c4ca4101f62822266c2ad075a133229ec1ff062606e4a5981c1076a07fc0dc80b30cba088e3f88222899b19740e081c30ff2093c11e876a855b029427a80ac84471dac4e5831909d107fe18981b92966136409480b30cba070432c81c30f1e03b408b811107520c6c17b875f03fe146c15687b5044618c43fe84cd14562d0455281af0c42160c9e7830f0e36256442b892913f617d406e8b24899b13640e086150bde13342c485830afe0ecc29e809909fe219412889a723fe510c5484589835e17bc30a87fd0c7a231c5be886f231a14f49e78aa101ba277c1b88c5c8a7b17bc5948aa906d6037462e8a00899b28c4508858306d64f3c38d8950855b0ea4329878f0f4a1e2415643978be217b44f542ad8a5a058432c94ab09b21a7c05682ad0a0213f42498085072e28ac58b8aef13462c14537840b012201a47134397815a1d2c1cb8a31143a2864510898b0ffe17b40da8476872f0ecc1cb87ff15b604f40a28d0e855b1d2c0b086592956136426684ff055a160c5a08a3115b62a4458d8b09168e051422886e11f250ab60ea8161055a02b41cb8a1d144228bc4c58a0f08a214de37080931de513360ea80ad0e9605841d982ad072e287450c8a21145e283c2f684510dc2361c23b4397835e0e5c5678afd028a0e342f69376872f06bc1cb8a7d1506051444a43b38b0616045794397835e0e5c04a9207187216c42d78eee855b28ac58b8b3f0f062a32111c64509b2197432986590f6a2d0c5a686310c2a1ffc2c1873d044613bc27c869f0765088e51981af00be194c58585ed16fa2cac2a2887f0d3e2c7429e8a9283ff02cc08b81c103860ea4088831b05ee1d7c076831303721364094805f0cb206fc3c787a30f5607fc2668755055a088c0b181590bc211840ec85cd09e613c427a87c5046e075429b8a3315ba2c2c5bb8a748a6f058c3cc85370c42288c50e8a191316282c03384008a6f06c431e8ba1104219542e786a90e550ab63aa864509b206b427784f909f61a7c3a581d5076614dc511898b0bea06d41564537835e1db429b8b270b122c623b6cae914fe2b9c4cc85f5072e2dea29bc1af0a6e2a2454385898bea11da29bc1af072e1e0c588899d0bea023c90343b394662c745a487831525088e3aa811702220c6c26c822314662cac5018b4d161606bc31085f30d5e1ffc4638aab231a1622111c755022e044418d8537076618843a58a3113aa287427986af145e284435182228767194c08b8111063603b426c805f0cb20ecc09985e10f1211821dfc4f10d210ece32e86530e7619640e181bf07661abc8b381590daa021c20989da876714dc1d981af077e28c45118a11279e1c644a847558b0615fc594474b8c42187451043b38ffa14dc31e88c7125220848c68971076628c49e78a108767065c1d9838d0eda1f1a29bc5f50bf22bfa266c05f099a178406e8158899b191402f865d0ca6196406f873d0a8a121443f846083ff02cc3d587a3022e07040e183a902220c6c17b875f01da0c4c0dc81290a0a502c9ec84cd0a6e07fc4ea8a03035e188450087ff09b2156c48888a10bf214b44f545378b06037450044cd81da52cc26c853706c61d2c3108137071a065c43a8915099a156a3a5c1b109b228c451987ff0b0617f4a69861d144213bc27984f509ae2874517898b01161a8c033935c8a6f06c450a8adb15ba18843ff85830bfa534a189c0b30382070c3a38313022e1ea408843138e8e06e4a598129016619740e081c305f61d2c282932725ae145c3d5831303ce155c06e87550a6e3ddc5098aaf026e27823aac2d314262abc4f081371ecd0c4e3a3875506251f16329865909de13cc36643138386070417d8a13155e0c4c55c941f09ea29ec4ca80a50ab3023c748431394260e340e085591d220254189455994261884045809903362ac443a8581081624542ac474b8e8e07040dc94b30f8a04a2189c09114f626541d6827584ea09320dcc1290cba0704189811703721d2c20c892b0b4e2f4c3b587570cfe1eea3e2c67f0ead1eee32e85a70ed607045e984190f761d5e42f8757202e154481347578aa6155c80742d785a20b5c496474b83721c1602f86858b4a050a19ac1c10386217c4978638837302cc02f81b9083210e45e341b98626191c09481e7022e0cd438283350626191c09481e7022e1a1435a81b90626191c09481e7022e070c7988f2b125a04f4a0584ce8e0b) (ReplayFast.packedGroup 6 0x5be32c82d90f5652ac32e85f50ed60a94111874701660ebca59878f0a9213bc27b84fb0d6e02a4a1484bd026606dc076825902de02042f8c2790dc505bea5984d9037e08dc3a584c3036217c43fe85fd02de29b45348a650c3a11da0b7c1bf16b201940b78e588be306fc11b872b163905be032816f10d621b440e8971016e18cc25a86a51631152632e851b054a52cc26c81bf02fe021c32485f113362c1c5808b0b13d62c1436388010d4a01f430a8b591d0215245d045f1854a021c32486592956197428d94b30be21a8c26b808b1042276c501826511e601a41b7860e8d470a9404386490cb252ac281868f149a2764529845100fa3962324d4b309fe13d43b68643097a044c01f8c0c8be326944d489871346263c35180711cb21af42e08e8085b319742fa876b044602cca59805f0ca619643c785f109fe13c427b82d90d9a020c41386490f13196432986cd037e08dc40689db13de2d6447980690f11203632c86530d9a06fc11b807d101a20d653a8b1d16b223cc3c4480d8cb2194c36681bf046e0704406808b04a250a409986bd14d2024c52e48278cb2194c36681bf010608dc4cd8b0715fa2c2c4f586c70d4a01f45ac87899cb212cc74145f18cba19643da8223296602cc0df878f0be213bc27a87c5010608dc3c4808b104e266c5838b0b13d61b1c352807d1cb9209e0df8083046e192441389db17c2280c0348802904f06fc11b882180fa203453a88f31cb920360df823700fa0dc44018a710d463972401c26511e6183a324c1bf046e26944d48987131e1a8c32447c780fa2022391c72313351ea64c7803313691e26a1485dd09ad17c632e85f50ed60a9411187470166194c32c85f109f61b343b684bd022603b43c18a5514a229245268a4513b2200430e87c3036211da3c1c1c1037e09fc01f82148edb52cc0df80c7018a03048ca82370c8517c6a5980b3075e088c35b80a9285204cc05994b3075e088c35b80a9097a044c09285f08eab02ec136825f151d1d2e0df89db10ce2d6235bc65303821964127825103ee09cc96a86cf0c8517c632e85f50ed60a9411180b3075e52cc26c86530cb2070c0df878f015250a431b80ef04b21b8c13c877d108a1b3c5f784c3036a0b2c39588270d6e17c44ed472b837e2cdc53a84ad15e91ade2fe816d10d621b440e86d712e21f2432a8093026a02dc0328a708c6f0a9432983d5232a1a52111c5f501660ebc32e84f309f2140427e8635015250a409984bd0dfa0b8c07781b70c6e1dac345817502be1e8c35b8a51131a29245268a4513b229642c081b50f86088a35bc0b30a0213cc1d785f50c6a02a4a1486fd097a0b8c077817509f2020c0df86b70e371bdc11b46378a0213cc1d7863501521d7c5dd863685c7197417146b78dee13e4280808503e617d405983af0c6a1bf427980a928524c9c099865309fa100ca59864509b2017c3c784c309d206d4152877d01de06dc2a2817502be1e8c3cc86b7006a2484391871b14da29a453a822313b51c6e27e84f3296613640df8b59022a219a35bc65d0ca6196453283ed13ce1af457a4643837e294451c8a4d095a291231bc50109fa011c8ca84e88c6b070413b824e8c6302a425e45f5a6f202ca2f8c0b300be197432c81bf0fbe2d6443381832976173e0a887b48b1329c43518a748a7b11cc71441ff83fe29945348a5d1102024c76541ff8ca6100c32c84610cba06fc5ac81ff07da102c57e41ff80d211cc0ff44c3837e26844c7899d133212b62058b58866b03d419a4429930e0ba44d44257956a2c1c566825715390c4e31a863704810b2e55c8b19159e2a7c12bc80104830e2419f42238c3a315a0ffce870a9e3a020dcc81d11fa1b5c05b84c308e21ada094c2cb2991046684f8551214d02ce32981c1038602cc09481b929660c4c0ff822302320bec32181e7065200a426684490d2a00fca0f82ad04ad046611182a503fe06e4a598129016607043f8875f0482046429e8429095a1566139824e895b13d427884ef09b2194c32c878f055a135ca5587a30f561b342568a2f143a28cc3518f20895b16242e784ad0ab229f2256c621035e3a440478a7f15062a4c2c083650959173e2ac8a8e8b1318840d7899b133226a44cb858106ca2694256c5f910021a8c9af87c888531a7c156842914422a1c58c880104c212b42ac899c895b2ae45438391035e06fc057827f120a45f40778581005200fc1ae89c50e3a0c1ca3244298d3e0ab426c81bf095a155427f827f22fa03bc014803f06ba162404a8a7b14fe26dc2c0842910b21c722c4ca13141e28bc4d7839104c21b840d98307226915562c48a0f0126262a256c1c10cb23a547478e99081612cc2568e9714fe13dc230453d837252cc0ff822301661fc43af8241023214f42aa8c4c8b13025404889908aab07fc11181b9296602cc3af82410fe20464329942c8a7b194c194942d03821964371809909e213dc12884610aaa16242e7853d00621e1c4ce86e1134914f60e08dbb1b7e14f46e045cf8382216c48f8e8e8b1307040df8f151e1207e46e3455583820944504898d14aa293451d86e101223a6208cc1c10cb213cc27c850109fa1a7c23084cd06521a2c08c89031b7636fc6e08dc70a7b12cc4984119823226ca266c50124b9090605982230ebe1fc40ff81b9296604a40f383290052)))) (q (q (ReplayFast.packedGroup 6 0x2ccc4d28af1160e2b0426289ff0ff6187c0da858116ce17ec90546bd8d4e2c3c36f8a828d63070432c8251095a022c2308e590966267458c8afd0d4e4d7229bc65d0ede29dc5368a7114c21d4c74585590dba12b4534407d8a6e01f453346a983864ca2351c05f0cba19642e381830fa20ddc3d746098ca606fc04280830702171c11a83cf04f209c40d4869509e202a2142c223054a02cc32983a71396041c142860909e2011c324c2a90d2918be32986592a6d1826059807f04460e9c14281f7054a272c08381c30ca619640df80a90352171c04182370d9a17d617e80e28b8f197432c815302a21eda142c223054a02cc1d389cb00fe017c32f865d0ca6070432c81c30da2171c23082850152067412783d522b21ebc3db87df0e5e4662142c5c70a0602cc1d381a900fe07041118251054a272c08381c30cba19640df868f050a03bc0db87af05fa17461c280e28b8f02cc1d394b30b8e135c9e381a88b8f02cc11182a5074e272c08384f1008e194c32c86d10382070c17b807f00be19740df819d295a1a5410a83d5182512b60e085c6844701fc059865d0ece088c24b83bf2112174425688f48ba313c42d845c7814609422acca7714e21b7c52e44ad82de4efa24bc1c103860e9c99a43bf892e171c59a42238ca604fc32e807f0ece02cc9df82230226301c0e081bf02de0efc0d583cd079e085224bc5d116761d3455e4223874e212a0b7c1c10756156203fc0b30bea088c03f875f02de50a424b93be805f0c5401744978ca6211c09f83bf8ca60efc054416f8bea01fc3af822301660ebc0e081c302de067417a8319277d0b8e0df89c9138212b44da416f82de02cc2a48385044617d403f875f075e12f417180ef092e09e49df458394ae26344d98a4914a61644324449782de05cc0b780b30a920e141d785f5097a0b8c03f8bbb02a2054c99381330ebe088c322805f0ca619640e181bf0f1e160c36894a9092e151460045838cb252aca5984d703aa017c3ef8717004613dc35884a8804703b401185831612207c4e145838c1227244e789c5139a160c3874609903e2cd458d8b410b0a1c3a19fcadb103e26f20b7c5f500fe1d7c11194b30166194c0e0865902de0cfc29684e90d22112418c884709e20aa423080a90da250a424c88270b1201f42e7ce4d0d0239da24cc7a30f4a057a03ec53700fa276a209cef11dca11bc714433f82de17d403f875f0a5a020a0b7c5f500fe1d7c1118653027f13fc348407f8bea191432e8653038606fc3b5816f0f460bf428d807f027e13fc27d84030c1203aa09fc16f0f461e9403f865d0a36070c0df85f50ed60bf4111878f0b9e04fc1c18498827f1964a55833f082613bc4f7899d16322b3c55c8b17153e06c41328801027e090219fca7114c2276c531898f14be29bc400826d071206c409f833e8827194c32c86d10102057c0df84130a6e070c72c8e531cb6170447245cf81660ebc0b787a30f4a01fc0af94290cba146c0e181bf0bea1dac17e8223038212c4054824f07aa126624c80ea8a6f14dc03286a88a6f261c03489ea80ff19640b787a32956197428d81c3037e17d43b582fd0f4a0a9411180b3075e52cc0e0878f070a03bc12c85cf04a250a426b813312ce19c4400862f04f612641658edb00fe1a8c35b81b504ae1c3c2288537151615fc54446b7932a0a244cb46a39546264c54e8aa10afe19260da870e80ff06fc03f462f8bea05bc32e876b070a017c31786a10c9118be3c7822302de1e940e181bf0cba17d43b582fd054a02cc1d7838501de096432c87a3295652cc2e784d7285204cc28d81c104a2259c351827f09321a3c33884d90c5d0b2e4ce81b5059519c626b81c316322b0456c8aa705123b6a317c8010dea24dc36b89190c5e1adc550462f8bd610c435e81b50c5e19c44d046bd8596185c48b46b7933e2b4455d81b502751a8e15283af070a03bc329942d0509173e111865d0bea1dac0b787a30a360e1415280b3075e03bc0638499038606fc17e85cf01d11266322805f0ca61cbc30487df093210fc24b85028b9f19742fa876b054a02cc1d7816f070a03bc11185cf033a191432981310892084434a45cf8cba1dac15283af070a03bc02f85930b9e08a4324c77d0fbd173e063865d0ed6191404282b30efa45720b7c65d0bea1dac15280b3075e19640e1816f0a9250a450b85cf0c92208c3da464980be197c32c864909f613d4230860a8c93017c32f81c10c9202140c183d501ba093c8cc84c90151192602f865f038213bc054824f07aa060c244860b81ba46622e7c0b30a9250a41d7865d0cb2070c0fb838101de09ec0fd80a909921ed48c5860b08a5152632e865902a6173a0b7c2230ca606fc0b781f30a9219243518237285a020a351c22302de07cc32986a309e21a52354c07d1335162647985888d4b07040df8e4d1c8607e46d646a38f1e02cc111816f0c92021c2a494b30cb206fc23086a309fe209c352898713b627bc5018b5900d20dbc72c84b510051a9632c8461104e021c0df807d106a1964230882700fa021c0df86a516b21aa433c8e828d4b19642308827010e1e3c3c4898e80fb01f4038898e8d47088c135816e8c9307cc32982d88a9307cc32986590d9a0b6627b869482df19742fa876b054a088c05983af0ca6196416c816f0d9a1b3c27b81c50dc5) (q (ReplayFast.packedGroup 6 0x6dc3d74405877e101219ac1c10166008c0d081c30432067417a855d077e01fc02f81430afa1e3c19a8405966a2af459d8b1306120e5431188ba866b15740598023034208643298659066a129420289890da1101601180b30aba171c10c81a1066a129496a81bf03862fbc8e8807f00be050c20280e2894b197432c81b701de1f4c3d74335816615742e381c1004606840e18219033a0bd48e89327026601fc02f81430f1e01c425284ab25aa46d48ca86ba80e3106c0e0865d0ed61d5c1df857d0386021c2e8822300fa027419a8a73140201c458443358386021c20d81c10eae088c2be87ff06120cd453489db14ba299c53b862303620e4437484db0bf646ca19ac41b037e2d642fb88670b4a0cd44d645f783620db40388afd15062c3c31183910dd2096c2b545d195862ae456489e114c22ad42d4c7ff0c46136c3f1455d8cba070405980230342070c10c8443833a0bd42e843e585ae088e71982cf1cd504661678118804701fc02f8143016617dc25e8023020e1db20e9cb4d05d22802011c78f00fe08648e885f7016612f407681c103860ebc08982f70e8e1d7c37c822303a6017c0a1802307af14ec2d44023816617dc25e8113038208640e183af05ee1d7c076878f00fe47443a386f90446074c1eb8b1b166a09443c48717264e04cc02f81430cba194c2ce804d0e762ca437f8c5308860a0c5a0860d134e141c011809319e10f5e38b874700fe017c0a1857d0cba194c3b9802f129e27244e289110c3a156c2ae840b1382167439d89c718a6141c4e641d380be050c2be86530cb2070c0df8bef057e459c37f835d17260df460083d70d421b542ce81d3191200a440189c9139e27144d689c107ca2742401c11d005e21445a68a0112d217f43e44789952200bc4db470d848600b2111c1c10bee08640e180b3075e12f408982f70ebe01fc02f81430ca606fc386822318011c3605985f7097a044c0e0821903860ebc17b875f03aa4744099807f0cba194c3c787170e1a1cec62987a523b21f3c011470d8382070c1d782f70ebe017c0a1865304451be60e085f70432070c05983af097a044c17b875f00fe017c0a1865d0ca6222403f805f0286460405985f7097a044c0e0821903860ebc17b875f00be038c2a4817501de1f7c37c85b08bef01fc02f81430bee190e3c091908bef190c05985c700fe017c0a182190cba19640e181bf0e561db40d58b73070e0f2c1d587af0bee03943868739057d1c3635e80b28bef15f42d285a10f762bac59089f716762c4c54581b10bee137431186e90e191db6329874b82264f242d381fc8e5707040e188868c8702cc2e3807f00be050c10c865d038219640e187470c86055c3d7888700be050c0e181bf077e0bf45fc44978e8e169c24b83be8c871d1c0af8bf702ca044c2d383be84331974152821906361dac3a444df9206263448689b284330a94329821901660f3450b83190d2e086405983cd142e0c5c321421989be01fc02f82190d6316740a142198d620c5c32e82a50ed60f34059821901c91ac626f864380fe017c8c0814289bf0a9432984df0d2d17463b587f887cb1ffc1f244df81660c7c35e83190cba0a943b583cd0ff1088e2ce869084331fe42e341ff8ca61a5a03fc0b300be01fc11184f90a02137c0ff85d107a60a9435882190fbe0214351916509d11746111850109fa07fc02386fd09be13e4279807f296602cc8ca85d10eda124c04282e30d46190c44e807d1b4d17460ff84df0cb201fc059865d0ba21ebc3d683a113ae18a407145d180be1f7c97585d083ff088c37e84df09f2194c27e84030a0213cc03f94b30c8a02cc02f865d03821cac3a5876d09261f7c04283cb070a130c03e824f01522eec0d4876f264e1e342a281ff077e2bac5808b2107de39ca3b6c2230a0213cc03f828501651d2e11184f30a0201fc05982850e56088c37e84df0a0213e403f80b309261f443a580850d451d2e27c8501043201f4042865d038203bc1d3876f0e961a2c1df90890cf639423a5c1c3037e13a417e872f01d51cae15286f5864a13a2358c3d3079a197432c81c30f5e1eb40ab835089bf1bdc11142c5838606fc16242858cba19643d783a109bd088e03f80b30ca607040e181bf04460a9414284ff0d620bf434a878304fe0854062812d0d7b171c07142e385c62712358c07f0166088c14284f509f613fc152865d0ca619643d787ad0d9a149c47c876c89bf19740e086590f5e1eb40ab85270d5202a4262c3d5049d0a16059807f04460a94322865d0ca619640e181bf050a131424384df0d621b3c17e87cd0f1a1dbc1d389cb020e038a358c65d0cb2070c36587af0f5a0e840ab81fa898b0a1427b807f04460a9432984c50912137c04085370c171a54304c65d0cb2071413c87af070603ba29bc1bf07964f5226fc4f709de01fc059805f0cbe197432c85c709be02a40d4812d0742182c3db44df8166194c26f44c5850a13dc0598653098a137e0b78694898b02cca59807f050a13bc27b84c5037e08dc261805f0152137c032874b0b8e060c1e581a889bf23d453b8a6d14e229a45328a5d0c3e09b4440809309bd1316371816f11ea397a142c0b300fe088c15286450cba06fc3c782850ede1e343178609046e1a8c03e8e5f037e52cc11b807d0a6e2d6426c86b111ea13c472e86bd1696) (ReplayFast.packedGroup 6 0x17c0c98597028613dc27e865f0cba194c0df82850d9a18bc3688bab0fa62d8c0c580a9079e1af40d44285805e008c09e810900be064c17483d509320a143ef86a301c5126617483cf249e008a174c02305d210b61d7924e85d306fc11b802300be165c0a184f709fa064c08f828511ea397c03e85c7070a060a017c02300be165c0a184f7032600bc27e86590ca6070c0df82fd0d9a0ba4042813d021210b423bc1c3037e0bf41528023274e136c5b142e9837e14dc11b8c8704f60ba40d4402f8046017c2cb814309ee13f40c986530cb2070c0df802f093218bc3688bef22ce0f3423b81a8893300bc011805f0b2e050c27b8193037e12640428537190e09ec0d44499805e10b6011813d0212196402f81930b2e050c27b84610cba070c0df842d0152068c08f8bef179614949d49318885b008c09e810900be064c0e181bf035250a41e583cd050a0afc0c1873901c9091e1238a908853070474181d38cf63932017c02300be165c0a184f709fa197c32e86530cb2070c0df802f17de074c36686d106fe14a40c541d38046017c2cb8143027a067c017810925d615249d380e50ff215bc21f8544805f008c02f8597028613dc27e87170c5e2f74174802f086a5112017c1bf046e04f40ce8023021203b432c805f0326165c0a184f708c213f405f865d03821d1c3b48251084a074c0a98247005e27144da89cd1386260c03484511cb1091e0df8237163629cc5a38b09134e01a43708e5e83a704cc3c7807d0932074c017824685d305cc23a413d8046017c2cb814309ee13f426c8193017e19743298659038606fc3c7813d079e09641ea83d9034e06ac099808b015209ec0b786d109820afc38b8bdd057223a421684370e8e04c426d81d50ed20ba40a987a300fa10a412381d3016e516c34342e9894a021432c846105d2160c2ae8497134e260c4d1899d0b221c3a2aeca73136a15744c745839612270c4cd855d8062545226dc1c3037e1ccc17e854901c91306011813d079e069c1ec84c109b6493c2e3914e89b7017c01185970892050a260c02300be165c0a1813d03260f3c0d580a902de13a224bc06908e61a9223bc11f01510ba62c18a4c848f274417489ac8433197432c81a5097a2dcc990413d8046017c2cb81430326197432c811f0152069425e8b730f6e176c21a82b8823f07041d5824e817f008c02f81c1038604349fe83a7047a02fc0c98597028613fc49240bf804604340e181c105f60e9c17a831901671d840ff407f8996105a011c07f00be050c3df80b3043201fc02f8143092e136c3a380ed004615f432e855d075e50a42d4876b16e2091c23b859d0a76047c01780bf15e5047e01180b30aba0ebc32e878f043201fc02f8143092e136c2d4876b16e2149412384770a761674a14874701da15f432c87b50bc2113c017808b166a2bcc56d8b4d06ca16bc08f884f10aa23ec40e813d095a027c54889a709d600cc5c1413d95e62c6c09e84dd0c3a13022d7c653038606fc18683111552295c0708bef0ba200a434887c1100514960e1835106ee0dcc07140bf838606fc05f87bd01c502fe02f838501c203bc0c18aa904b202fc02d86d3134d11de05983af0046197410c807f00be050c24b84db0b521dac5b8874701da15f432981c3037e300438b873b0f460d0c5a08b290bd62cd430a850708ed0d0e18a83430d0d091e05983af0046197410c807f00be050c24b84db0b521dac5b8874701da15f432981c3037e2724123859d1802271c38b873b0f46273430a85070bd611de2ad85251216244a123c3af16e2273c3ff89c92852017c0a1857d0ca627040ff85d1008e057410885af048e1a44077830f138a2e4c4dc861d0d5e274423b85fd135916be4e08029008e027c4e284dd0b5d174632988968b530ebc2d3875f142d1576059821900fe017c0a184970c86136e329872b0e95125e24b84ab8cf600b224bc6590cba02cc0118bc52616069c1d3876f0f5e01fc02f8143038606fc8448497077e167c202c2fd01d101c655c8a7b0dd22b2202cc19d09a9008e0598071033a01fc01184d500e201fc02f805880e301fc02f8143080a16940384405895601c6038807f00be050c10c865d0cb2070c0df80e301ca167c29d8405057e275c1e5837f18a912ae038807f00be050c2d0851f0887169c3298138880b086432e81c1038646443f882f50ed501c605985c7004601fc02f8143080a12f45e08070880b01fc02f8143080a168c05985c7075e086432e81c10386110a1f2c3e50ead12960da84a4880b02cc2e38023083201c40ce81c101660ebc0e1821905ea01fc20244a58366260a09dc8010dde4d7436b89930276265a038c07f09a9008e03f8219016607040e180230342067417a8071080b191c3fc4335870a1522038c07f00be050c038859f0b4e02cc2e380e484f709ec13880a880e3070405980230342070c10c819d05ea4744993813300fe017c0a1857d0f1e0cd4202855d0b8e129407792d5274e1f343e78071166a27dc59d8b1314da16a458044a58cba19643e8873e880b19740e080b3004606840e18219033a0bd43b587f90166008c0d082190ca618242528692866b19740e080b3004606840e18219033a0bd43b5841b264e01fc02f81430afa1e3c2ae83bf066a101425281f711ea43844178f44894b197432c849304fa))) (q (ReplayFast.packedGroup 6 0x140406180cd034a06a429b82e90b61033601783710046017c241814309fe105c06680b5017e19742ed85750ae6067c29487a307061da415280ee8a53008c241802f00be050c27f85010ca64e9c216c42d0d21120e05a80230b2a166c241815301c9120e01185970b3219141b880c3016a149c02f865d0ca619640d281a92852158c1e787af0bc211845c3869086e3030c017802300be13d40a18371034a0e862b384d486e300bc06184f5016a177426940d38286166c06940b581860e8401783af004649a41b8805f090647ac14181d1042602d2241c3a1018612f401783af0046017c3299379249e15a409f8142874319641b8805f0cba1edc1d084830285136e15285b0890700bc28084ff0ca6120c0db84cd854a1a42241c6530a0213fc13f869481a70354069827f03a109d60e0827487430dc42e380c30046196432e87b7074249a423bc59501c90dc6061865d0cb206a4a1483a10f6d0cfe42d802c866b06fc1c186728433165407440c7863e03a2061c023018e165c32985990d2200bc10c80c30046031c2cd805f03a219142ca81c3037e1bfc109804d1801086601180c70b2e166c2cc8595027708a407440c7805e017c0a184ff0a02031c06282ca81ff493c34840b581de06dc19a815e8103390c73482a71d0900be05a802300be02042cd8143021200bc329869109d213cc20b816f0aea02a410c40b58046017c040859b02861364084802f017e197432c81c3037e0ca401484cd067e0dc417e80ff034a069c985808b108601fc1e583ab0f6e13bc264857927521df407587df0b261a8402d8923084a02d44d286b71356264424c86df1ad604ea05ac0b526ba20e45788b27160e23c4241442593264d7455340ff838606fc0118081021200bc2cd833f06e20bf41948049054a017c32e86530cb2171c075872f042206dc3db85db0aea03fc2a24371a74e0dc219fc3af067e0ef63ae857886e3197432c8bc526161eba040c0230cba19640e181bf01020ef423b82fd06e215721dec02f008e08a4040433f80be050c03f93790ae206aa114c653109a22f2040c0e9010208a42e384db070a00bc011805f07a20cfc3ef83bd054a2d8a1dec6530dee1a4219fc023010208a426d83d10b2a054401780bf03821c5c3978bdd0b6213cc20b857501da06741288425067e0cf41de881f0a9226ea1decac305122aa2114c08109b60e14017802300be197432986590a52164c07483d104520ebc3db93a9017612243e68537010908a601184db01020e142c980e907a21654294802f00be19743298659034e160c3ef80bb077a1edc11485448b07008c26d80e907a200bc0d4807f0b2a194c3e685350e5e15cc0ff816f29be02a22a4c289137104f64d9813d14ad136e040802f0046197432986590a9203a426d873d0a52157621687ae8a530e8429244db8046017c2ca81430a921974329865901761eb43da83af0a4902ee2ca84da810300bc023802300be194c0df80bb01060204189827d0d8613e411a814307a616641548696862717c418944c1854a19221a1c2790d2904f62c88342817700bc011805f0cba194c32c80bb01c60dc42608bcb0b2a050c09e87b509b714449d48545090a100a09ec0bb038606fc071802f008e04f432984da898302ec071802f008e04f432981c3037e130426dc2fd0d2d130601180bb01c60dc40178047027a197432986590f5e1ed41d786e3249e1cec0e593a9090313cc27c846086e3070c2dd432b8ca607040df82848627011c165c653038206fc2d88285854a301213dc4f304af050c2cc8696848f011c11cc65311790636011805f0ca619643e6804d18621b3c2ca8238827b017c0e081c3037e0c7c2e8821517de1ccc5e540bb817611dc07140bb826600bc02380bf0f1e04f40c680bb22ca1742094c2cf05a24aba05dc047094a06fc52b8a41148a26cc4c689d90ffe0c5401984eb017628e41238236817707040e1836d04ca019405d8da5025236a2123c6a109261b0c52c8a490bf20dc4319806712a50636017865328cd04f62d8802f827a00bc0118109031a038a114c56f26f1063613d818d005e008c09e810900be197432c80e90452060c9a392bc8453008c09e8109005e063413d805f0b2e050c27e8285032613dc05f878f0266067c0ce83350b8e054411481d5094a196423081c10ff209442b8824712ce19c424c825705961c3c2c889bb13720c4c4de42298cb2197c32e865304521b4213dc18d005e008c09e81090cb2017c0c98597028613dc23080e302a64ea49a44229831609e4274418d805e008c09e81090cb2017c0c98597028613dc230865d010602141c0818d0b8e1aa407493a90f6d0636011805f0b2e050c27b808504f608a427e86590ca61b3435080830702016c142802f027a042426c8193017e1e3c1d787a50f4603bc195818d035205bc054418d875e0424252865908c20704099819d031a1fe42b889670ce2126412b82cb08a2120224cc26104da2642240c257059617b430b8499090109ee011805f0b2e050c27b808501060e040c981bf0a6e08d413d8173035112662e4891911dd0a1609e865900be008c0c98597028613dc23084fd037e0a14041808507020ba429b823504f606a492785c685d30a94011805f0cba1964317822f25562d8c1d0819f0ade4d2a142c2a5005e008c09e81090cb2) (q (ReplayFast.packedGroup 6 0x70c1a883cd13ae0f3c2308417080602b40fd832d03060214634850107a2197432981bf0a3203a43c181250d2e1dc4202848322260a9c24788a28597070c01780ad03161964230847706a20f344eb83a3079e0144011805f0cba1eb49d480eb030603a4042859b0286140406582ca88ef01441e583d507a60de41b98377010e397c03e80d501a203ac32986590046017c32e80bb0f5a14945b1803f09d1062e028802f09160f541bb818b08ed122e011859703860d441e683cf0746275c2458b6d0046014402f865d0ca6196423093a90f5a1f7c368868909271da43a4448b805e02b4028805f01d603a40c1818b010a13fc8ce4477815a021c92c805d818601f471540518046017c02e80510703165c27f81428543284c55c809514f507ee0e1838080f30a84348405180a201740fd80cb00f2008c02f83f78286165428f43819db60cf454341fb83f60e04154822f079a18d21c0c05100ba07ec40580c10046017c3298256854316640a141fb80ba07ec028805d005e008c02f82ad028616542cd82a08617166c23b42a180f203920fdc65323d607ea117c653099a0aa2110c4171b66088476584211d91088657886e115cd0176011805d0b2a16642cd85970377011c09d405d805e06fc02e81bb044208fc38680a51d5508860dd80230616124c329805f0702064c34881bf07061a5413c8235054a0aa401486a1028613bc26c805100b607041108251050e1e540df8fb083770174011830b0926194c02f838103261a440df83830d2a09e411a87cd08b60a945b18051045e0e1c154804700521a840a184ef010613640e182fd0ee207cc3dc805b042e00bc0e081bb07ee114c1108c5904a2022c212892305420a2415186b70a422b62110ca8f13222a0c24c822124921d52229c23f0e1a029476a41bb80be008c0a184ef032600bc32e865903760d5c3db839f014a135c06e8409067a109e5078a8f13222a5453f8a831512189c400834d8b0e109a0ddc05f005e07040e187a707620944143802d0d0240f202ec0230616124c329805f0702064c34881bf07061a5413c82350f9a116c1528b6300ba0aa402386a100a208bc0e182fd0ee207cc0dd805b042e07041a6808b050e1094216897308a61a0484e4453854e421a216c1bf1f710d3625887b9005e008c2a3805f038219640e181bf04a20ec43d3834d06ae135c0928bc908a610b4241cf531f8a3c240018fda88a73dec851926f214910b61fb84059f36430c87a80031e850fde153879d24f50e0601781c1014e0944061830b09260e041c6c8f51da50e0618584930046017c32981430702140c34886cb0a6e493a1c0c05f0cb2008c18587a306ae050c3d2802f0382029c12880c30706124c028805b089213dc1c683cd286e0e021c6c02305524efc5b1924f0c5e14da1c0c435089210740e081bf07b20a9411a84e90d424684338935d0386264c48286b71db50dc69cf87e914621d34509430b80a2017c0df8143061613e4647808307020da637b82348617017c0a180510046194c185853706d2062c29682a5249e182a1b4c051061614dc01181bf01060e0411a8279066a493c9df43358cba19643d686290f5d0c2e329865905661b320c5c0230b2e062a174c4ef0483135405fc565028501d61ed84a680a302fc03a81bf046e062c120865300a109060df823700ea1b2c36180230cba194c32c85b704f21ebc11983cb01fd07ee26085b08317017c5b540bf837e08dc03a86c3017e008a03ac1bf046e008c02f865d0cb201d4249827d08a6174c4d883cb0f6a07dc0c5850107ee050c0e5851e8317196432e87af0f6a00bc011805f014a062c23087c5028613542b287f8831700bc0ac802300be17843fc805f0ac21bdc0a140c38aaa28844ce808f150d01d6011805f00ea050c05fc5990b2e16c203ac1bf038608dc317865d0cbe196432986cd0706062c5f7827904b20f3c0178bab066a0294350802300be1364322807503f6060c62680bf0186076c1748241131626444d28993035e0e3438688010809090635081b504820e3404789dd14f22a3c1b4830b0a41090601780230f1e28bc508880101c6090444c8a1285d30dc40da82e9145e283c50888010e1a0e2c202c30b06be44cc3784371931604dc4c342e9826e122a0edca15132e023c53e40c3837e08dc32c865317563aac13c83d900be194c0e08db303f213a434a8ebf16c6064c47a40bf9412263451d8a4914aa28fc52189d9011e0d7c09b85fb00ce202203ac4d9037e070c11b862f0cba197c32c86530d9a0e0c0c58bef04f209640178bab066a085c011805f0f1e4f1c05f86e3032623d4061844900be064c20e80a50382070c0df843f09d201d422d80cd0aaa2a7c4988972819b076c6db40c391ea28244c68a4d1476296c5248a550c4e4e7c04a81b912f901d66ea8fd51f8a391475780b100e902fe01787a50f46058205ac237066a1b32017c02f00be008c06180cd01a613fc0eb8653085a00bc0618023016a0dc406682e900be034c32284ff082e176c2ba85730212054c05f865d038606fc9d385f50ed10ba632c805f01a613ec23081a5275204245e540cd86e2030c05a8527005e008c02f865d0cb2070c0df8483028613fc27d850108c203340438153034a50a49d481090f5e10142d840cd8cb20dc4017805f0906050c27d846109fe) (ReplayFast.packedGroup 6 0x1a445b1864503ba00a4201802f014a049406e82d50812096c21342d58046135c12a857484b713d405286530cb213cc36881bf04b6397c769826305873ee4133c21f20fd098e505808f131d096e27a80a5067a194c32c84f30da2156438684531d9604fc26382a713262a74122c0690a79087652e899100d22a0a07fc1430b2a166c07f41d18092074427a8b5483bf008c020805f0326194c0ef8599064d077e02f80230082064c0ff41d787961f7c336418b8286159426740bb8046010402f8193038606fc27781430b2a166c600884d01d10106028802f0046017c32e8653038219640e181bf0082094434f80a707960f341cf83ad0cda1edc3ef805d0286072c043c59b180101762808c668083014401781c3037e02b402e81330082021c05d8a5d141e2a1c53d8991035e0e4c31284e104ca066443b91ff103a02dc03289dd03ae077453c8367060622fc67b8ceb054e337205dc08700820174099802f015a01443c7833d027e075405d834703160b1454f8a11152e297c4c981af0726189412d84e113ca21dc8ff881d016e08740168ce7058622fa0c5c0ad027e07540e0810f048a2ae454b89d7063e1b9c02280cd148102ee056813f03aa04cc0ac818b01760774087824481772a6454f8a110176297a0eec37d0589021e020805d23a204cc01780ad00a2008c02f878f010e05641c0841703f6077402f8381038606fc53d8a7d051229e41be884d057d077602f8381082e07040c581e317a1062e5098a6115722abc05dc62506c20b52043c02f015a0174020813303820d1c0438301054a062c05d82c5063e043c0ee824514822ae437381df1d7d0916056833d1d22070424182cf0dce3afa0eec02f015a075e0878a0f14f611dc4db418b805e02b402081c1037e2ecc04382a50082017401780ad00a2075452e8a0f150e29ec0c58a91111e0d9c31287ff064a15344db41d592ba0cf205dc02f00a229e454f8a11152e297c55481af0726189412d87ff13ca21dc8ff889f117e0dbc55582450f4a1ba4556408780820174099802f015a01440e089d7036e09fc141808701763b5409f82a7154e2a7c54b85cb147d04fe0df8eaa817729745078a8714f629e451d8a8f035e0e4c312830306ce20f48ff8198810f070c0df8ead067a223c53c404180ba474401780ad0046017c061804103f60e0420b4041805e0a84061805d015a070c0df8041065a0a240ac840517de0df416282bf02e60c7c91a80d0808300bc15080c300ba02b40288041141e2a1c53e8393068e04fc0c580bb010e0c0418189d7080902ee52e836701760fcc202418b80a2297412c826304ce06dc51d8a8f042647aa09fc02f150e030c8e8802300be070425d84b90702105c80640bb94ba030c056805f0ca619640e181bf06de0db41b38a9313ba10149758bef058a31a40b99234810f00bc5078625035e008c02f878f0ad62a54a2087a50f561d741c08a93151a2a4453f87fd0bde13742c688c8808300bc150805d00a21c341c880870082282c12d80bb1412077401640bb80a200bc50580c30f1e09fc0db8301054a0c9418f8a31135e10143ff81b30b220d9c45f921d230646341b88a3728821e943a393cf14650106386802f0542030c02e80ad00a2194c04a8a69008202ec0db82a5277e084c09f80d681771c3406181c1038606fc13f8bef149a10140ee81c71f4901060178653038247ac14181b7054a084c34b8a4d0082077408789c501e23c52043c0bb1429017601780ad0046017c32981c3037e017404380c30a0247ac1c081430b2a16642cd869701ff084c60040bb812a2b3a043c02f015a12ac769405d80ba00bc0568051010e02ec0eb81d51da603fc0c58a8715720a240168a9f03ba0c7c52641d7805e02b40e18ec683ab017404380bb005e02b402881c3037e3b4c07f818b14422ae41448e9f153e04dc15f837d13dd062e0ea818b145e2d1c5388ac1151e06bc312839306120d8412d83c9005a21e4167819a83171b8452e8a0f152229ec1b08267035e18941c9830905120f242a68a7910f226dc0cc80db026e277207fcad914fa1b8456740bb805e02b401182a516c60e32043c05d005e008c02f865301860e0404380bb054a2d8c1d8869504fe03ba05dc05f004600bc06183810b61021e02f802300ba00bc06183810cba194c32c83cb010e0dfc07f87ae810f0f4c02f802300ba00bc06183810cba194c32c85b10b322d8c0a187af0f6e02ec5dc405d805e02b402880230ca6070c02e818b03ae23d41d1924f06a20f541bb8087092649643484493810e02b4061807d1c49075e05681c10926021c0eb80c300fa388a249c05f03860ddc1a88183079a02144eb8501091f2e440a1448b8cba124a241c0ad1442271423bc0f11d21062e02e818b0046017c32981c3037e11dc0a185950b36165c03a848306a20f34600448386e64f0a23bc4f911ea0e8c927852c831700bc011865d0cb2095423084650f5611dc46c88f480bb00bc05680230cba196402e818b04aa11943d5847708aa13ec0618ed288ef16642cd8769021e23a20c5c05d0316105c01780ad0046017c32982cb018613ec0a180750b2a166c03d80e4880b29e454f809514210b2e0e08bce80bb062c01780ad00a2008c02f86530cb211dc16587a70fbe1b44202808703ae0172202c6530cb2017c3ef86d10f72))))) (q (q (q (ReplayFast.packedGroup 6 0xdb495a8417086e0e041314321840202dc0208051005e017c32981c10cb2050c0c68501076613f427c80a708061184128826286030e7c4654263810a28ec52e8a83092e2642100c05f028600bc11f8263015a080405b804100a2194c0c6830109f20b62180c653038219642308301010a032c27f8501082e100c1108bce8603194c24a823084c702dc011805f04ab194c0c9832684030b0c38680b700820144017805f0286063410084f509de021413182671cbd080611f8653018613fc46141d3844e418205bc301047e00bc02f865902860ab40e980b706ae16ac2ee82010db63b4a100c2550082008c2a386530e1a0b0c0168f6f20ee007c02a91c7001e004c72f820120a50b0e386842c816f00bc180823f00be050c156804100a206340118653037e02dc0c984f509de0214201823104c61c341618e5e846304fc11881df04c2299c209847108f63b8a130c21f1da102de0e9802f060208fc02f8143055a0104028818d004602dc20e838109ee030c042813f0462077c3708a69120a01a457e42319dee3bcc1188e5e816f074c0178301047e017c0a182ad008201440c68417064202dc1b686a7066a08fc061809509f6287205bc02f00a20104180805f028606340e98321047e02dc061870d09f62bf4353907e816f00bc02880410602017c0a1818d03a60c8411f82ad016e13ec57e86a71da102de017830100be050c011804100a206340e9835504c21bac26c8503133a12a402d80b7107e250413086eb047e1ca437986770f410d5620b86eb0ca6465c298872908450c8620b823f055a07045058a69012a1b845e18762848b10841e141d3805e0c0411f805f02860ab40208051031a008c329832106aa074c34684f30a02100c20b80c3010a04fc1228a67082627c40ef82311d99091619a8afd048a26720e9c23f055a017c3298a2f14e22c1c1b7819309ea100c04289a503a601a472f436f96320254973833486ab08fc15692fb09f213dc27d835516310c860208051031a017c0a18301005e008c12a832109f231441b74321847e0ab402f86530cb211840c984f509e6100c0428a2f14e22694583808f00d2077c4f8430180820144011805f0cb20c041908255028606341b88481151d0dc602f814314ba0dc45438c5109ea2a0c4c880850d4e01a421443718dd6017c0a18659096211841b7c4f7082e1ca42b9432180a20c0452e8041005e017c0a1818d055a0c8427f84fb0a0213d45418a8f150e105c353836d866a0db486d84b921950db625d84b521d50c86156832125f613dc54383558186105c19acecb1da612cc7664321932229743298085150601a472f849503a701a40e0847303a50c06020802f0046017c32e865303821964128827303ae093c33687cd0286026403f80c5008e029ca6f883285ab06bc0d989ae8307060c29f871915510a4e15292aa84f70394075832113ad020632e8653038606fc2c48533010219d433784a1054e11bc85f4081838606fc04041838e3e14fa07fca5d06ce29e2043ca9f0dd229e2020c08700820c6407f802308b6017c3298ba50d2d03fe04380410632008c22d84e88177126c042408780460104a1c80bb08b6014402f81c10386021c1e783d5047a0bdc0858569028603fc3ef833501c503fe32986590df614b4368408780820144011805f0cba194c32c81c3037e03fc077839d0f5e1edc3ef8087030609ec149841709de13cc3684293839213f436841838c8a02ec028802300be070c0df85110bb63004075818318c2226213dc64505720bc42b9408782860f44043425b8c4e066a07fc0410046116c017805f0cba070432c81c30796272c17b810b0ad215bc0a1825b06f20e143db81590bc209ec07f425b838201040e183cb05ee008c4e5805f0ad2050c2b7810b08b6197432c87ad0f5e0d1c2f0825b04f713ec27b824684b7070402081c305ee008c4e5805f0ad2050c085845b0cb203fe230819309ea091a05dc0230cba070432c81c3037e2fbc18b8c1b06aa0afc3b2837f0f5d0106028802300be070c0df8041032602ec07f808509ea050c2ca859b04b603a46008bef063e52d212dc0ff00be008c020819300a202ec04284f50286166c9ac85990452010402880bb01fe0214011805f09ea123a0eec1c10142094207fc05f004601040c981c1038606fc0ee80ff17de093c426829281ff008c0288041017603fc0ee805f0326194c201802f0cba070432c80e301d6166c2a281430a2230ac27986d104b61ed43db87df075a131212dc1c103860e7c262835083bb03fc02f8023008202ec028802f03ba00a41fb84d909ea0ab403e8e5f03be29744ee8991150617ec08a41df8e1a38920eec0230082077402f81930ca609ec02f81930dc5077607f81c1037e07744a49165042907760178041017603fc028805f0046064c32984030cba19640e181bf079e0f541ec828117de1744368859916c61f7c3d78351185627b207fc0bb00be008c020819300a200bc329865903be03fc4fe81d7014a07742e8919516c61a2c1e783d5066a1b443ef41dd8046017c0c9865307a60a940c18691278e13cc26941d7838206fc1398861042903fe0ef80bb00820144011805f0cba194c0e08659038606fc07f84f30da208440ee81d7049d077601181df00be01040c981bf0386194c02880bb01fe13d4023832509e6) (q (ReplayFast.packedGroup 6 0x6042308adb07c614b422a43e387b605c402f80230bc6070c1ac813714fa07042b08563175e0bec5708aaf0e9a41220c0c02303860d6409b83db02e2017c2f1851115a2197432983e314fa01fc0e0890f032607645668acb02860fbc2af8fff0d02424a0b8c02303860d6409b8a7d07b601fc02f865d030205c40ec85e308532fa40a141718046070c1ac813708522b840c08acf02e21a2456c86dd2089102e11b8a631f5a070c821821f1ca505c609b802303860d645678ad3030205c4565840b207910a601181c306b204dc60e8a7c86ab08dc53141818046070c1ac813714fa307401181c306b204dc5698a7d07b601fc02f865d0ece175c0c081d90bc6050c3898bd3081906060e081c3200e106c40d413780fe19640c0813706aa118209bc181026e0f6c03f853d0046017c32e8653121e178c28b8429152a1e4c54984a70b3e1cbc0a18c1109e614c2253c181151604dc32e81c30ece181c824442980460f6c03f865d00be178c28b83bb03b2050c5e9859f081906061ed807f0a7a008c02f865d0ca6070c2f1851107c6129c0c0890f0326108c0ec814317a61664206c6530d2e01440eb41c98ca61a4435f842883030f6c03f81c30cba008c329865908c2072420b84c50cbe089a09bc3db00fe14f4011805f0cba194c32c81c30bc6103428883e3094e14cc2308137175e30a43ae852c826f01fc32c83db081a14f40e1865d00be008c2f186530a220f8c253853308c206040568a0f1ec63b1c09b80c313ba13ec03d80d28a67017c01185e30a22243c60e819308472a0c54483ef14fd10361ed805f0046178c03f865d0cb2070c28b8759098a0d542308c1d15160eec2068a7e8777196427883ba86ab070c01183db00be178c32e85170eb213142a4807f037e11641aa87bf092208ec2b58533084608dc10f88808ad7008c0e181bf092208ec2998423046e1e6a2aaca871516102c53f43db80fe14f401181c306b2197c32e86530cb20f6c2b582270aa915ae32c84650046017c32e81c11182106419e82510f162a3453e8bcd0f2e1fcc54a43db80fe1964a55853d0046070c1ac805f03821e542aa88c1017e0f6a2aac07f007a14f401181c306b23ddc262909b0b862b5201ec65d0cb200f428d407f8a7a008c0e183590cba15c43ca856500fe117c81e865d0a321654011805f03822f2414383db8fe60cf412881e5952a2a343cb8a7c80ff15c42b2856b0f2a14f401181c306b2017c0e0855515aa13142c6819303ca01fc2c141e5838614f42b585550ae2159402f858d03262bbc3ca802306b22b54262802d0a92194c0e083db017e050c25385950ace004c59282fb07de2afc33f81e5214e2dbc7bf458d8f2a070c01183590aca2b54262805f0871160e19e8251151915c601185710bce15ac01686810a7a008c0e1835900be155456a84c5082e106c21a80bf0e9115c629e802303860d6432e85650a321e542b58571159e2b542e284511eee2b341aa84168ae3197428d85190b2a008c02f81c3098a1f2c20b456b838640fa2b2c02300be17922aecacf163e1e4c58e455980be194c8cb84070b2e2daa2aac5bf0b8a3de22a6c681098915260e181bf1f5914fe1d2869e8a7b070c01181c1201114de09681108a67410c9d88f6c84e309c412783cb046914c634e809a8a5313240a145279d9a090c7f845259fe6090c767451f8a0202a2270c235186e08da266c09d2679131681e937b1ecd130604f804689630f3410a44af8ace050a21cd4b308721062248c491090e050a254d059094f45d47b24009894e003c0048dd0894f38fc0058daa84c338941308eaa89432dac20b44398872050a22dc45b063a312c20c44698f1a2da42cc811282db35640b643bb975a1ac21b5ce2d17fe38ba158c01d0a46154c95c429b85620a6a187c4a108d250fc462918d12d20dac3bc83bb061e1f24393436b8e4a1c841b587c889431ff43ff8720882310441f78bd485330b9c116410182020a6224dc59b08a9125e2cc849589f61152249ca3d1476001a241c325007e04c2240c6250331022623d821f011248ca116cbdf0c9e08b4a2a8298868b0d149f0847785b603ba238c3252131114e00a8005102621f45f844318cc63062217d0c50cee431a216c67720ad10a634b889b0d210a763418ec88203040414e442784ca01a430744239c6e394c19d8e6488271b743f7440584920b8463743fb85e6045a0c7c603031d06ce1e78ae2824306cc09042dd85ba013208dc30702350d961b2897483ab075409f41fb89ae07ea1fbc053185d00360068c4e87b310bc61343c989f212ba0c1c51d03050d261a4877484b70e6c12d43b78a3a10c21b6c82506d90e361d38bba87031994623437d802625da1b8c01307f50bfe1bc82fe86df1c2c45c436d8c0231421aac59d16d900060008d4c866b0edc43843278efa1c04332873b06fe531a190c23704f24b920eec2b90395063633c8f6e80db1dbc4c2876880a30774023404185aa26bc4e089c7176a274c03689c2805f0c1c18a8ac28047008c028802f008206342cc86530b2e1914180c8af0d210b66023822884ab2bf450e8091133502de0e08300805f02dc011805f04aa00ba100c653127900be1908201016e0104028802f0046017c3298143031a0b64329832701321a52193c65908c2017c0e0825114ba2a1c5418a8f0d4e) (ReplayFast.packedGroup 6 0x23427a84f1008e13cc32981c1037e06a41e683cf1809007e0d694290cba0694084838d0ede4cf400f807f005a3a7c7b982d1092a29ea0d6c01f011a06b44058e9f03be131c0f2cf6f0cf23d9a0efc0231eea00b40e1835900be196422881df06b63dbc12181e483bf00b42cd85a508321a047b341ad8046070c1ac808d035a202c00f8e9f03b613d40ef41ad901602342b2801f00fe008c32e8653038606fc01681df09ea13c42778403095204dc28c8f691e96085c6508013175211549ce854c826f159474f828514562a3404789a282570374568401f80fe023401181c306b200b409b812b0aca06b456a833b20e63b6483e801f03be008c0e1835915aa194c27884ef15de100c58284a907e20fbc45841df80be050c268859b0b4a1062095c137005a01fc011805f0ca619640e1814508a2118c23381df06763b6483e80550286166c2d085a50832465c26284a90206003422a812b11b9077e09b814508a200b401181c306b2070456a825114fa077c2e18ae52115077e0e0852520ed0516011805f0cb2178ca554137811a01fc01181c306b2017c32e8653038206fc5e9814309e213bc20181370bca0764263814515962b3453e81df053a0fbc568840b05863aaa205c2a7081614d4843440b8e1a19e476541df811a076427784f50046070c1ac8997159a2a6453e80db13c6173403381df1cbd051601680230386153209bc05f0cba2f4c0a1802303860d6432c94ab0a3204dc29784470816037c54c8a11028a2a92223c07f0046070c1ac81bf28423efc7d985c515a9102e32e851900fe008c0e18359054e102c19d80dd13c5102e0118535211d085e15385351ee10236046821700fe008c2058459067641cc2238ed888b3102c04682171d3e3da4223c4b907c50236046840b842e01fc011880b150e0f8c38682bd88163b62046c65908ca023415e845086ab29b453080fb088d0af632c8461042e008c0e081c3091213e424384f7082e131412882bd037e08dc10b8a5d07c612ec13042bd837e08dc10b83e309761b841308a70842f023401181c306b219640df8acf057a1184232880b14fa11642288489090e085c1aa44518046017c32e85e317a6050a10bc2170836196423081bf091213ec24384f708a2130a22cc1bf0936166c248848909f608dc4cb8a6308a3024c13042bd8aca008c0e1835908b21114567808d00be2b5424f859b057a050c4058a7d012a1fcc3ae84a308a214b456644a38382149c77942bd8046070c1ac8459088a070412882bc893f008c0e183590cba146c17144598046070c1ac856515aa023414281378cba0694084851a811b008c0e18359026e023424f880b08b22b3c0fa856515aa422c83685c51edd116609b845907c5127e0119429092f04449e6810e88b301fc011802d092e0cec8398ed915ca116224bcf691d3e1c3422cc4b9150d0af601181c306b22b3c53e81f50c59023609b802303860d6404689bf057a159456a42bd8046070c1ac81a5088a2b3c15e8a7d012a3b6474f85c51d990af601181c306b20694222833d155e03c40118f1f1dfe1714793408d811a069409b807f0046070c15e85ab08aa116419e802d059e2ae450981451ed23a7c7ba84b50f2e13145648bc9175d0cf60e081c30679116622a865d0b56146c0d2807f004600b4167845906761e5c74f82a1279a2a5424ac70d1edd116622a807f005a0b3c2d581a5004607040e190731db23dd4150814505f628845e484b50989115603f80231dfe0cec79342bd834a04dc15e8e910aca2c5c515880b012a2a3215ec1370046017c2f282bc88170cec74f43e380fe008c7b7833b21150f6e2518a8a867b08f49ca42bd811a0694011865d0382070c28d8b17139a28ac0788abf047a4f349ca8b45057a2a32046c137034a008c2f381c306b20234171cad5050b008c0d686131ee906b66328023093d023601185e700fe023419d907320fa3c9c76c85c1030e28aa046c02d0046179c03f81c103863dac7ba8eff1ed23a7c2df82cf162e28ac55f8095047a023209bc0230cb204dc232805f0bc505f603f81c10386198477a8ee902063a6a09dc8f5018636da09bc65908ca118409b81ad00be050c27d8047047606fc2488237082e07040e18bcb0a2214d409682e3022204ec4b283cb07aa0f4c61682f5042a030c43484df1b5d04ee27d8047037e13e432981c103862fbc142852c826f1964230805f0e261efc185852b179603a42cc817d07f20b6203fc137067a04ec1ed805f0046178c03f83e30f7e14a21f1c13b07b6017c0118137047e178c03f865908c202a4141c4fb02e31efc0a1413b826e08fc1ed807f0046017c2f1813b08b205c405680a9092a158c0d383cb03030fe41854171867a04da09dc07f07b6017c01185e30a2204dc01d8c290382070c0a1856305f6157c32e8bd30cb211840c98171047e0d6432984d50fe60604141869707c6027c1d8813b10922f2a09dc07f07b604dc02f80230bc605c432c8461032600ec0a1865d17a6144409d43e3838206fc372804709610a0e1e782830dc9060603f83db00be04dc32c8461032605c42d8403b8cb200ea0b8c05f0cb216640a18171007700ec19e4171847e116424b80a9067904de03f802303860d6432c81bf026e05c40c0846107c61664248823b08150f8e09b802303860d641ed807f0cb2))) (q (ReplayFast.packedGroup 6 0xa1c265855f017e177c2cd82fb02c2028c04f84c114fe26dc53d89910066253203fca5514b61b74526403d810e2ab200fc02d03be007a013c4f30a3d007e00f802303860d640e0802715a600f403f841b02361fcc570812101e62abc08b87530769048601181c306b2046c3f98ae1004e2b4c09085d70ea60a943958aae8243046c01187f3004e01fc20d81c306b22b3c00f81c10242068c094832f206904a657081f50dba18d456c41218236008c3f981c306b201fc567803d1e8a069c1d581f482371d1c01181c306b201fc5678027003e022c32e80b915c21dbc3b380f3074e046c08389bf024213344238635132e04a452141218046070c1ac801f00fe02e4570802715a62b3c30e808b00be29f405481f5073244ec4be88fd078a2b2c27f85a3028502e601187f7183a0faa03fc027003e008c02f865d00fe1d243b78c1d0fee0ebc15685b8814b06fc7de407f807a008c0e18359004e2b4c00f807f038206fc05280a3013e0e9c08d8a7d132e1fdc083825f15c226fc3fd839901720bdc42582a5062e290c0228adb0bae2a6401882ab0546376205cc02303860d640138ad3014a046c08389bf0b0a007c0518a7d074e1fdc57083990c3e027c4cb825f007a022c02f865d0e8e2f343c58acb09d600cc05c88370242460c48887eb0ab614142d685e315a9029601e802303860d640138ad3003e022c2228621014a1fdc570839b04b621e44bf812d0e8e12ac89d412d8382070c94e82fa814b008c0e18359004e2b4c2228621007a007c045865d0ca607041c383cb079a0ea41d2819b14fa0ab405291ff10f225fc09682fb022211443c1851b15aa04dc2d281458b4e1a5a09bc01f00be14a4142412d95c21fec5698621035e008c02f865d038606fc3a38bcd22761b7c56c868b296e290c15f87db04ba2a6446f8432807b008c0e18359004e197401e856508be0b8a08dc1c103860bec32e8bc5074e1d9c15282f481e714fc056403d8046017c32c803d01e6178c23240f381da07040e1802306b201fc01682cf155e0bec013801f00be19742948bcd054a169c4e583a701e500f607681c10386008c1ac807f005a0b3c55782fb004e007c02f865d0a2e00f4294859f179900f600f805f0cb211841418842804f008c0e18359004e29f400f805f0ca600f40a1811b0a0213fc062812b83ae1a5208dc02303860d6408d8acf004e29f460e8ae1003e022c42180a7132e068c0b781090c6a290c4df812995b200c436e83c28237017c01e814309b2008c0e18359004e29f460e8ae10ff6007c0458529032613d427984ef095a1794565899715b22b342228ad5036a09b42f6839b0c4e046c4de81292412491c41b91ff033214bc4f18587025504a65668653038219640df805b00d22eac1388a62823706d42c780330c7a479c2b6403d8046070c1ac802714fa166c2cc8597081a008c0e183590b3626fc0138a7d183a2b8408d8aaf072a00f432e85990ed2165400f805f0cb2210c47484cd0a321a7c2f283cb0302118208dc02303860d640138a7d074a186c08d869e804f007c045802303860d640e0823f004e4f3430d8ae1088a02342be859b0b3226fc56d831502520bec076825b128621d2094c027003e08fc30d80ad011a046c1e580230b36165405282ad00be19642b0818b0bc6118c1fc80e48237166402f81930382070c08d82f5063207fa08dc59900be064c329856910961a5a046c05f055a050a01ec0ed00fe008c0e1835900be07042be85670ad2158c2ca85990b2e178c2ac8adb15962b543a6803d023602347c390c70b8642ea08dcf8f21ce170c86b408d860e1084094403d8236402c2109016804f008c0e18359155e078c016401f8046070c1ac81c1003e06a40d2812d137e11140138aaf01e2094401e4027825a008c0e1835903520cf453e81c105f6023402f802703262b2c09b86530cb20ba42318403159a178c288829d07de2b42096c1a908aa009c09b808d00fe008c02f81c1038600b4167812d04a20f8c121868114f6131417d84c7017d04b603f8023057900f653e8e910e1a3c8a013c137003e023401181c306b21974329812d05aa05f40a28505007a145c2d5890f0776100c19c8ad3088a2b340798acb0c42138c00f802303860d644df8585035201fc0168f1d1d223bfc78d8cff004e01541f88813101e22ac42e9117029a17eca6943398386008c0be8795098903ce07989be828b02340be8137028a135210bc65d0f021daa0edc86903ce27220bec01f025a06a409b808d0046070c1ac805f0cba194c0e084c708320ce40a1878b27e2145c5e687f305f60efc0be81db137e21a479241db838209440d4801f08aa0f8c38683da8353007c29b8137011a017c0d484c7095d06a6046805f0352064c329893d09aa02320d4c08d003e085c08781a9079e0f3402f8193101606fc8be804709ea076a10bc08d00be064c09b801f042e13d42798145008e15bc3718319232a0f3c4254217811a017c0edc3a1028504de0e08251026d03ce56980f3088904de046813709a506b64df8acb0066265a09bc1ad011a159401184d7026e2f243f941ad811a13cc0e181ad09ea008c1ac821714fa076c5708ad90dbe3b4a10bc02d03bf19ec1f14137835a007c04684f509e2011c2b2807f0046070c1ac8285026e2b544e68aef134600cc46e41ad803e) (q (ReplayFast.packedGroup 6 0x4c401484ef09e6007c0df80d301b605d40b98715064a1e0c01186530cb21b44199821101de0e1c0948e5d0d6604da0a6c05f0286007c32c84c706ae17642ba4137956a2a743638b0713360c0c1b385208253196432986d10b121d3a069c4ef09e613641928783038606fc24e80eb05fa45bc3e2872300fa162472e40b380be166c0a1801f004603745fb85110aea023626385de810f01d401b8653091a007c011805f038219640e181bf010e050c27984ef09ea011c611822f0d221b44152917d079e0f540d583530fba0584046851118ea4f6a046c01f035605843298691054a196436880850046070c0df8c010efa15dc3fa85d9060a16243644087806e007c02f86450b32165464d80e901a60c7c02385d080f7007c0ac83b1010d01e653f89b70066264203ac0370ca6017c0e081c305f61d8434884f3048100de00f80230382070c0df8037047e01d417d823d279a1d840788747026e01e418c821500520574260808d02c215f42ca856106da300438b80410e5a2d3c5188af31652073458440798382070c03a80b305f501d602f812903a204a401480750e8e01ec01b823f0116007c011805f0cba070c0df8079004e1a2c99781430afa166c2ca85610982062c0de86ff089e0584350836d18021c5c0a689c11376273c4e383090ef225644e188f708f9053600f81330e5a28c405f8ac280f3017c3298079025201d403d8037047e022c329848d003e008c26484cb05720ab40d087f70cba1da427a84ef09b200a400f86530cb208443be80ef186e05d40a681c507e60de4368807d0e4602042c48424829b13d4277801f004607040e1815f0a22063c07587c502f60c1403e85891cd20dac72682cf124504a603a807b006e08fc0458653003e008c02f8659038606fc09485990eba050c29482870aea023427984ef09ea0684371917d05521df41ea86d1010a0afc3ed8353060a02044c988311556162454c8aad14be1e4c213412980f608e203ac07b0ca6017c0be81430b3201d445e40c78382070c4a681291bbd021e0bc80ee80eb017c0be81430b3600dc11f8023098201d404387f30761021e329805f028616642cd869100964d6401485950afa022c00f81330cba0e8c04383f30e2e1cec1e48041005e048c427921123fe25643bd8b4f28c628c2043c05f091d01d602f817d0286166c025807b04224d6426080290b2a16642be808b003e008c32987f501de0d74043837306f20ddc0ad80c70a0a176403a8799029a271c0c18040829b007c099802f029a48ac05f89e0810f017c0be81430b36130400f8161018e021c2ec84ce829b28c42a189451465031e011805f0cb215ec46085de80f7017c1e682a500f605340be81430b361654063804a80f70a94329807b0d2d05f632284cb0af10536011865d188904a60e0894d120e36ea090c0230fed01ee03d82a5006e08fc02f8653063e1a440138219028500de01b802c81e3046c1ce89ca817f0e4c07881950e3900de3408036814307040df8273081a0a9410a407b92c601ea01bc0370059021e2af828680f7008c02f865d0b360ca409882870af20f3462240378046017c32981c10cb2070c01b807b11820a1c265855f017e0f64043822b0b32166c3cf85df05f613049ac818114f6283c03a8a91136e2a54078874d08463cda03dc03700520484045801f0266008c03d8a7d14fe02844db84c10b1e0234507859915220c543cf8a9528c60f1c43a411b8046070c0cc40a18116007c099802300be070c2cd8143011a13cc27784f50342055c0a88a8f009226441a98a8d13ba0e5c19281c506ba1f1a03dc01f0046017c32981c10cb2070c0df80a30142011c024859b064a09cc0a185290aea15e412784f309de0f2c1cf8729159a056416682bf0fb626c45d58081153100de09080230cba070c03d80370c8a13cc26584f50af2053460e81d70ed20ca409484df02350536011865d038629f453f8a7b132206f408d8329006626da01bc07b0046017c32c81c30286166c0a6817d1182157c04385df030229fc4db8a7b129a00dc0198a3b132209fc8ca8199879a0f4c1a941818046028c40a417d80be050c2ca859b0b3204840be8a7d014206ea0bec65d00be050c2ca814d0af6146400f81550615053602f81430b3201ec09080230cba1da460e81bd14f901ee01181c103860bec3b0888b00f60e741a983d3139504860e081c3065a048417d8761111601ee0a681c1038608f417d8761026e008c9e6805f028615f42ca856100f610340e081c305f61d1c53f8a91136e264418a84eb00661d1203dc08b003e04cc011805f0142027c06c8a7f152a283c544816102b2016c03d94630bbe2a0c2118873089e138c2f988f108fd05360e081c305f61d8409b874700464f34045801f02661304025804702c218ac27a81cb152226dc54a8a0f0b160c54a318c170ef104de02f86530b3604ae3bf814282430cb4043801f0046017c32e81210b36050c2ba857909e613bc27a812b14f62ac45608ab5132a307405188010ed22b240b08a130652189c2888029069a2aea095cf1d038604aa090c32d010e3c7402f81c30242050c27984f5025204ae167903c8253011c329812b14f5048619680871e3a16642ca8121081a29ea090c1bb0142027c4db80f1141d046e70082cf1b7d021e00f802300be070432c81c31182) (ReplayFast.packedGroup 6 0x28dc503862101f6330c3f140b38b6e19743b783250f06106400f81c10386031c3a980b302aa01f41118e508167197428d80b2818f187c3fd86530806007c09986591562265455a8a610b02138c0da80690fc6278407881550a2a118c23940b383821d5c0e1875302321842033c05f016613bc0a1803300ce01ba059c03300de02cc00f403b806601bc00f80a1007602ce0b9849c814300cc037805f09de050c033c5a7025e0cda01dc0510cba00dc03d876f006601bc19287830832194c0e084030142019c28e83b70a2e1d5c01d85f301a6031c4cc899509c60fbc3a983951ae202ca069c1c10eae070c5648af905ae0fbc84b82cf1e6d031e0e0865d0ede106428e85170eae0edc0638aaf15960e5406940c7876e070432e876f0832147428b8757071e034c5588753018e0b3c79240d38c3e1fec3ad88db09ce06d42f983ef01a60efc05940d3865200a421540b38cf61eca01dc1c100a2197401b807b0ede106428e85170eae0edc019806f064a1e0c011805f0ca619641f68ab513362b3458784eb0ea606d43d887bb160a050c2ef81d915063c94167803a80cf0284028865d006e01ec3b780330386019c55a8acd15fe2c3c3a980df03c22a72033c0a1006601bc192878300a2007c0998067133226ac4cb899f0b02138c3fd861f01be03744c9898706be06c42fd873480cf01ec0198051003e04cc02f81c3036a034c5648b2f15c2168406f80dd0712050c5568a0709e60a24181835f00ce17ec5a58ccf0165034e05080510cba00dc03d876f0066106401180d30bf603c407a89e30f8627cc06388050512277a07ac0db01ba2b445508289018d03c61ef8aba81a7028430f87fb00f600cc00f813301a62ac455d816701ba44dc0b589e081a7028430f81b500a2197401b807b0ede00cc0378419003e017c3a983950f76050c27980d315962b64568858101ba13940ac84ad14f9034e063828901a6036c06e8aa081a70c94098802909ce034c06f916f14d604544f940d38c3e1fec2738a9b13be16041b18b96818f1d4c0e081c30772427a050c0510cba00dc03d876f006601bc1928783003e04cc02f89a1157a2cec5808ad3036a1fec1ca80a11642168406f814315460374279830306be27dc59985fb016709b440340a193422bac2758b010ca6100c00f8133037e0edc2f983ef014229b413c832122de08cc4d883830d422a8c4fb86b9166d02863fd81b500460704034826506c239cc7248e750fca0b2203dc03300de0c943c18051006e106400f802300be19740e081c3037e0bec11e862b01e20bd43a38767042a0e1c1e583a70b4e1a2c014815d0e52050c0ac82c7059a1f6c26c84ef01ba26c426b87c50252113c1828e5d01660edc050807b15d502ce4cf806914d502862bf85f300f629fc57c8af10dbe1eca03dc47d07de4bb2037c03300be021c03d831b00dd01ee028807a810f194c0a24051806600dc09083a900a2169c011865d00c10146019805102420f3402f806f828625b40984051806600dc011805f0cba07040e1832500a206242d3806f05ea2832037c0230cba0ea4030c76b0fe501460288033064a1e0c0118c1d006e106400f865d0ca619640df864509e613bc0988121070e0f3c1d483af058e05840ac82cd0b56037406d89b10a2e1b44199812920ea397409b8f21038206fca88835516b201bc030870680a3008c3cf4033806e00cc05084f500a2021c1d180b2810f0144078807b806e19744804051838200cc04381bf014209fc10a84f501a600dc00f802300be194c32c81c30286031c07a82fb00a203bc03d84c102c205641b68225070a192c36a830080f709fc0e081ab24c6093403d40f58cba257a028c0c7014213d40e08033010e06fc13f8215006e106400f81c305f601441d881a109a9031e02f80a109ea050c0198037004602cc1d482170fe502ce011865d0382070c17a8a0d01661fd2050c033010e00dc011865d0382070c0239195079e08f4a068033010e011c8ca83cf0386008c1ea8353038208f414082590ba20aa405080d3006e106400f805f0ca619640df87f501ea05c45f782fd1812211438b87850d9e050c2778129060a05340638e1d1b8a38242ab8abc829b106403c81ad1cba414423c814d15f22bac57a8ab107221d4c1b2414d837e1ea42108b5881eb011c07a80c7035a070c144802d2082412449a8f1881eb129453d8ab113762abc5648995158213ac186838b06be1b7c89a4033810e00dc011865d079a0a9418c811b063e1dac3fa83bf09b618d40a6804702e237f403c80f5156226ec019899481eb129407a89c91306273c4de825f02f103d632e876b01ea00cc12f8aeb15e62b2c0bcc35f237103d60e189a10d6e03d47984171808e2a5c54d89b9132600cc063414d810e0c7c00f8213068227f2069c65301a61dfc01b805f02e1034e0a68087006e1064011805f0ca6070432c82a50d16034c27784f5008e465415483d50da202143ee81291bca1a04704414d806e197428b8087004607040e18029029a0a948ca83cf047a50342cf82a50a6a1e320a6c0370cba146c00f85d90832194ca23869081a7017c32e84288167017c32e876f0f020622043c6530dc613cc35a869680eb19743b784bd03b500de02f8653006e095c1008037806e194c246805f00ea021c2cd814309e602cc0a68691064a)))) (q (q (ReplayFast.packedGroup 6 0x19743b4803308360efc0ff8713067e18e44418dfd006202944d081f90ead012e02f804b00b304bc0a1405191ea2f3a025c3cf079a017c0e081bf042a050c2d280868077070c0df82fd00be2fe40a1403380a2012c02c803b038606fc2fa8051009600ec019801f00be018c03387c50105019e028804b007600cc00f805f037e08dc03380838286166420c80de80cf0164277854080c7019c3e2806280cf0144025803b054a00cc02f81430b32044408987810e55018e02c84f309de13d4042807d0252397202cc051009600ec1528033003e008c02f8653038219640e18059091a16640a184f309de13d4023806700c605cc263828707821fcc1288695232a0aa41e786d106a60ccc09483050106027c03c40839b5a381c2378e1280cf0144025805f00b200ec2cc814309ea011c279863680c7017c02c803b0b32050c3298051091a00cc011806301c2026c1998067052615bc2a240678a6a0f742b94063803e0144025805f00b200ec2cc814309ea011c27982a50066197432981c1038606fc60086950e5246542b983cf0a320bdc0a9810e80b30144025803b054a00cc00f805f0cb2044408981530e560164a558b9480b301440258033003e144c20c84d680a300ec02f878a809700ec2d38033003e008c02f86530cb2070c02c8109028613cc27784f50096020c0ac80510f8a1b441bc806680a300cc02c8109003e012c0ad815900be00ec2d3814309de13d404184f302160a94011817f05fe04a4135812500a2144404680a080a3007c09981bf01d609ec0288717079e06cc8be80628097007c0ba801f02e6008c0518333007600cc02c810900be169c0a184ef09e6194c0df82370252049406e832b0d2a09cc02582ad013d028e01d805f0b4e050c27784f30ca619640df86d101460d0c11940a382e6007a02cc033024a0162034c99314be01a454e4059883200ec2d3805f0382070c0df80a100b20bf406d814309e613bc27a87c508ea08dc03e81290b9d028601d85a700be03740a1803b0046017c0df84f309de13d4041809b046e01f405081290e5e1f5a050c1c10b9d026e27784f30076008c32986590f8a1cbc04d40598076169c02f814300be00ec00f80eb02ea008c329865d00b21d0c3ee82a50cb213cc27786490da1027e0168ed1048641fa02cc03b00be007c075817500461f6c9c4865d0ca610642d3865f0cb206fc0a184f309de13d43e28695064204a4113905e8097194c8cb842320a100ee069803b013e012c10980a10066027c21d8645003e0164019803b013e012c05080290afa03b400f80230222043c2ca85690ac64f344258165070e05841b680e9003e04cc0e081c3037e306c38b8041023a207c4278b4f146247fc3138196813f028c063803b006647ac04f810f03fe03c618c85d081470284322803b0066007c078859b0ace011c07a80a30ba103d601d81fe81e30284322803b0066007c20c80d301bf144c26a40d3814200ec019865303f9031e01d85b0816714240b040a38632016408740a18076017c329812a80f70f3c1ea835280cf174c1e783528077017c27881430066007c02f81930b4a04440cf93c9004619740e081c300760c5c030cbcd05ed014601181c306e60d4a01dc59d0b4a03a2019c02300be19740e081c30066064c01d82fb0f162f3201dc05f0066064c32e803b0f161daa01dc03300be064c011803b00f6168c3f983be807700cc02f878b00a200ec02f80330326018403d871300ce023e225806e80f700cc278892a80c300cc278805f00c2050c225803280c30144561803b006613c402f8193003e04cc01180611376050c2ce8713157601bc0f385b3159201ec557808f157e0db40a983ff13c20d8c0b6408f8f2e141c87c407b803e0544072406f838206fc78b8f0b03f2372a030c03309e21c12028c03309e2017c0a1805f0066064c0288a410d1e01841df8639159200ec56185a5008626ec0f381ab013e028c4ca8a7b04be1a3456086df09da0f82030c4f10046017c0c480430fe9014601d803309e2017c0c9802300a216cc0a180610c721c4c02f8067887207040e181190ead01861df87530d1e296a028c03b006613c402f819300461e2c0a185a503ce18e41df87510fea295c021c1c1037e0f341e78042807700cc02f81930046197401d8b3b0f160182021c44b042900ee02f803303261f8401d878b077d00ee02f80330326010c528803b0cba1f843b784f100a21a1403340519662007c01181bf02be0fd410d8aa306ea0de45368b37038e1e447f440438076017c01981930fc2014434783bf00ce1694021950c80cf2cc432e87e10ede2af401181c10386019c5698797215a40e41678f4880cf19743f0876f003e054401b405189e2007c011805f038206fc0af821b02360f5410a844b028500ee02f803303261f84278878b02860efc2d2859d01ca19743f0876f003e054c01bc1db1e4900ce00f81330ca6070401b803300a201bc192878300f600ec03385b70142100c0598aeb13422cec5808a6d09ce01a4063815702aa289c4fb87770bf60cd4045808f041d031e192878313422c0403487fb09ce06d432c8463166211cc30c85ed0a2a2c848a880dd005204544fb40b38b6e19743b783250f0610640e081c301662b245878af9135629dc271858100d2031c28d83e4818f007c099815702aa) (q (ReplayFast.packedGroup 6 0x7042518ecb1b6601bc14e40418046017c9b5804080c30164017801f0ca601ac27b8061232e121403182ea80c30704030825100b200cc017806b09f6030c322805f094213dc00f81bf00f60584031823b092208dc1308a5d14ca263c53882211d96091414e407b8382194c0df803712921a52035c1c100c2094402c8033003e194c32c81bf08c2018c0b0815b006e25240b980dd01a226c420380c30da2019e118826280c707040308251006a0164019802300be177c8e1856f0fe623d403180c3179d018e017865309fe16c4152806680c301640178033003e008c02f865d0ca619640df8c3524fe026405c869f007613ec06083cb02c205642308403175608dc3ee80db01ba177c0948743060a02043598a9b15422aac2008a5e806b016408b8035005e13f427b84ff01320c6c011865d0382070c0df806312921a3c1e7806080c700cc0e08251018604fc0118063019a4efc46788f480c700cc061802f09b2007c09984931492263452a8a4d1412294412f86e10c3a06e443b89e4806b016408b831b0066106c01181c1037e00d40318747025a1b04a0d83cf015a23d44a4806b1d5e3bac06688b6806b00cc20d802f0ca6070432c81bf0dfa140427c8949014e11842019395018604fc03d8a3b1322155453f80351b6901ee019841b03820a742518ecb116e03346d9806f89661084573406380b2045c18d80330836008c0e080f304a2018c17887f711ea2f3c035c0330ca6030c033c7830d29018e0e0803301e6094400f802302ca04b4a0d82cd079e23d406880c31df501660178033003e008c0e0819d020e067c08480630dfa019c2d9825111ea0164844406780461974a0640638212007c0cf810700461974a06801f033a041c0848125038206fc4a4819f049a008c2d9802d0386018c033908900d616f416182d11bf207e4520406b952a251c53d40678066106c017865911ea01c438684fd09f22a545438a8b0aaa118425c875321a1018e019841b005e196403188f500e213e423081fb05a23b5a031c1c3037e36dc77d8eaf1dbe07e41688a4080b30704019841b25b9010e01780cf04223132017c05f00860164017404b84c208c452e4043805e017c342802f00be194c0a185a702710106175801e807700dc019839f023e1a7a01bc023038601ea017c05f0cce00bc00f802300be197432981c3037e00dc01d81530082010c39d80e918020c5c1e6810f174a076c3b58f250fea0efa021c04100be1ac2020c6530d2e007c01b803b02a605cc01780330cba194c0e181bf008209fc06a80ad0086072c39d80e9063e3002021c0230cba070c088862b03b61dac7928baf077d010600f80370076054c01981c1037e029c02380f11846174408780c3063e03a40e580828077008c020801f0076218a020c01f0076058402f865d00821d243b387690086050c18c80668083007c01b8173005e017c1e683cf03421abc0a180d501d21674123403b803e00dc0b981750066008c32e81c1038605440aa8353102a0f3c1d1839d015a1da408780d50186012c0318ee11d860b3c74d403780be050c07280e30382070c0df830b0b3a14ec2958539006e306c3b6884d037e070c0e08c1b003e008c02f865d057e275c1e5815f141a177c1df802d03863c94824907b0206415a01bc0230cba1d9ca128c42805f008c01780410fed00be017803b091500be01780410076017c0218319006e050c2ce81fe808719740e081c305ee272c0868766806f008c02f865d0ca60f4c18b87410fb500be020806b0076007c011805f0cba194c0e081c302b20e143ed8143006e0f443a0802f062e0bdc2b489ca805f194c02f8023003e01ac0ac83850fb619743a080370b36165c2be8717006601bc017808d011e010c58d874d163d010e0e08087011602541288042811f28c43a68a36810f0e2400f81330902305c043408d95b61d345704087803e04cc04389cf017e00a4114408786121dea017c05f0046007c0358159070a1f6c38b803302662ae44dd8ac3155e2b245098623005e021c5c4931310e9021e50980331572022c04882a104ea2652037c10f0cba1da402f8023003e01ac0ac83850fb60b540198717066600b40378ab913762b0c5578ac915762ac431187ff0d0e0e3c26e894f12b224a48c185f308262ad435f8ac080df00cc20b81c310360b3c33440378cba1d9c0968117077e00dc2d2812f088501ae01181c300d5010602f80410285018e22682d31d21012e01980711da5010e54a8a910e9a29ea020c05f00460f2c3ed853b0afa018c025805f00460f2c3ed8717079e00ec00f865d0ca61d0464d80430082035416c40418096007c1e5803b00be008c3ed8c9b00c61c5c1e78387006604cc04580a7015a03641d283ad00520724020802f0246213c90891ff12b21dec58d84811461010e019865d0b2e010c088806f015a0e941d6876f03b60efc047813c80df044401983cf01aa48d403783ad0752030c041c1db1d2101be088865d0382070c3b382fb03b60efc037813c80c7012c02f83cf003e06840a18063010616740218c9b2469020e01d808300be008c1e5814300960f5c3ed408380c6017c00f81430342012c1e7859707a2011c64d80d480c7017c1d783ab003e050c1d3803b033e068402583cf079a07040df821501ae018c033c59703fd018e0df81c1042a) (ReplayFast.packedGroup 6 0xee01e805b006e009c0178653038219640df803b15062eac01f80c504a100fe02d81bf046e00cc00f802300fa0ccc585803f014e05440a984bf159900fe3638027150600c401981bf18660954130403d80b600dc0138031005e00cc0118653038219640e181bf08ce118401e804b046e140c3668bab086e0e0c05481fb04660f3c11e81ab0fee29ec06188f51e460b3c75f403d88ce00ec019865908c200dc01786530da200f428184410d6500f632c865308ce1b4401d803308c200bc27f84030d6500ee02d8037006200bc00f802300be06fc350823702521f741998379079601f40ac80c5035500de0178033003e008c02f86530382196401e80410d2a258427f84f708c200dc128803b183a029c0d0811f03ee0f5404286d10fba04a418286b31d061a9403f4037806600bc329803d00821a5427f84e9006e00fc01380310c8a008c51d80a90f0e37e447a802d0fe60ef446780c300ea36ba020c03d006e00bc0eb804109fe019a020c027151e00c4019801f0266008c0208991015206ac3fb8a0f018623d45d38a94807b00dc01f8027005e00cc0e084fd0a0200d454380a900f237e433d8322806b00bc2808033003e070412886350342029a016c031006618c447a4027805a00bc11f80330152031405c8027006e0162016c23f006a00dc01e8df9007e0144161806300c207e40164063806e00c4019806300ce030c02081aa80cf00bc329850104fe1a44152919480c700bc32986950a02137a030c031005e00cc32c84ff09ee030c23081ab00820182028c03f007a0b2a01fc02f00664b9a01ec035006e00cc11f802f0062008c3868e91007a23d425e87f30fee0f341e783a9232a076c3ae84e8807b1c3401a8033005e194c32c84fd09f211842018062806f00c4017864502620ca437a4035806600bc32c81bf1a0200dc28084f907661bdc230918f0642021401a870d046100de0198d01005e112401886450046194c32c86950d2200dc27d848300b2032c3f983bd119e012c03a805d1d221c3402840378ca600bc22486910066340411f80310c8a008c023803511ea1c3476587f30fee0ef43be83cb058a075440c40358cbe1974329865903a500c60198659005e00dc27c8461003e140493f803509fa011c3298403038206fc1288031007a137c01f86f70dfa1384131403f8e1a36ca01ec0310066007c01780370a0249fc32c84f908c213f420b81c104a207ec01f8035008e0a048ca8319063e046c038803d051225ac56740318066007c01780370a0249fc32c84f908c213f420b81c104a207ec01f8035008e194c201802300be19740e181bf00ce0214018868b0502465418c831f0dee0f4c08d8e5f0fba0c14034873d13e21adc0588938806300cc00f802f006e140493f81c104a2196427c8461006a13f4023841709be36dc7058e15006212d44ce4067805e00dc28084f9037e019c61b871a80cf00bc01b827d037e0da2030c031131900de01a803f006e01660198659005e13ec27f84170ca607040df86950d2209fc1528215018a032c12888f500960174028c023038606fc028812905fa0ccc0714051838240ac34090da809700bc27d86530cb206fc05a4037807e00d401784d90066007c01181c10cb2070c252927f04a223d401b831309ee10d4224846103f6012c16580c30062067c4ce898d132226ac4c189a5026a09743118399062224dc89a918306ba1fb41a98331132d00c60198031150e28ec3c38e0b096a3852018c0330126271452680311bf1012e00f802f006a00dc1898449037e0aa4020817b04f20f4c1a08232806f00cc0e0801f24fe094401f88f5006a00dc02580471bf1012e01781c1086a112470586811bcd010601783cd079e301c8ca403f80461fdc1d7803e806f0704019801f24fe094447a8ed30066070400f927f04a223d40df8041005207cc01a802f0c8a008c02f804b00a2128429682a5042a0f5401b8059017612243ee908b20c241b425a855c80b3012c161802300be194c32c81c3037e016436782fd0fb61cbc07440599cbe099c058898e80a30b0c0e0802f0066194c32c8503010a1b4421f8e5f053a022483f404b838209440178079132213dc05880851cbd01060e08033003e49fc1288035005e008c3298659037e012c26f804109ee021436882610186067c3fb88f51cbe099c05882c31321012e01a802f11220704019801f24fe0944025819f007e04ea025c1c104a200cc01187f711ea37e2020c9b5131e00c451c403f806a008c24b403580660164017803509f6029c32284f901da07040df8251018600fc11d8487046e09845348a0b14ba17a4538403f805e00d427d80590066029c0e082510186191402f84a109f2012c028403580b200d4020802f089200fa025c059003e008c02f87f30fee1e7c1788161022e15bc2ef403f806600bc281803f0dc50106019865908c200bc32981c1037e13f41d985010806029c37b82510642030c042804a806b01640178033003e008c02f8653038219640df803500c213f428084f90806029c230804100d615bc2ef816102b600dc05b80db1292030c9c485d30dee019a035c0330cb200bc27c84610082140427e8645113200cc05384170046070412887f301862f3c019865908c2105c0e0825103f6194c201807100c62a1c211876305a23ba2031c033082e))) (q (q (ReplayFast.packedGroup 6 0x194481680290112030c01f92f31892029c07782c10aea05d4a83867900920a7c1bf837b0516228c2ef887d0c021b545ac912b2099012607585ff107500ce01680070cb602845eb902d00520224061803f01661fdc03682c105c205d40af832d06e603ac28e828f1156448428688d5041a502404e8049083a0dc482785bf0cf2419a016c0a100520224061802d006601c62ef863f0bfe020c64d40338bbe18fc0bb85ff0106039c14f902d0fee00fc00485ab014a19e45fe80a920c500b6050902d011200b48ec8173006500b605080c300e200fc00492f3080a05d40af832d06e60de41ee8679209a418c1538523222600b45fe809111462d6446b877110fa198c9c89499180501c6816806303da07cc0f882c122c200fc077817502be0cb41b98379051e0f74451887d0cf241340388c0280670d4c1b98032808b082402240a992121434291904c814b030403d94b6814319e405b40898052067403192cd18d603bc0ba815902b60cb41b98375011202942ef86411ae618049c680a0811316ac01f80a924ee0b04147911d115623ac890850d0a3a4e240628089209a20a472b40898a9e12cc0448456818b19e4a6540c3a2363ec2060d02d00c64bcc19380ee817f19e405dc67d2111027e0ce809f24f902c633c80b0817319e483b40b78cee419205ad0d70cee4352058c67d1e8902b633b90b2814f50241258c49041a112c05386970f020be2012c0250aa2041204fc15b06ee027a033c55329b6019ca674045808a11c407740a1814230d2054c5df0c7e15ca053cc49063a502410694570d2e1a6406286632681029609282f303223aa410282ed0032067412940a385820502050d33324fd027e61f83528137015c0304093a116024c72f4011811242440088e62813305d40ac4051802a54ba01ac051006900de1698553003a204401b92b8812b23ac5f9409380a600462df846f00224c0404b405196ea31243b0805081234a24146408f82c6483a046c6010c0a4f0201ac04116ea10f4680814b18920834a04810b006a2fd2045d0870cee4232011c2ed004603ba044c0531cc502160298e5480230044042408780222342028c43100a10216237910d1051020e2388130810319dc791407d85b60b9403e80ef06fe0a4203fc27903d900ee1f3803a80fb0d2c1a2400986fa002203dc51103b901e679a86771e6d01de76b86771da501d6216905280e30a9c831405b80b64a7a037c0272079016e28e852300b501ae28e805a805b0a9c0164005843e11ec002405d91aa44849ba83710a1601742864069a7124c1c8ec4067830a080a02ec6150bda1604271863a80b7418c026905e80b311ac18740359a02324422e4005806a0012025c3e700b5010e83b867920b900d6881829f00ed00b65c581ce803f007c01c81e4803f3d940c68f671ed2007c025805929e23d2c157802c803f012c02c94f1006a3d2c7b382af00ba010c33583e7003e4d34a9a877d0a8e1aac2698143082e1f5420e8b790a3a50ea021c2af1ec640b41f387f70cd6007c380934d2a6a1df42a386ab0ed2050c16083810faa0a7c20a8b78806b3d2c02c94f100963da4021803480cb03bc3e882bb07b900d61578f67005b004c25b8eff00ba00b46508e9f003a49942368f6c805b40b497986650efa00d435581f3040e0c04077841d064e14740164043a9e23d9c38483e70085018e12492be80c30a9c005845280bf16fc2a98017238d01767b195211ee1016e388804280b33daca78818d06de3d9a028c20d028d012e9ee8f56803f007c9b44043803e458a020c01f264500fe00f913c800f007c003403d803e2f9201dc01f045a452201bc51d01f900b6380802d0efa50ec8ea8547053e09bc5e6403583da1b643be866504ee22a2019c3d3229d00c628e82b4805b007c016402f85ca11da016c665246d00a600f9140804f007c8ab402381920814022401f807e008c01b802f006a13dc27d804909f200ec01380310066007c1e7827303562a3c4c8802d018607a200fc02f006a191400f82b3007a00dc27b84fb008e012419284f9004e194c0e08659038606fc07782330a5a0e1c367825105fa2a3c0168a7901fe00a200fc03d004600dc017803509ee13ec024803b003e06fc72e884504f208d2011c037005e00d427b84fb009213e4013802300be1a8401f803d0fba010413982790ca9010602f86a1004600fc01e87dd005e00d427c8027038206fc11a82510ca900f601a81c1079630b401e403f806e00bc01a84f709f6012401980a902de029a016c027151e12644c88033150e00ec01784d9003e04cc01188f5005a1e7c50780c314fa189462f4035806a00cc32c8461007600dc013802f0ca60704224918f0a06032c062804b00ba39741288473150500d6019865908c200ec01b8027005e194c0df84fd0a020ecc37b803508060c84541808508e6397201dc027005e06fc02d803f0076140437b8035046e087201fc037005e010c01984fb007e02a408f80a6807f07041288037005e112427d804709f2010c02d80270066008c0e181bf151e264401e8387079608cc52e806513ba036c53c80ff005223d401687f301861ca4398813e8053009c4c881b5093200dc014802f09b200cc1e1913501860c0c1c68a7a807b00cc01784f909f6009c4c88a8f006e00a4018802303561fdc06188f50785) (ReplayFast.packedGroup 6 0x419416080668007000c002911a8017015c00740058006001461e801323990016002800b02d20032007c4b50042205c208887a801b000c00680110172008402b880f11ce205c25a86792392119c20891e520a50036002800d00060084007801180525534001400faa5e4882006d13f0005002e20f8002800b31fc001c005004e40f40138ecb0082000c013905c8007009c0058003001a004c61e904c801b009c014905b187a41340078e57001a004478e400f8b7e015c414808711da147440b8bfd003a0a7c9888f1c8017009c82e8003004e00a482d800f001637ca007c00f29fe4182008c057003a54c4a708817110a22ac00f890917da05cca4091c0801f16fc02b8e0b0066003c25c829f054e4b0c0188e0c801f382c04a8bbe8007009c833806f000600160138fb0800700fc0138041000a4134765905d1cae00446f9800f1e3a000c7b38173002a416c2ee8bf6802b37cc0078f1d00063d9c0098051110a22ac4aa8024801f0054009802920b6015c028809b101e205c44288ab11ce242400c8f6717da0a7c1a08069024e0cb400781b6803322c4885806a8023010482e80131d9600a482d8057001a3c74001801d2a6200dc7b38817110a22ac832890917da0a7c034832d008a003e14782c117bd0036014905b024a003c831800d05764f0a007c1250e2e148c0079217251a14342a38f670b5647d41a091d905be31b2007c2a700264a4a006c125282e008a002c02700824134765905d009e00146f9800d20b603dc0309062801b013c0078015101e20b423786c500b50016020905d209a00a4765804f001e416c237800d1e3a0074002805a801b416c7659061024a11bc029800f0972307c1fb88e3083a20ac883804707fa02bc28e808f00e500160078004800f55548664001804e0004003834b0e22018c08082db029203ba000c00120ba02e4000c001207a107c000c00728ee000400f8039001a00440178709205a00f47d8904d0026006c0249062802351dc006905a800300e4350800d28ee001c3c7804d1f6200b43a38709007a000482680130032418c153852317fa242446b894b0022143490b83fd00863c7200cc709007a006482640438b6a152c02c402d800e003401c9477009a3ec4350878f008600fc016801300ba19dc86f82a70a462ff4484894b1732485a02ec0131b02438c153852317fa242446b894b242e14349c883fd0b6a160402c404d82661e3c7e38d791aea4334384803d215e004c02690cf054e148c5fe805d1212252c45588a6809b1c2401e90af0033004c34d804d0f9a006201cc00d28ee001c017803920b63ec482f9063054e00fc826852317b500e6816806325e60192017d53d001b51dc003911b001a00bc01c801f017e40b4384803d003619e482990870026012645a928c807300340038039017d01161a381b705c230ea01cc709007a40b434d806325e600e40db80ef0fa61ed40228049227e19e48298f23015637e2024c5ab009a1df41ee851d00f60a7c28688cd170101160ce809880871f34381869b00c6010c0f881ef0496082c0db8c5480871f3433587030fce06dc5ec402fa8ee553200dc2dd06a21f4c16e837307b9006628e806325e60f740db829f26362ff42d58ea0801b446ca3b8007017e003400f954d0cf200646fc8c3d235a414c0018f228033002c00d8ba3081e3652006d02d001a2f5c017400daa9a19e483f8df900c64bcc00581b7007e414c210846d23c6003446b88d300a62ff488f80191cbd0046179819d07f62f7c2a392a9033a004493e403997ae40b4017d2f3281208348d681b701de19440ba80a702be05642ea809d189a050a012c173068211c48a74019853e01a2008cc41036d002633b867d20c1001e0138043004e004400494770bce0d6400c895b098a2b5c0034019a8ee00241ac85e70dda007c2e1800715ae0cec20f4017807201d2008c2af017e54f2004c019055e54b400c82af004a01140148009002e00448384017a9ca19dc0494009804a00fc017800903d60abc02480791be2413c00b80852505012601f842e808b00641578045016a0abc5f54045803200a40228049055e54f2024c019004a07ac37682af00921544aaa806d0cf2397a036c46f00a6025a024c2af016100be003865b17ae040414d802e808b00fc826803f239900ce70586771c1d00b605690b0804b001c0b9865b0692040414d82db01de092403f92d48033009c02180270032411400c86792079006602485ab008a00cc00c902d17ae00b483092f3189203bc160817500490126019902d008a00640038bd70cb600b43fb806d05820b840ba815f065a0dcc14780eb115614748909061285e3c8a00cc19d05e60062022c02d008a00cc041800707d201c4003865b02e60674620819105e60b3420281bd06e61df402440838b5600fc0048089205a1fdc830911b205a16ac03192f3014a03bc0ba80251e4615442878909115a2ff41448082804b3c8c2a88025223a06149524089833a310417983fb18de151c0ba850f02b22424196837306f222b41ee808322363f2a041d113210d01160169061006600b4816803f013e018c97980ef02ea057c1b9837907ba414c7918df90156421a019c02d01764182016c029014240b40168bd7006602f40b98845008a0dd40af808d0bbd00ce019802d000e196c32b80a117ae)) (q (ReplayFast.packedGroup 3 0x7cc61f8297053e134c6018417110a107446a9391011500160078029000a0074076874700260044a72801300ae4a0ca734005801e00a40018005009654ea002c7110aa603b43a38013002e19340028101058253a400f91df056e154c3a3845b0d560c0420e943b0a46549200bc0ed0026006401d91cb002d00661a5871101da0b0403e94e907aa007c1a791df25de1f64002873704d1005e8328f671e3a01540c3801d0aa60ac4a6d80a320c5003e00680bf001d005601480348023419c832905b1e3a37cc02b805e801f000c157953d002e00361578002800b417478e8df320b6418400e82ef00ae007c07c834f2396) (ReplayFast.packedGroup 2 0x1040008027029e1ab2000c29500020034a918041001a000c83d94ed0007000c1578077001e004c002800b001a00142048029000d00160018005055e009c8324005800a00540044005800a00a400780032a761d1c009808105ce0a6401592cd248211a40f7933f0d56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45320 : (runProg 6 (evenMask 217) (s45320,get4 s45320 0) p45320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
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
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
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
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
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
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h69 h73 h74 h85 h111 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s45320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u48 (R u32 Z3284 32) 48),Z7579,(R u1 Z3 1)⟩,⟨Z1018,Z4178,Z1018,Z1018⟩,⟨(R Z1760 u66 66),Z5145,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2376 112),Z6830,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3491,(R (R Z7679 u21 21) u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),Z4384,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1948,Z5583,Z1948,Z1948⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7017,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z534 u9 9),Z3699,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1413,Z4598,Z1413,Z1413⟩,⟨(R u112 Z2076 112),Z6262,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),Z7296,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z716 74),Z3886,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1559 96),Z4807,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2247 48),Z6593,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u116 Z3086 116),Z7445,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z7609,(R u1 Z101 1)⟩,⟨(R Z1119 u21 21),Z4222,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1822,Z5197,Z1822,Z1822⟩,⟨(R u48 Z2408 48),Z6882,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z336,Z3551,Z7707,Z336⟩,⟨Z1309,Z4442,Z1309,Z1309⟩,⟨Z1969,Z5951,Z1969,Z1969⟩,⟨Z2734,Z7073,Z2734,Z2734⟩⟩,⟨⟨Z590,Z3758,Z590,Z590⟩,⟨(R u96 Z1451 96),Z4650,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2141,(R (R Z6402 u21 21) u85 85),Z2141,Z2141⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7338 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z4026,Z764,Z764⟩,⟨(R u96 Z1601 96),Z4915,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2281 112),Z6710,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3133,Z7492,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z185,Z3399,(R (R Z7636 u21 21) u85 85),Z185⟩,⟨Z1155,Z4266,Z1155,Z1155⟩,⟨Z1857,Z5258,Z1857,Z1857⟩,⟨(R u112 Z2478 112),Z6951,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z383,Z3615,Z7762,Z383⟩,⟨Z1360,Z4498,Z1360,Z1360⟩,⟨Z1999,Z6026,Z1999,Z1999⟩,⟨Z2775,Z7104,Z2775,Z2775⟩⟩,⟨⟨Z632,Z3831,Z632,Z632⟩,⟨(R Z1490 u21 21),Z4698,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u74 Z2181 74),(R (R Z6454 u21 21) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2996,Z7381,Z2996,Z2996⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4082,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1636 32),Z5062,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2313,Z6771,Z2313,Z2313⟩,⟨Z3176,Z7521,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z257,Z3447,(R (R (R Z7656 u21 21) u85 85) u119 119),Z257⟩,⟨(R u32 Z1210 32),Z4322,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1920 u69 69),Z5298,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R Z6979 u21 21) u85 85),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨(R u74 Z504 74),Z3660,(R Z7792 u119 119),(R u74 Z504 74)⟩,⟨Z1395,Z4550,Z1395,Z1395⟩,⟨(R u48 Z2039 48),Z6119,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2797,Z7126,Z2797,Z2797⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3869,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z4744,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2218,(R (R Z6486 u21 21) u85 85),Z2218,Z2218⟩,⟨Z3035,Z7422,Z3035,Z3035⟩⟩,⟨⟨Z944,Z4142,Z944,Z944⟩,⟨(R u96 Z1656 96),Z5100,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2343 u111 111),Z6808,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3211,(R Z7561 u119 119),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u112 (R u96 Z3310 96) 112),Z7587,(R u1 Z36 1)⟩,⟨Z1023,Z4190,Z1023,Z1023⟩,⟨Z1765,Z5157,Z1765,Z1765⟩,⟨(R u112 Z2386 112),Z6851,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3500,(R (R (R Z7683 u21 21) u85 85) u119 119),(R Z299 u66 66)⟩,⟨Z1255,Z4394,Z1255,Z1255⟩,⟨Z1954,Z5712,Z1954,Z1954⟩,⟨(R u116 Z2671 116),Z7030,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z545,Z3706,Z545,Z545⟩,⟨(R u32 Z1420 32),Z4610,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6298,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2930 113),(R Z7316 u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z736,Z3980,Z736,Z736⟩,⟨(R u32 Z1573 32),Z4821,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2254 48),(R Z6614 u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3094,Z7452,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z141,Z3359,Z7617,Z141⟩,⟨Z1137,Z4232,Z1137,Z1137⟩,⟨(R Z1843 u52 52),Z5213,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2456 48),Z6896,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3559,(R Z7729 u119 119),(R (R Z349 u67 67) u69 69)⟩,⟨Z1322,Z4458,Z1322,Z1322⟩,⟨Z1973,Z5970,Z1973,Z1973⟩,⟨Z2754,Z7082,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z595 74),Z3762,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1458 96),Z4662,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2164,Z6414,Z2164,Z2164⟩,⟨Z2978,Z7343,Z2978,Z2978⟩⟩,⟨⟨(R Z774 u111 111),Z4042,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u96 Z1605 96),Z4926,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2292,Z6720,Z2292,Z2292⟩,⟨Z3146,Z7499,Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3427,(R (R Z7641 u21 21) u85 85),(R (R Z190 u66 66) u67 67)⟩,⟨Z1180,Z4278,Z1180,Z1180⟩,⟨(R u116 Z1863 116),Z5262,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2485 112),Z6961,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z391,Z3619,Z7769,Z391⟩,⟨Z1369,Z4510,Z1369,Z1369⟩,⟨Z2007,Z6050,Z2007,Z2007⟩,⟨Z2779,(R (R Z7108 u21 21) u85 85),Z2779,Z2779⟩⟩,⟨⟨(R Z640 u9 9),Z3848,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1504,Z4714,Z1504,Z1504⟩,⟨Z2191,(R (R Z6461 u21 21) u85 85),Z2191,Z2191⟩,⟨(R u51 Z3004 51),Z7397,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4098,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5066,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2319,Z6776,Z2319,Z2319⟩,⟨Z3182,Z7534,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z263,Z3454,(R (R Z7660 u21 21) u85 85),Z263⟩,⟨(R u32 Z1218 32),Z4338,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1925,Z5306,Z1925,Z1925⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6987,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3666,Z7798,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1401,Z4562,Z1401,Z1401⟩,⟨(R u48 Z2047 48),Z6126,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2807,Z7135,Z2807,Z2807⟩⟩,⟨⟨(R Z692 u10 10),Z3874,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1531 32),Z4757,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2225,Z6498,Z2225,Z2225⟩,⟨(R Z3047 u115 115),(R (R Z7426 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z967,Z4152,Z967,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5110,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2348,Z6815,Z2348,Z2348⟩,⟨Z3233,Z7566,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3323,Z7600,(R u1 Z42 1)⟩,⟨(R u116 Z1034 116),Z4202,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1787 u33 33),Z5167,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2390 112),Z6855,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z309,Z3512,(R (R Z7687 u21 21) u85 85),Z309⟩,⟨Z1281,Z4410,Z1281,Z1281⟩,⟨Z1958,Z5743,Z1958,Z1958⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7056 u21 21) u85 85),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3716,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z4622,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2110,(R (R Z6353 u21 21) u85 85),Z2110,Z2110⟩,⟨(R u113 Z2937 113),Z7323,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z740,Z3994,Z740,Z740⟩,⟨(R u32 Z1577 32),Z4863,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2261 48),Z6645,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3108,Z7460,Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z158,Z3380,Z7626,Z158⟩,⟨Z1141,Z4242,Z1141,Z1141⟩,⟨(R u116 Z1847 116),Z5227,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2461 48),Z6927,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z354,Z3564,(R Z7737 u119 119),Z354⟩,⟨(R u74 Z1339 74),Z4474,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z1977,(R (R Z5982 u21 21) u85 85),Z1977,Z1977⟩,⟨Z2763,(R (R Z7095 u21 21) u85 85),Z2763,Z2763⟩⟩,⟨⟨Z616,Z3810,Z616,Z616⟩,⟨Z1473,Z4674,Z1473,Z1473⟩,⟨Z2170,(R Z6434 u119 119),Z2170,Z2170⟩,⟨Z2985,Z7351,Z2985,Z2985⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4056,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1624,Z4971,Z1624,Z1624⟩,⟨Z2304,Z6735,Z2304,Z2304⟩,⟨Z3154,(R (R Z7503 u21 21) u85 85),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3433,(R (R Z7647 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4290,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1873,Z5266,Z1873,Z1873⟩,⟨(R u113 Z2509 113),Z6969,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z400,Z3635,Z7774,Z400⟩,⟨Z1375,Z4526,Z1375,Z1375⟩,⟨(R Z2025 u111 111),Z6066,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2783,(R (R Z7113 u21 21) u85 85),Z2783,Z2783⟩⟩,⟨⟨Z647,Z3859,Z647,Z647⟩,⟨(R Z1513 u85 85),Z4730,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2204,(R (R Z6473 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3009,Z7406,Z3009,Z3009⟩⟩,⟨⟨Z920,Z4114,Z920,Z920⟩,⟨(R u96 Z1646 96),Z5070,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2329,Z6796,Z2329,Z2329⟩,⟨Z3191,Z7539,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z267,Z3460,(R (R Z7665 u21 21) u85 85),Z267⟩,⟨(R u96 Z1229 96),Z4354,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨(R u113 Z2556 113),(R Z6997 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z518,Z3672,(R Z7812 u119 119),Z518⟩,⟨Z1405,Z4574,Z1405,Z1405⟩,⟨(R u112 Z2061 112),Z6143,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2864,Z7147,Z2864,Z2864⟩⟩,⟨⟨(R Z697 u10 10),Z3878,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1535 32),Z4769,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2235,Z6561,Z2235,Z2235⟩,⟨Z3052,(R (R Z7431 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4160,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1725,Z5133,Z1725,Z1725⟩,⟨(R u48 Z2352 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3250,(R (R Z7570 u21 21) u85 85),Z3250,Z3250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3328,Z7604,(R u1 Z91 1)⟩,⟨Z1107,Z4214,Z1107,Z1107⟩,⟨(R (R Z1815 u67 67) u115 115),Z5183,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),(R Z6874 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z325,Z3531,Z7697,Z325⟩,⟨(R Z1304 u73 73),Z4426,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨Z1963,Z5800,Z1963,Z1963⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7064 u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z565,Z3733,Z565,Z565⟩,⟨(R u96 Z1444 96),Z4634,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2134 u73 73),Z6374,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2958,(R (R Z7332 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z748,Z4010,Z748,Z748⟩,⟨(R u32 Z1581 32),Z4904,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2274 112),(R Z6694 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3128 u57 57),Z7471,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩⟩,⟨⟨⟨Z162,Z3393,Z7632,Z162⟩,⟨(R Z1145 u85 85),Z4254,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u116 Z1852 116),Z5242,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2468 48),Z6936,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z378,Z3591,Z7747,Z378⟩,⟨(R u74 Z1349 74),Z4482,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z1993,Z6002,Z1993,Z1993⟩,⟨Z2770,Z7099,Z2770,Z2770⟩⟩,⟨⟨Z622,Z3827,Z622,Z622⟩,⟨Z1482,Z4688,Z1482,Z1482⟩,⟨(R u74 Z2177 74),(R (R Z6450 u21 21) u85 85),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2991,Z7363,Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4070,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1630 32),Z5058,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2308,Z6765,Z2308,Z2308⟩,⟨Z3158,(R (R (R Z7508 u21 21) u85 85) u119 119),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3439,(R (R Z7651 u21 21) u85 85),(R u1 Z212 1)⟩,⟨Z1201,Z4306,Z1201,Z1201⟩,⟨Z1899,Z5280,Z1899,Z1899⟩,⟨(R u113 Z2517 113),(R (R Z6974 u21 21) u85 85),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z405,Z3651,Z7781,Z405⟩,⟨Z1385,Z4538,Z1385,Z1385⟩,⟨Z2030,Z6110,Z2030,Z2030⟩,⟨(R u51 Z2792 51),(R (R Z7117 u21 21) u85 85),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3863,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R Z1517 u85 85),Z4736,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2211,(R (R (R Z6480 u21 21) u85 85) u119 119),Z2211,Z2211⟩,⟨Z3028,Z7412,Z3028,Z3028⟩⟩,⟨⟨(R Z934 u66 66),Z4126,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u96 Z1652 96),Z5083,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2339,Z6804,Z2339,Z2339⟩,⟨Z3206,Z7547,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z287,Z3465,(R (R Z7670 u21 21) u85 85),Z287⟩,⟨(R u96 Z1238 96),Z4370,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1942,Z5501,Z1942,Z1942⟩,⟨(R u51 (R u49 Z2587 49) 51),Z7008,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z530,Z3679,Z7832,Z530⟩,⟨Z1409,Z4586,Z1409,Z1409⟩,⟨(R u112 Z2070 112),Z6162,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z2879 116),(R Z7167 u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z705,Z3882,Z705,Z705⟩,⟨(R u96 Z1549 96),Z4778,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2240 u111 111),Z6571,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3077 u52 52),Z7437,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z992,Z4168,Z992,Z992⟩,⟨(R (R Z1735 u33 33) u50 50),Z5141,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R (R Z3262 u111 111) u119 119),(R (R Z7575 u21 21) u85 85),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u112 (R u96 Z3300 96) 112),(R Z7584 u119 119),(R u1 Z4 1)⟩,⟨(R u116 Z1019 116),Z4182,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1761 u66 66),Z5146,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2377 112),(R Z6835 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3493,(R (R Z7680 u21 21) u85 85),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1247 96),Z4386,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1950,Z5603,Z1950,Z1950⟩,⟨(R (R u51 Z2600 51) u52 52),(R Z7027 u119 119),(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩⟩,⟨⟨(R Z536 u9 9),Z3701,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1414 32),Z4600,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2079,Z6274,Z2079,Z2079⟩,⟨(R u113 Z2924 113),Z7305,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z721,Z3974,Z721,Z721⟩,⟨(R u96 Z1560 96),Z4814,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),Z6594,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3087 116),Z7446,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,Z7610,(R u1 Z102 1)⟩,⟨(R Z1120 u21 21),Z4226,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1831,Z5203,Z1831,Z1831⟩,⟨(R u48 Z2409 48),Z6888,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z346,Z3553,(R Z7708 u119 119),Z346⟩,⟨Z1312,Z4446,Z1312,Z1312⟩,⟨Z1970,Z5954,Z1970,Z1970⟩,⟨Z2748,Z7074,Z2748,Z2748⟩⟩,⟨⟨(R Z591 u10 10),Z3759,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1452 96),Z4652,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2144,(R (R Z6403 u21 21) u85 85),Z2144,Z2144⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R (R Z7339 u21 21) u85 85) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z767,Z4030,Z767,Z767⟩,⟨(R u96 Z1602 96),Z4916,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2285 112),Z6717,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3134,Z7493,Z3134,Z3134⟩⟩⟩,⟨⟨⟨Z187,Z3422,(R (R Z7638 u21 21) u85 85),Z187⟩,⟨Z1167,Z4270,Z1167,Z1167⟩,⟨(R u116 Z1858 116),Z5259,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2480 112),Z6954,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z385,Z3616,(R Z7763 u119 119),Z385⟩,⟨Z1362,Z4502,Z1362,Z1362⟩,⟨Z2001,Z6039,Z2001,Z2001⟩,⟨Z2776,Z7105,Z2776,Z2776⟩⟩,⟨⟨Z633,Z3832,Z633,Z633⟩,⟨Z1498,Z4702,Z1498,Z1498⟩,⟨(R u74 Z2182 74),(R (R Z6457 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2997,(R Z7392 u119 119),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4086,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1638 32),Z5063,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2314,Z6772,Z2314,Z2314⟩,⟨Z3179,Z7526,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z258,Z3449,(R (R Z7657 u21 21) u85 85),Z258⟩,⟨(R u32 Z1212 32),Z4326,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z1922 u69 69),Z5303,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R (R Z6980 u21 21) u85 85),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3661,Z7794,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1396,Z4554,Z1396,Z1396⟩,⟨(R u48 Z2041 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u51 Z2804 51),Z7129,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z671,Z3870,Z671,Z671⟩,⟨(R u32 Z1522 32),Z4745,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2219,(R (R Z6489 u21 21) u85 85),Z2219,Z2219⟩,⟨Z3037,(R (R Z7423 u21 21) u85 85),Z3037,Z3037⟩⟩,⟨⟨(R u51 Z954 51),Z4146,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u96 Z1658 96),Z5104,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2344 u111 111),Z6809,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3222,(R Z7562 u119 119),Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3317,Z7595,(R u1 Z38 1)⟩,⟨(R u116 Z1024 116),Z4194,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1770,Z5158,Z1770,Z1770⟩,⟨(R u112 Z2387 112),(R Z6852 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z300,Z3505,(R (R (R Z7684 u21 21) u85 85) u119 119),Z300⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4398,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1955,Z5720,Z1955,Z1955⟩,⟨(R u116 Z2672 116),(R Z7032 u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z548,Z3708,Z548,Z548⟩,⟨(R u32 Z1424 32),Z4614,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6301 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),Z7318,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z737,Z3982,Z737,Z737⟩,⟨(R u32 Z1574 32),Z4822,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2255 48),Z6622,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u116 Z3098 116),Z7453,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩⟩,⟨⟨⟨Z146,Z3372,(R Z7623 u119 119),Z146⟩,⟨Z1138,Z4234,Z1138,Z1138⟩,⟨(R Z1844 u52 52),Z5217,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2457 48),(R Z6897 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨(R Z351 u67 67),Z3560,Z7730,(R Z351 u67 67)⟩,⟨(R Z1330 u10 10),Z4462,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z1974,Z5974,Z1974,Z1974⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7083 u21 21) u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z600,Z3763,Z600,Z600⟩,⟨Z1463,Z4666,Z1463,Z1463⟩,⟨(R u74 Z2166 74),Z6415,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2979,Z7344,Z2979,Z2979⟩⟩,⟨⟨(R Z775 u111 111),Z4046,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u96 Z1606 96),Z4929,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2295,Z6721,Z2295,Z2295⟩,⟨Z3147,Z7500,Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3428,(R (R Z7642 u21 21) u85 85),(R (R Z191 u66 66) u67 67)⟩,⟨Z1191,Z4280,Z1191,Z1191⟩,⟨(R u116 Z1864 116),Z5263,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 (R Z2487 u111 111) 112),Z6962,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩⟩,⟨⟨Z392,Z3620,Z7771,Z392⟩,⟨Z1371,Z4514,Z1371,Z1371⟩,⟨Z2010,(R (R Z6053 u21 21) u85 85),Z2010,Z2010⟩,⟨Z2780,(R (R Z7109 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R Z641 u9 9),Z3849,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨Z1505,Z4718,Z1505,Z1505⟩,⟨Z2193,(R (R Z6462 u21 21) u85 85),Z2193,Z2193⟩,⟨Z3005,(R (R Z7399 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4100,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5067,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2326,Z6777,Z2326,Z2326⟩,⟨Z3184,(R Z7535 u119 119),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z264,Z3455,(R (R Z7662 u21 21) u85 85),Z264⟩,⟨(R u32 Z1219 32),Z4342,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1929,Z5332,Z1929,Z1929⟩,⟨(R u113 Z2553 113),Z6990,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3668,(R Z7808 u119 119),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1402,Z4566,Z1402,Z1402⟩,⟨(R u48 Z2048 48),Z6127,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,(R Z7141 u119 119),Z2840,Z2840⟩⟩,⟨⟨(R Z693 u10 10),Z3875,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1532 32),Z4760,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2229,(R Z6517 u119 119),Z2229,Z2229⟩,⟨(R Z3049 u115 115),(R (R Z7427 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z984 u115 115),Z4154,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5122,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2349 48),Z6816,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,(R (R Z7567 u21 21) u85 85),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3325,(R Z7601 u119 119),(R u1 Z45 1)⟩,⟨(R u116 Z1035 116),Z4206,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1796,Z5173,Z1796,Z1796⟩,⟨Z2399,Z6858,Z2399,Z2399⟩⟩,⟨⟨Z310,Z3514,Z7688,Z310⟩,⟨Z1284,Z4414,Z1284,Z1284⟩,⟨Z1959,Z5744,Z1959,Z1959⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7057,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3718,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z4626,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2121,(R (R Z6354 u21 21) u85 85),Z2121,Z2121⟩,⟨(R u113 Z2939 113),Z7325,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z742,Z3998,Z742,Z742⟩,⟨(R u32 Z1578 32),Z4868,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2266,Z6646,Z2266,Z2266⟩,⟨Z3109,(R Z7464 u119 119),Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z159,Z3384,(R Z7627 u119 119),Z159⟩,⟨(R Z1142 u85 85),Z4246,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1848,Z5230,Z1848,Z1848⟩,⟨(R u48 Z2462 48),Z6930,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z374,Z3566,Z7739,Z374⟩,⟨Z1340,Z4476,Z1340,Z1340⟩,⟨Z1989,Z5986,Z1989,Z1989⟩,⟨Z2764,Z7096,Z2764,Z2764⟩⟩,⟨⟨Z618,Z3813,Z618,Z618⟩,⟨Z1476,Z4678,Z1476,Z1476⟩,⟨(R u74 Z2171 74),Z6442,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2988,Z7355,Z2988,Z2988⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4058,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1627 32),Z5007,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2305,(R (R Z6736 u21 21) u85 85),Z2305,Z2305⟩,⟨Z3155,(R (R Z7504 u21 21) u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3434,(R (R (R Z7648 u21 21) u85 85) u119 119),(R u1 Z201 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4294,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5267,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2510 113),(R (R Z6971 u21 21) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z401,Z3637,Z7775,Z401⟩,⟨Z1376,Z4530,Z1376,Z1376⟩,⟨(R (R Z2027 u111 111) u119 119),Z6074,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2784,(R (R (R Z7114 u21 21) u85 85) u119 119),Z2784,Z2784⟩⟩,⟨⟨Z648,Z3860,Z648,Z648⟩,⟨(R Z1514 u85 85),Z4732,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2205,(R (R (R Z6477 u21 21) u85 85) u119 119),Z2205,Z2205⟩,⟨Z3018,(R Z7407 u119 119),Z3018,Z3018⟩⟩,⟨⟨Z922,Z4118,Z922,Z922⟩,⟨(R u96 Z1648 96),Z5071,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2330,Z6797,Z2330,Z2330⟩,⟨Z3193,Z7541,Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z269,Z3462,(R (R Z7666 u21 21) u85 85),Z269⟩,⟨(R u96 Z1232 96),Z4358,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1936,Z5441,Z1936,Z1936⟩,⟨(R u113 Z2557 113),Z6999,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z519,Z3674,Z7816,Z519⟩,⟨Z1406,Z4578,Z1406,Z1406⟩,⟨(R u112 Z2064 112),(R Z6154 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2865 u52 52),(R Z7148 u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 Z702 74),Z3879,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1546 96),Z4770,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2236 u111 111),Z6566,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3073 u52 52),(R (R Z7432 u21 21) u85 85),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z989,Z4162,Z989,Z989⟩,⟨Z1730,Z5138,Z1730,Z1730⟩,⟨(R u48 Z2359 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z7571 u21 21) u85 85),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3333,Z7605,(R u1 Z92 1)⟩,⟨Z1108,Z4216,Z1108,Z1108⟩,⟨(R (R Z1817 u67 67) u115 115),Z5184,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z6875,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z326,Z3534,Z7698,Z326⟩,⟨(R Z1305 u73 73),Z4430,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨Z1966,Z5879,Z1966,Z1966⟩,⟨(R u113 Z2712 113),Z7066,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z586 u10 10),Z3735,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1445 96),Z4638,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2135 u73 73),(R Z6386 u119 119),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2959,(R (R Z7333 u21 21) u85 85),Z2959,Z2959⟩⟩,⟨⟨Z749,Z4014,Z749,Z749⟩,⟨(R u32 Z1582 32),Z4906,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2275 112),(R Z6698 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7483 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z163,Z3394,(R (R Z7633 u21 21) u85 85),Z163⟩,⟨(R Z1146 u85 85),Z4258,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1853,Z5247,Z1853,Z1853⟩,⟨(R u48 Z2469 48),Z6939,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z379,Z3595,Z7752,Z379⟩,⟨(R u74 Z1352 74),Z4486,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z1996,(R Z6014 u119 119),Z1996,Z1996⟩,⟨Z2771,Z7100,Z2771,Z2771⟩⟩,⟨⟨Z626,Z3828,Z626,Z626⟩,⟨Z1485,Z4690,Z1485,Z1485⟩,⟨(R u74 Z2178 74),(R (R Z6451 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2993,Z7365,Z2993,Z2993⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4074,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1632 32),Z5059,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2310,Z6766,Z2310,Z2310⟩,⟨Z3163,(R (R Z7509 u21 21) u85 85),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z247,Z3443,(R (R Z7652 u21 21) u85 85),Z247⟩,⟨(R u32 Z1203 32),Z4310,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1900,Z5286,Z1900,Z1900⟩,⟨(R u113 Z2518 113),(R (R Z6975 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3654,(R Z7787 u119 119),(R u74 Z497 74)⟩,⟨Z1388,Z4542,Z1388,Z1388⟩,⟨(R u48 Z2032 48),Z6114,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u51 Z2794 51),Z7119,(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3864,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1518 u85 85),Z4737,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2212,(R (R Z6481 u21 21) u85 85),Z2212,Z2212⟩,⟨Z3029,Z7415,Z3029,Z3029⟩⟩,⟨⟨Z936,Z4130,Z936,Z936⟩,⟨(R u96 Z1653 96),Z5091,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2340,Z6805,Z2340,Z2340⟩,⟨Z3207,(R Z7548 u119 119),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z288,Z3467,(R (R Z7671 u21 21) u85 85),Z288⟩,⟨(R u96 Z1241 96),Z4374,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1943,Z5524,Z1943,Z1943⟩,⟨(R u51 (R u49 Z2588 49) 51),Z7009,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z531,Z3680,Z7847,Z531⟩,⟨Z1410,Z4588,Z1410,Z1410⟩,⟨(R u112 Z2071 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2882,(R Z7168 u119 119),Z2882,Z2882⟩⟩,⟨⟨Z706,Z3883,Z706,Z706⟩,⟨(R u96 Z1556 96),Z4779,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2241 u111 111),Z6574,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3078 u52 52),(R Z7440 u119 119),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z1013 u52 52),Z4170,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5142,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2363 48),(R (R Z6826 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7576 u21 21) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u112 (R u96 Z3306 96) 112),Z7585,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1021,Z4184,Z1021,Z1021⟩,⟨(R Z1762 u66 66),Z5147,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2378 112),Z6837,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3495,(R (R Z7681 u21 21) u85 85),(R (R Z296 u66 66) u69 69)⟩,⟨Z1250,Z4388,Z1250,Z1250⟩,⟨Z1951,Z5606,Z1951,Z1951⟩,⟨(R u116 Z2668 116),Z7028,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R Z538 u9 9),Z3703,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1418 32),Z4602,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2083,Z6282,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7311,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z3976,Z724,Z724⟩,⟨(R u96 Z1561 96),Z4817,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2249 48),Z6602,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u116 Z3092 116),Z7448,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,Z7611,(R u1 Z103 1)⟩,⟨Z1133,Z4228,Z1133,Z1133⟩,⟨Z1833,Z5208,Z1833,Z1833⟩,⟨(R u48 Z2410 48),(R (R Z6889 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3555,(R Z7714 u119 119),(R (R Z347 u67 67) u69 69)⟩,⟨Z1314,Z4450,Z1314,Z1314⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨Z2749,Z7075,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z593 74),Z3760,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1456 96),Z4654,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2159 u10 10),(R (R Z6404 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7341 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z772 u111 111),Z4034,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u96 Z1603 96),Z4922,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2286 112),Z6718,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3135,(R Z7497 u119 119),Z3135,Z3135⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3424,(R (R (R Z7639 u21 21) u85 85) u119 119),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1172 u21 21),Z4274,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1859,Z5260,Z1859,Z1859⟩,⟨(R u112 Z2481 112),(R Z6955 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z386,Z3617,(R Z7765 u119 119),Z386⟩,⟨Z1363,Z4506,Z1363,Z1363⟩,⟨Z2002,Z6042,Z2002,Z2002⟩,⟨Z2777,Z7106,Z2777,Z2777⟩⟩,⟨⟨Z634,Z3842,Z634,Z634⟩,⟨Z1499,Z4706,Z1499,Z1499⟩,⟨Z2183,(R (R Z6458 u21 21) u85 85),Z2183,Z2183⟩,⟨Z2998,(R Z7393 u119 119),Z2998,Z2998⟩⟩,⟨⟨Z883,Z4090,Z883,Z883⟩,⟨(R u32 Z1639 32),Z5064,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2315,Z6774,Z2315,Z2315⟩,⟨Z3180,(R Z7527 u119 119),Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z261,Z3451,(R (R Z7658 u21 21) u85 85),Z261⟩,⟨(R u32 Z1215 32),Z4330,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z1923 u69 69),Z5304,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R (R Z6981 u21 21) u85 85),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3663,Z7795,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1397,Z4556,Z1397,Z1397⟩,⟨(R u48 Z2044 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z2805 51),Z7132,(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z679,Z3872,Z679,Z679⟩,⟨(R u32 Z1523 32),Z4751,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,(R (R Z6490 u21 21) u85 85),Z2223,Z2223⟩,⟨Z3044,(R (R Z7424 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨(R u51 Z956 51),Z4148,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5106,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2345 u111 111),Z6813,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3223,Z7564,Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3319,Z7597,(R u1 Z39 1)⟩,⟨(R u116 Z1025 116),Z4196,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u51 Z1773 51),Z5160,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2388 112),Z6853,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z305,Z3506,(R (R Z7685 u21 21) u85 85),Z305⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4402,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1956,Z5727,Z1956,Z1956⟩,⟨(R u116 Z2673 116),Z7035,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z557,Z3710,Z557,Z557⟩,⟨(R u32 Z1425 32),Z4616,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6302 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2934 113),(R (R Z7320 u21 21) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z738,Z3986,Z738,Z738⟩,⟨(R u32 Z1575 32),Z4843,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2259 48),Z6626,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3101,Z7454,Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z151,Z3375,Z7624,Z151⟩,⟨Z1139,Z4236,Z1139,Z1139⟩,⟨Z1845,Z5223,Z1845,Z1845⟩,⟨(R u48 Z2458 48),Z6922,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3561,Z7732,(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1333 u10 10),Z4466,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R (R Z2757 u50 50) u53 53),Z7084,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z605 74),Z3764,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1466,Z4668,Z1466,Z1466⟩,⟨Z2168,Z6418,Z2168,Z2168⟩,⟨Z2983,Z7346,Z2983,Z2983⟩⟩,⟨⟨Z777,Z4050,Z777,Z777⟩,⟨(R u96 Z1607 96),Z4932,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2301,Z6726,Z2301,Z2301⟩,⟨Z3152,(R (R Z7501 u21 21) u85 85),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3430,(R (R Z7643 u21 21) u85 85),(R Z192 u67 67)⟩,⟨(R Z1195 u85 85),Z4282,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1866,Z5264,Z1866,Z1866⟩,⟨(R u113 Z2507 113),Z6966,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z395,Z3632,(R Z7772 u119 119),Z395⟩,⟨Z1372,Z4518,Z1372,Z1372⟩,⟨Z2016,(R (R Z6054 u21 21) u85 85),Z2016,Z2016⟩,⟨Z2781,(R (R Z7110 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R Z643 u9 9),Z3854,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1508,Z4722,Z1508,Z1508⟩,⟨Z2202,(R (R Z6465 u21 21) u85 85),Z2202,Z2202⟩,⟨Z3006,Z7403,Z3006,Z3006⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4102,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5068,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2327,Z6793,Z2327,Z2327⟩,⟨Z3189,Z7536,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z265,Z3456,(R (R (R Z7663 u21 21) u85 85) u119 119),Z265⟩,⟨(R u32 Z1221 32),Z4346,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1930,Z5368,Z1930,Z1930⟩,⟨(R u113 Z2554 113),Z6993,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z512,Z3670,Z7809,Z512⟩,⟨Z1403,Z4568,Z1403,Z1403⟩,⟨(R u48 Z2050 48),Z6134,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2861 u52 52),Z7143,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R Z694 u10 10),Z3876,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1533 32),Z4762,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2230,(R Z6518 u119 119),Z2230,Z2230⟩,⟨(R Z3050 u115 115),(R (R Z7429 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4156,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1712,Z5127,Z1712,Z1712⟩,⟨(R u48 Z2350 48),Z6817,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3235,(R (R Z7568 u21 21) u85 85),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3326,Z7602,(R u1 Z89 1)⟩,⟨Z1036,Z4210,Z1036,Z1036⟩,⟨(R Z1812 u115 115),Z5176,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2402 48),(R Z6859 u119 119),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z320,Z3515,Z7692,Z320⟩,⟨Z1287,Z4418,Z1287,Z1287⟩,⟨Z1960,Z5745,Z1960,Z1960⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7059,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R Z563 u67 67),Z3719,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1432 32),Z4628,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2131 u73 73),Z6358,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2942,(R Z7328 u119 119),Z2942,Z2942⟩⟩,⟨⟨Z745,Z4002,Z745,Z745⟩,⟨(R u32 Z1579 32),Z4870,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2269 112),Z6650,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,Z7465,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z160,Z3385,(R Z7628 u119 119),Z160⟩,⟨(R Z1143 u85 85),Z4248,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1850 116),Z5231,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2466 48),Z6932,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z375,Z3569,Z7741,Z375⟩,⟨(R u74 Z1341 74),Z4478,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z1990,Z5994,Z1990,Z1990⟩,⟨Z2768,Z7097,Z2768,Z2768⟩⟩,⟨⟨Z620,Z3823,Z620,Z620⟩,⟨Z1478,Z4682,Z1478,Z1478⟩,⟨(R u74 Z2172 74),Z6446,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2989,(R Z7358 u119 119),Z2989,Z2989⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4062,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1628 32),Z5055,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2306,Z6739,Z2306,Z2306⟩,⟨Z3156,(R (R Z7505 u21 21) u85 85),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3436,(R (R Z7649 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R Z1199 u119 119),Z4298,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5272,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2515 113),(R (R Z6972 u21 21) u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z403,Z3639,(R Z7778 u119 119),Z403⟩,⟨Z1378,Z4534,Z1378,Z1378⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z6086 u119 119),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2785,(R (R Z7115 u21 21) u85 85),Z2785,Z2785⟩⟩,⟨⟨Z654,Z3861,Z654,Z654⟩,⟨Z1515,Z4733,Z1515,Z1515⟩,⟨Z2207,(R (R (R Z6478 u21 21) u85 85) u119 119),Z2207,Z2207⟩,⟨(R u51 Z3019 51),Z7410,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R Z932 u66 66),Z4122,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u96 Z1649 96),Z5072,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2331,(R Z6802 u119 119),Z2331,Z2331⟩,⟨Z3201,(R Z7542 u119 119),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z270,Z3463,(R (R Z7668 u21 21) u85 85),Z270⟩,⟨(R u96 Z1235 96),Z4362,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1937,Z5459,Z1937,Z1937⟩,⟨(R u113 Z2558 113),Z7000,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z522,Z3675,(R Z7827 u119 119),Z522⟩,⟨Z1407,Z4582,Z1407,Z1407⟩,⟨(R u112 Z2065 112),(R Z6155 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u52 52),Z7156,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 Z703 74),Z3880,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1547 96),Z4773,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2237 u111 111),Z6569,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3074 u52 52),(R (R Z7433 u21 21) u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z990,Z4164,Z990,Z990⟩,⟨(R (R Z1733 u33 33) u50 50),Z5139,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2360 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3259 u119 119),(R (R Z7573 u21 21) u85 85),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3335,Z7607,(R u1 Z99 1)⟩,⟨Z1112,Z4218,Z1112,Z1112⟩,⟨Z1818,Z5185,Z1818,Z1818⟩,⟨(R u48 Z2406 48),Z6876,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z334,Z3536,(R Z7701 u119 119),Z334⟩,⟨(R Z1306 u73 73),Z4434,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z1967,Z5895,Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z7069,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z587 u10 10),Z3737,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1446 96),Z4642,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2136,Z6390,Z2136,Z2136⟩,⟨Z2962,(R (R Z7334 u21 21) u85 85),Z2962,Z2962⟩⟩,⟨⟨Z761,Z4018,Z761,Z761⟩,⟨(R u96 Z1599 96),Z4910,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2279 112),Z6705,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7487,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z165,Z3395,(R (R Z7634 u21 21) u85 85),Z165⟩,⟨Z1147,Z4260,Z1147,Z1147⟩,⟨(R u116 Z1854 116),Z5250,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2471 48),(R (R Z6947 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z380,Z3613,Z7753,Z380⟩,⟨(R u74 Z1353 74),Z4490,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z1997,Z6018,Z1997,Z1997⟩,⟨Z2773,Z7102,Z2773,Z2773⟩⟩,⟨⟨Z627,Z3829,Z627,Z627⟩,⟨(R Z1488 u21 21),Z4692,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2179,(R (R Z6452 u21 21) u85 85),Z2179,Z2179⟩,⟨Z2994,Z7368,Z2994,Z2994⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4078,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1633 32),Z5060,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2311,Z6768,Z2311,Z2311⟩,⟨Z3164,(R (R Z7510 u21 21) u85 85),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z249,Z3445,(R (R Z7653 u21 21) u85 85),Z249⟩,⟨(R u32 Z1206 32),Z4314,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1905,Z5287,Z1905,Z1905⟩,⟨(R u113 Z2519 113),(R (R Z6977 u21 21) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3656,Z7790,(R u74 Z498 74)⟩,⟨Z1390,Z4546,Z1390,Z1390⟩,⟨(R u48 Z2035 48),Z6115,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2795,Z7120,Z2795,Z2795⟩⟩,⟨⟨(R Z667 u73 73),Z3866,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1519,Z4742,Z1519,Z1519⟩,⟨Z2214,(R (R Z6482 u21 21) u85 85),Z2214,Z2214⟩,⟨Z3031,Z7416,Z3031,Z3031⟩⟩,⟨⟨Z941,Z4134,Z941,Z941⟩,⟨(R u96 Z1654 96),Z5094,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2341,(R (R Z6806 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3208,Z7551,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z289,Z3488,(R (R Z7672 u21 21) u85 85),Z289⟩,⟨(R u96 Z1242 96),Z4378,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1945,Z5531,Z1945,Z1945⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7011,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z532,Z3684,(R Z7850 u119 119),Z532⟩,⟨Z1411,Z4590,Z1411,Z1411⟩,⟨(R u112 Z2073 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u116 Z2885 116),Z7294,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u74 Z714 74),Z3884,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1557 96),Z4799,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2242,(R Z6585 u119 119),Z2242,Z2242⟩,⟨(R u116 Z3080 116),Z7441,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z1014 u52 52),Z4172,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5143,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2364 48),(R (R Z6827 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7577 u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R u112 (R u96 Z3309 96) 112),Z7586,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u116 Z1022 116),Z4186,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1763 u66 66),Z5152,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2385 112),Z6843,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3496,(R (R (R Z7682 u21 21) u85 85) u119 119),(R (R Z298 u66 66) u69 69)⟩,⟨Z1254,Z4390,Z1254,Z1254⟩,⟨Z1953,Z5658,Z1953,Z1953⟩,⟨(R u116 Z2670 116),Z7029,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z544,Z3704,Z544,Z544⟩,⟨(R u32 Z1419 32),Z4606,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2084,Z6290,Z2084,Z2084⟩,⟨(R u113 Z2928 113),Z7313,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z735,Z3978,Z735,Z735⟩,⟨Z1572,Z4818,Z1572,Z1572⟩,⟨(R u48 Z2253 48),(R Z6613 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u116 Z3093 116),Z7451,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3355,Z7616,(R u1 Z104 1)⟩,⟨Z1134,Z4230,Z1134,Z1134⟩,⟨Z1840,Z5211,Z1840,Z1840⟩,⟨(R u48 Z2411 48),Z6892,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3557,Z7716,(R (R Z348 u67 67) u69 69)⟩,⟨Z1316,Z4454,Z1316,Z1316⟩,⟨Z1972,Z5966,Z1972,Z1972⟩,⟨Z2750,(R Z7078 u119 119),Z2750,Z2750⟩⟩,⟨⟨(R u74 Z594 74),Z3761,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1457 96),Z4658,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2162 u10 10),Z6413,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7342 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z773 u111 111),Z4038,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u96 Z1604 96),Z4923,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2287 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3141,Z7498,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3425,(R (R Z7640 u21 21) u85 85),(R (R Z189 u66 66) u67 67)⟩,⟨(R Z1174 u21 21),Z4276,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u116 Z1860 116),Z5261,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2483 112),(R (R Z6959 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z389,Z3618,Z7768,Z389⟩,⟨Z1368,Z4508,Z1368,Z1368⟩,⟨Z2004,Z6046,Z2004,Z2004⟩,⟨Z2778,(R (R Z7107 u21 21) u85 85),Z2778,Z2778⟩⟩,⟨⟨Z638,Z3847,Z638,Z638⟩,⟨Z1502,Z4710,Z1502,Z1502⟩,⟨Z2189,(R (R Z6460 u21 21) u85 85),Z2189,Z2189⟩,⟨Z2999,Z7395,Z2999,Z2999⟩⟩,⟨⟨Z894,Z4094,Z894,Z894⟩,⟨(R u32 Z1640 32),Z5065,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2318,(R Z6775 u119 119),Z2318,Z2318⟩,⟨Z3181,Z7531,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z262,Z3452,(R (R Z7659 u21 21) u85 85),Z262⟩,⟨(R u32 Z1216 32),Z4334,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1924,Z5305,Z1924,Z1924⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6984,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3665,Z7796,(R u74 (R Z508 u73 73) 74)⟩,⟨Z1400,Z4558,Z1400,Z1400⟩,⟨(R u48 Z2045 48),(R (R Z6123 u21 21) u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z2806 51),(R Z7133 u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨Z680,Z3873,Z680,Z680⟩,⟨(R u32 Z1530 32),Z4754,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2224,(R (R Z6491 u21 21) u85 85),Z2224,Z2224⟩,⟨(R Z3046 u115 115),(R (R Z7425 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z957 u17 17),Z4150,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5107,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2347 u111 111),(R Z6814 u119 119),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3228,Z7565,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3321,Z7598,(R u1 Z41 1)⟩,⟨(R u116 Z1031 116),Z4198,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u51 Z1782 51),Z5163,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2389 112),Z6854,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z308,Z3510,(R (R Z7686 u21 21) u85 85),Z308⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4406,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1957,Z5733,Z1957,Z1957⟩,⟨(R u116 Z2674 116),Z7055,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3715,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z4618,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6315,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),Z7321,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z739,Z3990,Z739,Z739⟩,⟨(R u32 Z1576 32),Z4854,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2260 48),(R Z6638 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3105,Z7459,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z152,Z3378,Z7625,Z152⟩,⟨Z1140,Z4238,Z1140,Z1140⟩,⟨Z1846,Z5224,Z1846,Z1846⟩,⟨(R u48 Z2460 48),Z6924,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z353,Z3563,Z7733,Z353⟩,⟨(R u74 Z1336 74),Z4470,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z1976,(R (R Z5981 u21 21) u85 85),Z1976,Z1976⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7091 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z606 74),Z3787,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1472,Z4670,Z1472,Z1472⟩,⟨(R u74 Z2169 74),Z6422,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2984,Z7350,Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4054,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z4957,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2302,Z6732,Z2302,Z2302⟩,⟨Z3153,(R (R Z7502 u21 21) u85 85),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3432,(R (R Z7644 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4286,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1871,Z5265,Z1871,Z1871⟩,⟨(R u113 Z2508 113),Z6968,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z398,Z3633,Z7773,Z398⟩,⟨Z1374,Z4522,Z1374,Z1374⟩,⟨(R (R Z2024 u111 111) u119 119),Z6059,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2782,(R (R Z7111 u21 21) u85 85),Z2782,Z2782⟩⟩,⟨⟨(R Z644 u9 9),Z3858,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1511,Z4726,Z1511,Z1511⟩,⟨Z2203,(R (R Z6466 u21 21) u85 85),Z2203,Z2203⟩,⟨(R u51 Z3007 51),Z7404,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4110,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5069,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2328,(R (R Z6794 u21 21) u85 85),Z2328,Z2328⟩,⟨Z3190,Z7538,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z266,Z3458,(R (R Z7664 u21 21) u85 85),Z266⟩,⟨Z1224,Z4350,Z1224,Z1224⟩,⟨Z1931,Z5422,Z1931,Z1931⟩,⟨(R u113 Z2555 113),Z6996,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z517,Z3671,Z7811,Z517⟩,⟨Z1404,Z4570,Z1404,Z1404⟩,⟨(R u112 Z2058 112),Z6142,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2862 u52 52),Z7145,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z695,Z3877,Z695,Z695⟩,⟨(R u32 Z1534 32),Z4763,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2231,Z6542,Z2231,Z2231⟩,⟨(R Z3051 u115 115),(R (R (R Z7430 u21 21) u85 85) u119 119),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4158,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1723,Z5132,Z1723,Z1723⟩,⟨(R u48 Z2351 48),(R (R Z6818 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3236,(R (R Z7569 u21 21) u85 85),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3327,Z7603,(R u1 Z90 1)⟩,⟨Z1095,Z4212,Z1095,Z1095⟩,⟨(R (R Z1814 u67 67) u115 115),Z5178,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),Z6868,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z322,Z3528,Z7695,Z322⟩,⟨(R Z1301 u73 73),Z4422,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨Z1962,Z5746,Z1962,Z1962⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7060,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3725,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1440 96),Z4630,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2133 u73 73),Z6370,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2946,Z7330,Z2946,Z2946⟩⟩,⟨⟨Z747,Z4006,Z747,Z747⟩,⟨(R u32 Z1580 32),Z4878,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2273 112),Z6686,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3121,Z7469,Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z161,Z3392,Z7631,Z161⟩,⟨(R Z1144 u85 85),Z4250,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1851,Z5236,Z1851,Z1851⟩,⟨(R u48 Z2467 48),(R (R Z6934 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z377,Z3572,Z7743,Z377⟩,⟨(R u74 Z1343 74),Z4480,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z1992,Z5998,Z1992,Z1992⟩,⟨Z2769,Z7098,Z2769,Z2769⟩⟩,⟨⟨Z621,Z3826,Z621,Z621⟩,⟨Z1479,Z4686,Z1479,Z1479⟩,⟨Z2176,(R (R Z6449 u21 21) u85 85),Z2176,Z2176⟩,⟨Z2990,Z7360,Z2990,Z2990⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4066,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1629 32),Z5057,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2307,(R Z6744 u119 119),Z2307,Z2307⟩,⟨Z3157,(R (R Z7507 u21 21) u85 85),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3437,(R (R Z7650 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4302,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5277,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R (R Z6973 u21 21) u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z404,Z3641,Z7780,Z404⟩,⟨Z1380,Z4536,Z1380,Z1380⟩,⟨(R (R Z2029 u111 111) u119 119),Z6094,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z2786,(R (R Z7116 u21 21) u85 85),Z2786,Z2786⟩⟩,⟨⟨Z660,Z3862,Z660,Z660⟩,⟨(R Z1516 u85 85),Z4734,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2209,(R (R (R Z6479 u21 21) u85 85) u119 119),Z2209,Z2209⟩,⟨Z3026,(R (R Z7411 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨(R Z933 u66 66),Z4124,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u96 Z1650 96),Z5077,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2338,Z6803,Z2338,Z2338⟩,⟨Z3205,Z7545,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z272,Z3464,(R (R (R Z7669 u21 21) u85 85) u119 119),Z272⟩,⟨(R u96 Z1236 96),Z4366,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1941,Z5473,Z1941,Z1941⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7004,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z529,Z3677,(R Z7828 u119 119),Z529⟩,⟨Z1408,Z4584,Z1408,Z1408⟩,⟨(R u112 Z2067 112),Z6159,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z2878 116),(R Z7163 u119 119),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u74 Z704 74),Z3881,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1548 96),Z4775,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2238 u111 111),Z6570,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3075,Z7435,Z3075,Z3075⟩⟩,⟨⟨Z991,Z4166,Z991,Z991⟩,⟨(R Z1734 u33 33),Z5140,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2361 48),(R (R Z6824 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R (R Z7574 u21 21) u85 85) u119 119),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3337,(R Z7608 u119 119),(R u1 Z100 1)⟩,⟨Z1114,Z4220,Z1114,Z1114⟩,⟨Z1819,Z5186,Z1819,Z1819⟩,⟨(R u48 Z2407 48),(R Z6878 u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z335,Z3540,Z7703,Z335⟩,⟨Z1307,Z4438,Z1307,Z1307⟩,⟨Z1968,Z5943,Z1968,Z1968⟩,⟨(R u113 Z2724 113),(R (R Z7070 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z588 u10 10),Z3756,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1450 96),Z4646,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2138,(R (R Z6401 u21 21) u85 85),Z2138,Z2138⟩,⟨Z2965,(R (R Z7335 u21 21) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z762,Z4022,Z762,Z762⟩,⟨(R u96 Z1600 96),Z4912,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2280 112),Z6707,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3132,(R (R Z7489 u21 21) u85 85),Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z184,Z3397,(R (R Z7635 u21 21) u85 85),Z184⟩,⟨Z1148,Z4262,Z1148,Z1148⟩,⟨(R u116 Z1856 116),Z5253,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2477 112),Z6949,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z382,Z3614,Z7760,Z382⟩,⟨Z1355,Z4494,Z1355,Z1355⟩,⟨Z1998,Z6022,Z1998,Z1998⟩,⟨Z2774,(R Z7103 u119 119),Z2774,Z2774⟩⟩,⟨⟨Z628,Z3830,Z628,Z628⟩,⟨Z1489,Z4694,Z1489,Z1489⟩,⟨(R u74 Z2180 74),(R (R Z6453 u21 21) u85 85),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2995,Z7370,Z2995,Z2995⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4080,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1634 32),Z5061,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2312,Z6770,Z2312,Z2312⟩,⟨Z3175,(R (R Z7511 u21 21) u85 85),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z255,Z3446,(R (R Z7655 u21 21) u85 85),Z255⟩,⟨(R u32 Z1209 32),Z4318,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1919 u69 69),Z5293,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2520 113),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3658,(R Z7791 u119 119),(R u74 Z501 74)⟩,⟨Z1394,Z4548,Z1394,Z1394⟩,⟨(R u48 Z2038 48),Z6118,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2796,(R Z7124 u119 119),Z2796,Z2796⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3868,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z4743,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2217,(R (R Z6485 u21 21) u85 85),Z2217,Z2217⟩,⟨Z3032,Z7421,Z3032,Z3032⟩⟩,⟨⟨(R u51 Z943 51),Z4138,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R u96 Z1655 96),Z5097,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2342 u111 111),Z6807,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3210,Z7560,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z293,Z3489,(R (R (R Z7678 u21 21) u85 85) u119 119),Z293⟩,⟨(R u96 Z1244 96),Z4382,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1946,Z5561,Z1946,Z1946⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7013,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z533 u9 9),Z3697,(R Z7851 u119 119),(R Z533 u9 9)⟩,⟨Z1412,Z4594,Z1412,Z1412⟩,⟨(R u112 Z2074 112),(R (R Z6247 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2890 u119 119),(R (R Z7295 u21 21) u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u74 Z715 74),Z3885,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1558 96),Z4805,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2243 48),(R Z6586 u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3081,Z7442,Z3081,Z3081⟩⟩,⟨⟨(R Z1015 u52 52),Z4174,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1749,Z5144,Z1749,Z1749⟩,⟨(R u112 Z2375 112),(R (R Z6828 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7578,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45320 ok45320)
